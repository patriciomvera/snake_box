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
    let pair : Nat × Nat := if page<62 then (if page<31 then (if page<15 then (if page<7 then (if page<3 then (if page<1 then (0x2d33d901e010010707070301d60a0e02080106070301e007090b040401bd01d71a030501d709110a04410602048732b8231d143c06023484671040392f0603049d2ebc03ee100f210719080401c027110721050201c0300f031e050236ef03211304091c0702318a018040200404318a0180411f1805032d02a530e62f1008396008042eea02d6166a4020060430e601802f141d10180702378a042507040330b63001804f090810031509025b32ff01b03008060a0106300a0331a2018008381728060301c30c0821040401c02018030402e9019d32917f0a07070907090301c0201906040336e31c031127041107022f32ff55018b100807320f090203c008241804033782082913040301c1021d030501c30419030531c001c0110f100f0603019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c050302bd01d920010f040b0703048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050337930b2d030336f22d0803041d060337820c2518040330b630024e304f0504081002120c0303b00451030401d50a0c1a04042d33cf01a20d2505053793010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b05080b030201de020e020d050403050a0001dd0101018301015c01013d01010e0223030101c02018070510060101892d01b3019d32d2171f0f0306082104040e00,556) else (if page<2 then (0x3ad07050c0728060332c202e901bd0226050332d658280838201f0703028f2d33c60c0401a10604378a09200b040301c02018030401c1021d1004041c0f140d07050301e1180608040231881f1c0445572907080201b4712d31fd2b041e730803063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c0901019d020849040301c020100f040201e0100e010a0501019f210f21040401c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f03046e32e8102f100c060208010231c604172107018806033c01031c01030c010331b801e11e080408060103db32d410542018060233815001901c0311060234a6010601b433fb01b629120e1508080202d61601b119100f0603039b3a080715030507080133d420180187040233c618474004023c0102328c08670303202002021c010234e8251c03140502300103101002020c0102380103180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a0704018732ff020832a701e0020701a70a0e0208050435bb100107074103050800,448) else (0x1c02018070402019d31a901eb030307071002090201c0380601120501318a01800858180a060201c00f020501c30c111f040301c02f100311050132880401830302400102319001ff0a07100b0602080102041002015b31be0395130902010839090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e1007023796020f07050407050f090131936818405705022d2f33f1026319060433fe17020533d70180080707020f070301e0100b04040333ac10107512050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c30060231b80180402027050236e605300f040336eb2b11031c050233fa482a1d310837070334e807112004035a33de200188040401c0271803035b019d329b7c040431f12a562611050301892d01b3019d3397050501b5019d32df38030e060301c12611030402e8019e3291060476060a080401c03008030401892d01b534b50707060336f22d0b041805022d02a53186018304342021080331c001c106030501c00304190404019c32a840180f1110070301c0011f010f050301af141d0305028f02a531951008394f11080501dd1801c016020807090f0902318a0180610304318a7b085e18050320401f09080f1111080301c0011f030501c1061910010e0602019f1c44030334e82024030334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030c0c050700,544))) else (if page<5 then (if page<4 then (0x2d33d901f0080724060232a96e0c0904020801020420020136da281904060e1f0701028f4331df4f121706022eea02d6166a4705042d02a531aa3c34120119080331e643040c0d100602019d319101800189070b051b0801019d5b30e601801f280f0a10011a0b0136e313090314050301bb140c240402000636eb3c0204038c0c350c0310060234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c03180601028e019d31a90180181f58070233db01d71c0507050332ff55018b0e0a01060703130e172216170c0530090201e0130c032d050201b718082804022e2d33af01be061427070201f932ef0921040301c10e12030331dd0192200a1e0502019d31a93f20019917060201b532f4087e49050333fb420273301806035b33f93801c004042d35ae45030433fb01b60141040401c038020401b72819030435b235040807050301c039020401f1070106040301c126140410050201b501cb318a506e1921070301b55b01f731f0018821060401b70a200304048731b801b70c1e050401b718020533b101be11030501c00f1217040302ff30f931019738050401c02f020401c12e020432f003f6301804045b33af01b707220f060432f004b7020504a80f0709040301e32d01f733991205070702048732ef0c38040337820c2c030336f60c14240414060132de78081f28081118080231884f350704311b2108130a0101b7291f12050500,536) else (0x318a0180083817050201f931b801804f083c06012d32900a1e37213b07012d018732f26008186e07022d01b532c468185f0f0702019d31a90180401f05042fc402fc2f18080735070132d41818271107114020330a0131b87a060859050201f932b8372a32050102b2150901070a06060311060f0901510f022e32d650121e37200b31090136f2101904062d0601018733cd64180f2101021d09022fc402fc02053192740c2f180503030c0c1507050331c07808410619060231f3206711040231f32070082b050101805b150c030917070236e6240c14040236da301d0328050133d7330b1a060e060232b80106332b0c0227050101b5019d32b9271632060231b801800838040331b80180020531a25d2337092f060231b8018037030401b532c91018040331a70191430c040334e8070a0304018732ff01ee02080720070220402830040331b801804017040301b7010535ab7d102808180602029059019d31e170030c21070f110b0234970807110f050201c11e020401ef1a0807120e060201da071f030401d6030710080719070332c7600187030432fd28580827050401c01f02052d34e942020c306b0c08110a0330fc019008292f050435823801a7080908060333d97345030502e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df12080624070101b7390f030201c030080704023003060604022c04080205050201c03806012205012d33f901df120e050301c01f19030430fc019008580807032108014020050300,560)) else (if page<6 then (0x18901b80811060b0608010608210c031009020423050602eb010702e7010702e3010702df010702d720100804040a160a060a0503060101820a012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c131c050235a9083851040335d540450c0f5c060101b732f3612601115b070132d4701037095306015b33af018003031b3d41030202b35a02043d380952040136da180409035006015b33af018003045b01062e2d33d7583e050335ba58281604032e2d34af030534c2010633e7483806064f060136da15020436e303090318050236e6090310040336e31309030848060133d1601003090645070134aa0401830128050236da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f0602018934a664370705060302e8338e1040200910070436da1c09030436e31804030c44060101e0100807040201e0100e01420501029e4902018c09100f070301e010080703410601101002021801030c0c04090403080802021c01030c0103040440030136e3080403213f060102d231b85030570502029134a90c041c30060234a2200840381f3c050800,483) else (0x1c030020501c12f0205019f0e2c030503018027110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a767073108190601318a0180370c14210602028f32a240041d1706022eea02d6166a1f41060332dc01804020100502192603020c07050418090132d301a70a0e0a073007022c329d250194046703360808270919060828100201895b33c9041a60031c090f290b0301f730df01c02018050301c02117030332f004aa0d0709070602080f20094818390611090101b5019d32a9072f290829100901318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e49018622040501c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b90739030401b70a38030401c020190304517f050c110605070201b2101707110e0203080201c038020501e0180703020c060102d6186027084018070232dc01c00f21040302e9019d32a9580f110604019d5a30e701c0160505019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e0908010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e6010701c02011030435ad1c7f0908012f010e050a0201c0201f030401c030020501e0100f03020408070031c204052801c305012d33af423e0193050102e30f0e100b070182050800,565)))) else (if page<11 then (if page<9 then (if page<8 then (0x30e6018040071910140701048931e1045c4105032d30db1f1c04019c210c0802019f1c41030401c01b21030433ad01bb25030501c0201c030908060102e9019d3291430c370a0c0411030b0101c020100f03020c070001ca31fc10080187050101800101328c01041008474004012020020110010330010220200202100102380810030140020e0301380802014002060904004431b718370960060101f81731fa181012250950090132dc78081f28050233ef0f1018040232ff018f020433fe100711040202bd32a558286707020f080203ab30df5828420d060233fe01065b33b601a017040533bf01f902062c5b32ff01e00e02080741090101e30d0807033e06015a33cf06020198050501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c06011958670302028f33e77a1d040336f00105018a05180839050101f932b83729040231b80180370c1d30060136d70f0a0f08071928080101e1170106051b060234da201027102006032f96028c3711201807093017180b0201b5019d31e17e38030e0702019d31a9724e2e0a06032d33f9020632c701c03008040301c031020434b37e3a01070721070101c03807031e0501019d1730be5401981003150d320a035b33ae270201af18060301c001300e040336a14f29070509051c080900,505) else (0x10010202200201081802014001022001022010020202100201019d5b30e6018040010608070a170a0c010808020131d10231330201860602201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e010938070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e300e010918060101c502191e040335ad4737120d23071701110a0101c0201e010908060130b801c020100906030e08000180010110104003010180010320023e030131b8018040202b05012d2fa502bb24110c0c7324090140010210010204200201318a6120105e0913070140010220010204100201202002023010040301240c0f0312050301c020100c030501400103019d3382152904032002020d040033fd60130903410601027e6010020d0603018060100c04045b32fb01804f0c1b06030909022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0234b875018b030536da0106038f0c41030436da113c030436eb2b11030436eb0106039d300c0309180c0700,436)) else (if page<10 then (0x202002021010100301019d319101800a3660060201b5328d0180184b1c03043a09022d01f730f001e01f09092f080232ac01c03f07021806026e31c068582010060233fe210f1804030102d031d908018f2711090f090120020e030130df03d10408070c060220040c030131c0019f241d17050233af01032008020230e36e01986a040a106850090332ee01a719210403019d5a30e7019f21161a0708090101bd12111f0905060101bb14111f090311070031d7180a0e1901a006012f9f0380020332fd40080199040131ef40020231d92020019104015b01f731d7292017060232af010331d940020331f92008030231d3250b151b040189070131e601025b31b90180030131ad4079030130c001af141d280502318a1c03110c03090418780a012eea01d6019619312801770801329908137604012020300302020c1f6104012f8902c04056040231d940464b04015b01f61731c9405d44070101e01f0302043806013299085e2b040132ae01a808100f300928080132ae01801f0819480820080102be32f31848710502180a5e030201c03f03020418060101c0102f0304020a0608100a0131c320200185040231f920018303033299087b020c050131d940020331f9200189030231db40026f040201c0201f05040301c03f02051a061903020408070102bb01cb5a2eed02a83107222f03113004100e0001800101602040030101f00f0438040140200f0300,527) else (0x1c0200117040401e0010e09010605070101c020180703021407000180010109100f2019092650080102eb2fda02e80202523709084f0a012d01883087039e77050202ec0189020303ec0920030202e702019c030302ec0199020333ab226d030303e7021c1040050120010310023e030120010310043c03015b01f730f001806001022508032c5b32ff01d7090e020f080203ec29020320010310080202020638030134b1612f081137060132c502e97c1020100602338a48780f30050102bf019c2fd2020282040203317f0a260c0133ae4f0203183740030230100202019d31d80801b7040333ae06126e040301f8329118214d050333fb010432914f37030334ab0104019d3390020432a967070904022e338a4537040520070132c502e802020189050531bd02e8047a0e01090830090235a30e010325191f070110021e030110041c0301049d31c2200121018d0602049d31e201211d70060233c6202050480502019c2fc701e101b60228070a080302e9019d32ec2b03050301b70930010e050231b7018f0203100103019d3397020432910186020431d8724d0908050232e9018801211d1356070302eb019c329a460f310718080136d830020636f018110e010915070101f107010605050201f00807030213060132ef400202338f01034332b62010110500,490))) else (if page<13 then (if page<12 then (0x32a2010431df7a02041805000180010103f06002010840020104a82802014331d906610402380820030104c0010201c0380701900402018001034001030810100301319001c03f090810090701400102200102020802013808020201c03e01050c0187060338010318010302060217040036e1180601113006014331c70180403806060702018040380601051c070101804038071105020180403e0305018078020601c0380601050c10070134e807221807031607000180010131d21603071007080a0802041c02720401600101084002012801012401011e01013c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e30106039c0106039518040311050235af01a4020536e3130903080930070136e4010534d4010503a1010503963704030336e3390314040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c010603953804060e050202e9019d2eea03f33307020f0203100b01028e34cc1c07162b060231a769772010050201c12e090705140600,409) else (0x35aa081801a00404019d5a30b701c03f110603019d3191018022021c3f0908100a0232f004b7020434a80709200199050436ef380709040201c0330507040101ff050c0110050232ae019867070a0b060702081801c00303200206030135af019b09172405020180403f1113050240010320040419040002d22eff0297091f1101900701328f0103202001890301328a01022d31df020231ff010331bc23020231ae01c03f090810080702329c02040180040131cb407f030131f92010030233ad1019030333bd08110779050130b801c01739700501308a01c02018031606022f9602c31120180709016f090133d601030233e609181810126e080101b231b908514805025a34a0232648050132a2010323010302043d4304015b5932d6423e3e42070101f80703023c050101b533ae18102629060232c6681810301f31070101f8071130040102e9019d32b9271009030c08290a0133812858030233cd10020332a008110751050202d331de1a2f091947070232a7383128040132a2010331df5d230301019d32a90770040233ae181067040231cf102740040233c511081f310f060233d6084f0709190601319043250b370e083f030608180c01339f3848104f081807021731fa28085f0811070131c94019076910060132a237202009050130da01c818011e090305300902019d319101a8183f0908100809013288047c04180500,516)) else (if page<14 then (0x329118221558050133a757020333c6380203329029020432a910271048050132ed0851480402592f32df592747060132f62068100741060134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140050108023e030108043c03015b34af3e01053b06012538110f3805010180601f060b37060101b01107131e07211722090201af2b0e172117111136090132c401803728040225381117040225381105120502348101042f33d4019a030308100202018832ec2a021c100838100f0a0203ab30df582842050334c2018007030d0502040c020233fe17020433e620183811060a0730090103851920172117111001072f0b0101e0130507052b060101801f28030132933737210401329118020333ae0612030333b80e6f0302082002013488181030602a0602021e020101b5019d31914c020a07091805034741170e0110010231b801b70c1d0f050232ff01c00203348738020335bc03072a0710060132ef0103104002020838020232aa4f0203202008030132e901e0031c1130060201c10e08210402338f180191030336ff01160a17050202be2e32cb437a1607190800,457) else (0x1e024003013c0101200103020838030120010302103003012001023e0220030101fe01090522111f07011c0101400103020818030101e801ff0c271d050202100202080810030134ab02130d04010180403f090b040a07013e0102202002021e0202010180601f09090629011f090032b201021732850180030130c001cf111f05040169080101fe0105040830060133ac067d1f040134b1100f1e04000180010133cd7c010b084f060134e801031c044003013e0101200103040838030101e01f03060833060120010304103003014001020420020133cd7c010b08301f07011e0101018040013e0a07130701101002013c0102202002021c040201021d0200328601022d31db018003012ef102d92018077d060101fc0303060830060103980105038d3c031110050133b201024332d9020231ff019d020233c21b02710402019d172ffa01c03f09081060220a0201c0201c0302200c020e021c060033ac01a702010180010133c638020232fb01af110709011717031e1758190d00,381))))) else (if page<23 then (if page<19 then (if page<17 then (if page<16 then (0x1806f100603380601018701cb30c030018f21100f0901071f0902360f0133ac110f0849011e0c35090133e960220e04020180601f03020c060203d931b71b027c1f0907030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f09010707020180601f03090530070135901b021c7f0908012f090133e9600f100905030180601f03060b060230f001e01f0909022d070101e01f03021305025b02d0309701e01f090907030180601f0a080629070130e302ec018910031d2107010180400b34031e0601019d319101801828441c070130fa018028183f061b0701318a018708022f20060232ae01853b3f0905020180403f0302040602019d31910180404505030180403f060318060134eb3f080801b00503018041023c0a0502018040013e050517070132dc01802f18040330e601804304190502019d31910180404205030180403f030e050201f730b701804048050335aa01072d34e93f081801a0060435af3c400305019d31910180053b0505019e319001800a363f060435af010735802d3c4f30050435af3c5f20040402a532860408400f09070335b03b450a300505359815019b030601c31c20030605030180403f05040401807f020602a601cf30030204060301ff0603080402019d319101804049050335ad0201bb0304319001c03f0a071006010180403f0504090f0701019d319101804044040c0c080102eb33ec3f1804020180403f140409060132ae0198283f0908080808010a760a3709152009011106200c000180010135d81e384702401f0700,590) else (0x36e1050a1806230601038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e010108040321019b05023c0425030036da0c09030436e3010603a40106039d080403210502039d0403101120060136d703110403101918080136fe041904060e0601039931ae01c0300f09010a0c41020a0c0101b70a260a0e050231c2027701051c1d11080301b70a300707050234c90f053408010605080101c030080703022407000180010132b801037131b1086f040133ac5f020232b801034331df020333ae2837030232c02f02021028020240031518030726070225400201040c30030132b80103329c02045704027131b9020332860c020332a201040204084f040232ef0103433296020332fc491038040332aa2f0203202020030102b13f0908701f06014004020202021c030140100202020e0202040c020208081021040003f031bf3c1828050202e9019d3291181018600701019d319101801828015f07015a2d32bb01800f08381128090231ad01f0030c090830301f03060b025f30700504030180601f03020406020180601f060338200700,447)) else (if page<18 then (0x19d01032d32a902023293010233c0010433b4010532970c02040180050130bb02b821380771060133bb010332cf4002030709200302338407090f290f69070131c401c3350a1e050231c401f1070c1c0502338418161a0f096007013488010434aa073119215f060133c6225e0301020703023c05010e206003020903021c200501359150020234fa104f0819050131d84079030232fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c51080201f832a9214718050102b310271a0f09014706120a0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03102151080230d15f0e20019619090126090f0809470b0e100133977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a20650402339801047132a97a030333c6010532a96e0c02042806000180010103f0500201100102080102024002010207051c2105012020020101fe01180920170601780810030108040c03014001021001023008020202080201300e0202380103020836044404360703080602270400,418) else (0x134a93057040335b1010434a90186010840050108023e030133a767070a2705012d35b8020301e334de02033486010333d7018702030101b5019c31e0105027070335b1010403970104039309020308200202021e0202041c020234a9018609051b050236d30c2003010290110e30580502180709010e3850070230df039b29081805010810020101c11e020f0f0501020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d32c1352a040233de4f020333eb40020330100202019d32e00204039b010432914f37030303cb010433de4f0709080501029033cd07021048111628190a022f32fc0801a804030187339f3801a7040432fd285827040401b733d75738180811070233a70191020301b6338d18682905032d33f901df0304339f3801a7030435b129020433d7018027030401c01f1207070501100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040133ab0104019d3290020431fa07090189040133c4010232d40180280300,417))) else (if page<21 then (if page<20 then (0x10010304083803010420200301400102041002010e010132c901800903013c0102301002020c040201022d020032d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f0918200501019d32900401830e0501019d339002080b050131fb430c3a070406013490010201cb3285700302338f081863040234b20103019d339702033381010303da010303d7010303d2010303cf010303cb01030c0272030332910180060c040271329b018003032e338a7c04080502040305022c050032f5010402010320010202160a03023801f80708190101ae070102b708081120018f06010180010131d7010502203f6f040120172f030202bf060111062a05680801203e125e04012e2d34b103032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d901870840290500,367) else (0x1f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d0701308902ea7c010e28060231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f0402319001a818013e050201ff030607110f060201b532f20c580847060302bc32ee0818214f28070330e601802f14040811070101f730e1019f0838110f092e0902019501f0010d0109181608022d01b3019d30e101f00f091801150a022d01b3019d30e101f00f0919060f0a0b0135ad0201bb030605020180403f03020406020180403f060308060135aa1001b0030335ad023c030435aa0818217f0503018041023c04030e0901090e0f06032d01e1015a30d0029f02020a1801411637080a07301200018001010e0240030102083803011001030220020208182003013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070135ad023c7f0908012f08003390010232d301024332d102024332cf0180030134ab0103019d3390040f0401338a01044532c70878082e0600018001010c04402d0400,506)) else (if page<22 then (0x180010133c4185f03012ee902e73f180907120702021618380a56060133ac4f020233c4010333ae010431b718370302202030030233c6010418181f030233c6221540040110043c030131b7184d030233de1f162a040102d231da350505174827080110200202021e200301731702017a010203d931e1486704024a01033392023b0303019d32b3022b040333de0104019d32c11f03031030020233c64d1a1004014004020202020c030133ac0104019d3291020431fb186e03023291183737040235b208484e200502329367020333c6184f0303019d32e0020432ca300709040140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3023c050302bd019d31d00818210a0186080131f3120e780401018858338e10401150070130bf02af20090f2022160802339c201008490f41070101862d32ab018f0407339f1d1040110f09070201f00f0302043806012d592d30eb50462a700e1109011d1a0f110f090830140101f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d0109060301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f0918011f300800,474) else (0x80237030004b1010133b60102338801024332c902024332c70202019d329b020232850102338705018003017132c3040878050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b016f0601338b120e180a69060131a501b13708040332f91b1e0a071063070101c335060121050201c0380601051c0602019d309b01b706381b0603318801c03818040301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e310306111001200406028011270a070703106009013f0a070703060307080308102b07110607030e520a0101c03b030130050201c0380601052b060243308402801206090117060c270b024201b60711111f01111f090201c03f110502180602019d31e9101a150504101a070e10050331b601c34d0d040302b803152a1705043c0707090712060201b718260a21050331f202bf0a30010707130f0902019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06047501af1131060806040e2a07050207210151090102f33b010701090601090f2714160d01010d1e130505070a10090305040105020a060109560a020a01c035030601071019470a0b0171329b7b0504017130c701f5030c0c105c04360a00018001014201014001010a010108010103d3010303cb040333040001804f2009060105320800,526)))) else (if page<27 then (if page<25 then (if page<24 then (0x35af7c06030401fc0303060830060101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc0309191f050101fc0311130419060130fa018523183f053c0700339501014332bc020101800101202066030133d00261030131d9401056040140010101fe01090833050102bb31da018025040101fc0309182105012001016a021405040104010135a4020b1103021b03030901023b020031c2102901860401338901022d33870180030101807c03030301807e012120050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c049071060070231e040203b0214063a080001800101019d32910a7d04013c0101329b0e670804010439020032c401800f10021f30070131b8018008391f38060003af010238080180030140010308047c030140100202040c700301041c60030108103003012020501624050108200202101020030101ff0e0a091d050201ff0e0a0c040333ef01021f02011a0a08013e0208030101fe01110d0a19060201fe0118090f050301fe011117081107070135a4020b013604060133c617085002370600,447) else (0x19d309101c0013e05055d01c0112e0905042f30ff01c044040501c03f05030501ff030204040402a43f070208050302b1010631ac01c03f0a040426019a3f0703071007023001c00f09180f11010f090201fd3f0502110960070132f1401f5e040102a43f070a17050233cb01032f6f32af0303019d5a31d608040202a53e05020a100759080107111017072906022f9f02b13f09270502022028030333bd01042e338f0818040207029d0738071a060330f301f94602180f51070133ae181008500501221d030e100109084e090131df1020090813114c0801019d30a901c02e1109060301c03f07030707030618090201b40101f62ecf02df290711480901019d31d1182e0a07091801470a011f2009082a050240200b460401019d2fd502023801c00304211e020711263a0f0132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b07010565021440050001800101040c300301019d329b096c040233c302660302023e023f040001fe01050408050201fe010c0530050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff090510040301fe01090f061211070134c901021f02011a033e0900018001015a329104104005013801013c0402014002023d0400,523)) else (if page<26 then (0xe1a0f031d1006041a08160a1007080947090131d0430e01c0102106082101460b01450101028f33c90e6f4005015b34b60864023e060102023c030133d51109011d0a072107053b0b0102bd019e32a810081f060235ab027b030335a91f0207011d1a071107100b02020e0202040c30030102bf32ee5647040235ab027b030332ad18039a4b200502021e0202041c020202e933c6102704031010020232f330660520050101b632fc180f30050332ed0206510f39060218070a0e290f0603251801e006081103060103340a05310e022501f80e110306010323090a06132501f80e1109010303170a080f0809281f110101fc03030618050201fc030908101b060101ff0c0c0a1a0501318a0180083817050134cc0319030301ff110b0c14050103880c11030d130601019e31b808681008400f080101ff180414040201ff0903150f0c06012e31aa02ec071008093f080201b5019d31a901802d32060201b4338d121f1f091728080232dc01802f18040231b80180400f080501348a01800749040234b21001800303018833aa183f39180741080033ac0102338301022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03016426019a1f2009060301c03f020601df20030204050301c03f060308700601038b272303023c0e020232fd400803022f309b642601a910310769090101c03f03020405030c0c091b070218070201c03f030e040302a43f09081060400700,537) else (0x32ef0711100837060233a1063c1e0402338e410751040131a50401d10b10123e070231dc01e107031e400601338704102b040301b530bd02d8082722060231a701e0183712050201b530bd02b71809011d1121013f0b0140370228040101f80105020703021c050101b530bd0387180a27180701100f09080711112706120a0101f807020412060103020c060132b601e0031c0405018a308d02d031100f03063c090201e0100f030204480700018001011001020820020104a018020120010208010202100201602002021010080301100e02022d328402a7080642570703180103080602470400018060100e01050446080001800101100102080102042002010f0c041104012001020801020410020110100202100c02021808020208040445040044019c100f03061c100f090a01018060100c030306070132d101805b0c0a120544080001b7010102920f030194040101800101181028071005022501fa08040a080801093005580c0102b60906043e55060134b16050030102aa17013826050235910848030102080808010707122f090201a74202040e0a07270a07210702019801a31d201f1106020a070901031a0a071809036801c90f091001070a0c0a08170c0331de220719100f0947410900,466))) else (if page<29 then (if page<28 then (0x180010110010101f00c03030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010132dc50301f28050101e333d7020332f5010431d90801870302019d31d9503f040233fe010332f50187020335b101040393010820040108021e030132ef31022411271117080133d413483f040233d4130186030335bf010434e801045b34e60204348e010434da3037070110060101e301f6328029040301e301f6329019500f060108020e030133e9630c19030c06012f03d731b5313f050202e702018c030302ec0189020303e7020c030303ec0920030202ec0199020303e7021c030332c503e8021b04031010020220181f160a05021001030808080301019f32b827210705012001031002060301200103100404030101805d0a090f0501490800018934a8080801a1050132f620019103015b3587020233d2010233a701022f33a50180030132f91b2103021b10116f040135c1010332f41002032f34b0084004023384211f61040131c601b31b270960060132f91b3203021b10225e04013394010332f420020309174051480500,404) else (0x1e02100301020808030110100202020e024f040004b1010133f8010233cf01022d33cd0180030131f801072d31cd01e0100e0a060301e0100f030501f00e01050438060202a6100e0a0705042810090202af100f093503400701018633a320080711080722090201e0100e014602394e08001c01030c040180030120010310087803011040020208384003010c0420030110010304081803011010020234e801031c0410030133cd019f030d04015b34e604070905012001030408080301101004030101e0031c03060906022001031002024d04001802e70201b104011802ec01ae03012d30b502ec09200185060133fa010233d101022d33cf0180030132ad1802e50838050232ad1802e5103075060101e7090c0309171c45080130023e018c03110304090f3d0b0202b5100f0918100c44080102c1100c020141060201e0100c03033e060202c408080807053c070201f00c03030638060201f1030c15080403050c30400b013201ae0b140310092002080a0201b501c8081107092f21013b0a0132ad1803e8023005011803ec02021803866603022d30b502e61f09170a18180d2e0b0101f00c03091805011802ec019a1404012d33ba100183040233fa010433cd027e03022c33a327384b024c0700,466)) else (if page<30 then (0x349c01022d33f101800301028f33d2792604015a2d33cf6b040706015b34ea040356050001800101082002011e0101101002012eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c01020404020102550200349e01022d33f502022d33f301800301038d071110040134ef01025b33e64903035b349f103e060501359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e040235c601035b34ed020333d710473f040331c202c419212d050303a30104039e0104039b010403970104039301041c02621804030c020a030333e70180060402540600018001015b339f0204770501028009480302318c0280090f39050201f010093f093f0601100818030133a30467030202ec0189020331d501e0100f41170603038666091010050104a00e02012004020202020c0301046810010e160a070120080851040001f00f0302041806010180601f03020406020180601f0603085007001010018003010e022003011001030208184f0400,380) else (0x33e76d13030132eb0e32510402319902be29380a17060233de096e02106006000180010104041803012d01cb30c001bf041d100f090126025f0d0001fe01050408105e0700018001011802ec018d0302020e10030131a101fc0318295b060234cc0103041c0403012002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee020132f5010143329c020131d92020460401329c0241030131d940020331f920083e040131d940103604012f8902e120100f09012c080120010118010131cf102716040101fe010908130501040101025b0200359d01012d359b0201349501032f349301800302319802e008180811171011060a015b02d031f81e0202035a08000180010138185003015b01f732b8030302d030ff60030333a7010401862f01b331f2303708070134ec04020101b533a5670701590600028e01cb31e828195058070034f20101018001015a010101892e34831047050233d7100c3b4205015b33ee103104025b349f020318073103032d104103011c0101180741370a05011e020803010401011e0102060257030001e333cf01a2560400,418)))))) else (if page<46 then (if page<38 then (if page<34 then (if page<32 then (0x5b33e70202338f010233cf18020234af010333d41302025b34dd120180040179010101e01f030204087007011802e702316c050102e7021c1008690601381849030132ed083803035832f611101719060232ed0830090403018901b532c44818081848080101e01f03020438060201e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c08020196019a0e1104050b07040196019a0e11090803070446019a1f090902131a40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b2d013f090101e01f0306083306020603040a07090404181b0a0231e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d0801019d31d008510f050201e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a012708092f040201e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a011f0302043807030e28090133e71f020307020f19073a06020711070c05071118080302b00f0907090f19101909025b33ca27120c18071208025b319702c81f3805035b33d6020602d131e0280f29050301a001901f090f19100f0803011e0a0737080a070201b430bf02bf21074106031f050507160a100f0901270b0134b1130617210f0b26080118039a4d021d050135ab0d12090803111c241c0a0130e3018601e003250830261a090134f0010334c26d13600400,570) else (if page<33 then (0x180010102bd32fd020335b20104019c31d908285f050135b208480302019d31d93003032e01e033ac0304018733cf0803040328203f0401329f01b008280e2928070131d908483609050132fa2b57030234a90828071040080701100404690400018001010c01010801020e020803010e010206026703002d34bd02022d34bb020233e3010201e333e1018066040001800101081002010e01010801020c040803010c0102040402010265020034e801022d34bf02022d34bd0180030135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd027e030233ce204033040235b10103039f0103039b01030397010303930c02025d34b10c740a0264070031c2019802010180010102bd019d31d33e18103707013019180302082f020132ac018018281f050102021c0301280102020e0202040c1061040034c001023497010233e90180600300,344) else (0x34d6010101e301025b34d4020133fc0101018001012f34bb02710401349e01032f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b10940377205000180010131bc4a020135ad027b10040131a802a50302050e640f080102020c030102bf338b110f18180a1402710a00358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018833d502018004015b34ba79030134af020a0274050131c2206903015a33d7072059050135c1010335b1010433ce1002035d31f102be0904035a33d707400402202002025c31d701f00e061c200739090131bb02e50927103021070135ba60020235bb3120030102be339c27090f0918070101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f027006000180010102040c0301020e026f04000180010104020e0301040c046d040033d1080187690400,387))) else (if page<36 then (if page<35 then (0x7501eb0302080709070803060b020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0031c2010103ab010103a7010103a30101039f0101039b0101039701010612203b040133c70106028d31ba07111020320701328c0226030107212f030231c94008030202ee071a280403338627040607072307013f0908101a050131ba3f18180b050101c020100f09050101c020100f040201c02018030301c030020401e0100807030501019d1731d22718180902018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c5018601e0031c090830227e0a000180010118039a4d030201ff413b030202f5204012040201d601c70f0a100f0a08027d0a0035af01022d35ad0180030133af01fc0d261140060133af01fc0d124421060135ab027e030232ad18039a4e04025b31cf01f8071110203a027c0a0003840102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20467b060018039a52030101fc03020301fe014140040103852d133f040102f52040177a050001807702000180010104020675040035db010135ad010134ff730200,449) else (0x1a701092e020f06037501af020f31050401c0032e0e04030f01a0074204040191071138040407050c101e050501b0110709010e0f0a0804019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b1010701b60a2e02080721070230b801c0172804030199070729111f06035b32af019f59040402ac071a38040401b70a020501c0013703040703021c040603020c101e050533ca04180b021a1a070401cf0107019f1a20030502d91e021804045b32af01b72a1707060301c03801061105026701d50209100e190910090302ce062307090e060201e11707050c05022eea6c6a018f10303007032f9f02e10f11040401c81116030501c812150a1f0503018d01c003130a07021608032f9f02e1200305019f22020601af121f030530c001c0031d0405018a0a0401bc041c0605018d0401cb040d050502d40107029101070289010701f116020602e10f0207019d30c101c0030c070a070501e13f09081005040a01c020030d0f06031f110f11110e06030401dc010f0405019d30c10401d20a040c040b090301b709013e080503029f3807050418080509090212200601060b060302b61e1221040402b6102e03052d34b9220f07071308060101870b00,476)) else (if page<37 then (0x100f39030412200703040b1d100106050302d90804200c0403080a090112080f092202030909090138010220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e020803011f031d0a0711060301c02007170111060201af1819100f0503200b050703050307080110030617210504019f1031030501c020020501af121f030501af181910040401102908070906041c140c0309040f07030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1020702b7070a040c010e070301b7010801a70a040c040b06030401dc040c010608070302b70722030431de0198111804041302ab0a0711050401895a319702bf190505328101072d2f2d31ff040731a701e0020602be0a100807050331a701e007090b050431a701e0020731ff01d010100803060401e0100902044106020291040c010e050431a701e0020702be0a100b04033e070201990711100f1130070201b0070a0709010e0f11210101870c00,430) else (0x1c0200f0f01090602060204111f050302d3061a1e0106030f080101d0091e021f050307070a1f121e06030185019f0752040401c02018030401e10e0907050d060102be011903042d2f2d31ff01d709100f080301e010090604030401ec0405030338070201d70910030501e007090f0335060201e01906053305021e120e072905020705030a0f020d191f090202aa0e3a081e05025b32f901b7390f050301b709310e040301c00137030431de11181904045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060238019f09100f050501c106020530c001c30419040401c3040f0a1005036001900f09073106056001900f091820030d0803190f20030434a60b0110270505300f07030501e7040311040404060e030407090f19040534a30e011027050602d40107019d31d40c0907111607060a072003040a07090f0902019f1e2a030501c0200717040401a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d100404018d01d603070907030c080202b7071118300503329001042801030819010e0f2106032d31ff3001a709100f111f090331cf030e1008021e011e090301af121f17040332fb1110161110060302ac2237030402d90820100404572c02019e090b1005090e110b0508160a070907080a01870900,519)))) else (if page<42 then (if page<40 then (if page<39 then (0x2d32f901df030501af3002050a1008071907031f080101c0300807051d060102ba15090111271807010c10030503042c160801040d110e040302be0121030402be0a18030431a701e0100807050301e00712060403110c07080430060202b83008072105022d32af01c00f020f1f0702029e1e0a0e12050330c302c4111c041e06025b02d12f9f02c048050331c401b7093f040331de01090738050302c910111e040333b511020302c9010602bd10210e04032d32fb01c038040431de011031040432a101df19030401c031070710050201c03807050c0d06026001980711103806030185019f071c360503019f24020407111335040330b8019f19172905030722070f1a0503019708043d040402a507113004040a1008071105041c0c110c180503019f301217040301b007490304019801a61a03051001b0102f040401c0210e030402b30141030502c9010602bd38020502cd01061001c0020601a61a2803050a1f1108040502ee0707090712060130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e270108182106020711010f1a07051c080201b001c33c03044902b7022d0e130f01870800,444) else (0x1c1021d13040401c1022d030530f92d031d030d030c08030401dc040c040b0306080101c020100f040319071007050305070201c0201f030401c030020501e0100f03042c0b05030c05040c141c03090303020401880a0001eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e820020234b11a17030201895a33d70f19073a07010711030d080304113109010711070a0818060202a40b071e1230060101cf10190601052b070102b00f09030d08071929090102af0509012117280701319902d8080720050202a7080601211d060208070d0b04110603018801b629020f050331d8070109100f0f020f09024f01b0220e12050302b8081021090e060201a80705020a020e2808032108071904035b01b3019d31d10f102011080301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020534b11c020b040531f302b30b0a100b0411080402d231df1a08070f0208080301c107073b04040a10080712070707027c01b709012f0a0507022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba05090118291f01870800,480)) else (if page<41 then (0x1c0201c030908060101c020100f0302018c070008043c0301380820030108041c03012010020238081003010838020220010308180202300103100808030102b30806011f2018070201c020100807018906000198071a080741060101cf14100c040301e0100807033e060101e010080705050201e0100f030401e018020501f0080703023c060131c401b7093f0402061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403018801b60a310404019f2912070721060101c03807031e050101c0300807040301d908010605050201c0300f030401f0080703021c060131ad01d00a0e09180601432ecf02b611091e021f080230a701b00752040330b80106028f432fdf01c00405432ecf02b61a2018060332b101c02117040302c9102f090711060102c9102f030d050334ff0d1241040401c03807030e05012e309902b13311070510080201c0201f030401e0180703020c060101d70910030501e007090f03350602018d01c00f070a1f060202801116111805022fd84202a3030508371a0803308d02e1200304018d01c0160305018d019f280f0a100603019101ac142803050f070201c3041910030c06020283111e0f0109050908010801d80808080a050336080a01019f1031030501c020020501c31d1003040401af2d040c0f030601880900,500) else (0x1c0201f03020c060101f1181817090709070101c0201f09040201c03f020501e01f030204080190070010043c030101fe0109270401400102100102022002012001020210020120200202201e0202319601f0080718050230100202300e02030101c020100e01018f060001b001e0100f040401b001e01e030501e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602af30020502b80a290e010918070101c02002050183019f0d1e161e0604019f1e2a17010908070101c0031d030d0f03018e080010104003012001031008380301400102100102042002010818020140010220010220010302b13c06051005020410020101c020100f0401043c0202201c0202300103100c04030101c0300c030401200103100202018d040001e0100c030306380701030c090c0c200321080102c5010602c0010602b8010602b5300c030918060101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030908018c0700,392))) else (if page<44 then (if page<43 then (0x4043803015b31e746019a031c09040b0f0a025b33c707111f080729080132cd4002022020020233ab010301f731b6100302019d31e0370303019d3290070920050101f0030c091b1d1f070140021e030140041c030101ff090310251b060131c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d3297020402f7090803020206020202a430200303040418030131ef010343319640030210300202328f01034331b602032020020201b927020301d90719100401029107090f19050301e0180f0a10050232fb11170f11090f070140010320020e030102c03c03090705024001032004020201c708111c030c060133cf270434040202b8211e2104021018020231f8270810040240010301e01908030202d9211707040202060202019f30300303040408030101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f030204380601303102012b010101c0300f03021c060101c0300f09040201f00f03020418060102ea32f91b371101900600,405) else (0x2a7050901070801112008080b0102b7031807112d060201b70c020501c0031d180705022817032104030196070060010101fc03031e470501044002012801012401011e0101100101400102380102040802013c01022001dc030a13143307020404020102c841020302dd010402d4010402d1010402cd380403019505000402a90205070a040242090102a4180d030402bc0409030839060102ad130c080435060102bc010602b9010602b4010602b1010602ad1804031130060102b8142904060915070102b937020502cf0218040c0414070102bd010602b8010602b4010602ad3804060e10060101bb14200d0309060102d9170721040202d0091e021f050207052b29040302cd1721030301ab1129030402d9010502d5010501e9010501c520180705050101c020180703020194070002e7020c030302ec0920030202ec190203101040030120010310023e03012001031004020202023c030102e7022c030302ec2902032001031008020202063801910400,373)) else (if page<45 then (0x2010020202cb09070c040202af010602a81d07080430060102ad180403112b0601083002022028020131d708100c1b2106014001020820020101f807051d2005020201023801f807111f11011e08012d319602c9010f2f060210010232ef07090f3008060202c9100f190710060102af281904060e0b070131ef400202328f20020201b927020301d9071908040102bc1d38030202cd1b1d030207031e031d18060201c028171110050202d91e11030302b4100f19040430d60119030630d60a101e0a0709070801400206030134a604184404024004020202d9010501e9201803040199060001e0180703023c060101e018020401e5130711040202bf020407030e060201f80703020c30060133ac28020102b8141119121106015b01f731fa2e10050102be37040606040c070202ae37041408050201c0201f030204019807002001020240020120010202080201201e02023808020197040002ba010602b7010602b2010602af010602a71806011105020703040a0a06040e30090102a41b0601110f2107014201b607031e1a07070302aa35020502c70216060111060201c0380601050c100701071101060a380901960800,436) else (0x1e02019f030001e01e010938050101e01e0111040201e01f0908300501232001de01051a0a0216200a0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060133e8040739040101fc0303250402040838030101fc030c0c18050220010304100202080830030102a1030c190309042b0801400102200102042002011e01011010020102a4301d030907060101fc030a52040201fc0309084b05023c01021c04020102019d020001e01c0311040201e01f0204000601fc03090830050102a83c03030915060102a53c03030e1006014331d90202019f5d020201e01c02019c040002b00711030231d101f807050c050202b007070a4f050101f80703021348060101895a33d7030332ff010333cf08020333d4031047040133f0010233f9010333d001035b33ce20030202b7010402ac0719030233ce0917030202b007110f040233e608020233d7100740040101f807050c10050201ff030e030d3f060120023e030120043c030102a4180d030834060131f302b00707290502338e183001990400,411))))) else (if page<54 then (if page<50 then (if page<48 then (if page<47 then (0x1401010e010102b82b0c090401400102380102040802013c01025b32a901ff180a0e2007020404020102b445020202cd010402c8380403040140010308020201a5040002ad030c1804030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a8080403212006011302a4020308041f1213090102b8050307170a130d080102b811380705050101c0300807030201a4070035b752020120023e030102023c030120100202040c30030131ef0103433196020301b9010320202001a1040046019a01021c090816080202ab0830071a050101c31c200306050201c03f060318050101c1023c030401c31c2009040301c33c0306040301c03f0504040301ff0603030302b1211e070208100701211718030201fd3f0513040201c31c2011070901a007001e02400301200103020838030102a20d130b35050120010302100202080830030101e005021701280601202002011c01014001030208180301401002020808100301019d329002130d05013e02019f0300,381) else (0x32ef28080720050102bc080403211b06010830020218200202211718030133b301024001020810020102b007070a07092007020804030d0b04110f080102b007071a21050202c9031c12040202b1070831090502020e020132cd01036f31e0020330bd01042f9f02c0400302019d31e0020402bb010402ac37020311030d080304030c0803019d3290020402e307090804012e308d02c91f040332fa1c020b19050201e130be02e8030401cf29110303080403210404150318090c0807070140020603014004020201c001300703040601072d01f00f0504012d0e0301a90b005b5b32f5232c050101f008020401f5030721040201f80703021c20060101c030050a09050101c0300f03020401a8070002400201400102100102020802013808020202e30e0302040101b709300e040201c03008060101a7060002b6010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b30a022e0807060201b709300b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f804032004011801a50200,423)) else (if page<49 then (0x100103042002020818200301400102300102041002010e01013c010201ff0418052b050201ff04180c2405020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001fc03090731050101f00f091820050102a1030a0334100601019d3290020402e002080b040102de0e050301339001026f32a302022f9f0383020233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010434a906010840050110023e030110043c030131d101f82803020f04029d0704032d32ab01f8010621060202b001050191071011040231d101f80711040301ff03020c040301ff060b10040201fd07130e2f050131d101f80721012e06015a32ef07082805022d34b8020333de010331e8010310010302ba010402ab0920030231c401b711172001a90600,373) else (0x41c20030101f00e01211d05013010020140020e030102020c03010201fd020403053302010a0a0101c03e0105040501b1070001f00f03020438060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f906050517050201f00f0309150502070305050410060306080a0f080502020b010912020420080101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d01090714080202b0010732b301f00e010919060301e331d701f00f091801021d090101f00f0a18061906012801c80f090304090f03160a01030c0903090c0c14080111072011040101090503060a0e120e0901030c0903090c140c080101a90e01090714060301c107070121050413029d0e01091806042d01f00f09011703070302a40f09190213060232862d01f00e01091b040f0a0a0102b31020090801b006000e024003011001030208380301100103022002020818200301301002010c010102080803013e01020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040801ae07000c04400301100103040838030101f00f0306182301ad0700,480))) else (if page<52 then (if page<51 then (0x1e10106070a050331d101f8070a0710060201f80711030d050202a50713020c050201e80810030330bf010702b007110304019907070a070920070101f807050c040301fb04080911050202b0071110011f060101f807031e031d0601319702b028030402b0072102021c060101f807062a040202b00707030302b703020229050201f107070c05050301f807140418050201e331cf01f807180a0e070202a50723020b11060134a3030309190b110401b8090006024003012501f9060502013a0701021030030102a4021303022501f8030411042d070102b0010532ab010631d101f8071110050201f906051309210601080103022002021010020201f80705130a050201ff050c10012006010213101d0401329601b10721040302b007120f0f12060102a60e0901210f0601083802023e0208030101fe0105011b05030501050c07032007080132a701fd02060635010408014001020802020102b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f80711102001b606004201014001012501f80703152e06010a010108010102f7010302f2010302e3040301b3040010023e030102023c030110083801b10400,451) else (0x10501030e0a061a0801090718080301be060004023e0301380101021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1101bc070033b101013295010101f701024331bc020140010101fc0309182105010401010201bb020001fc020141040101f903031e2305012d01f00f020205011703130a0101f9060a300701ba06003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b040201fb0403050930060101f107050c040301a907020501ac04070a0729060101f80703021c050233b2010532ab010531cf01f80d1b040202a5070204319902b10608040332a601fd0c031905022d2f2d31cf01f8050501e1010501c9010501c1010501a907020431d101075b31cf01f8010611060301f80705030401ff03020c040302b0010631fe02a507070a102001b80800,433)) else (if page<53 then (0x2001031004020202020401c9040001f0080703021c060101e0100f03020401c807001001020220020120010208010202100201100e0202080602030101e01008060101c7060002fe0703040a0709010701090b0101d709030d0b040301c608000801020420020133ec07110301080102041002011802ec290c0401100808030101e00711030201e01008070401100c0202180103040404030101db1d020301e018020301f0080403040108020201c5040002023c0301020602020404380301020e0202040c0202080830030101fb04030e27050133c8200202021e0202041c020208180202101020030101ff040d101b050101fb04031e0402081902025b31cf01f906040401fb0411101705010c10140c040131cd0401fb04111f0801c1080001ff0302040830060101ff03020c102001c0070002043c030102f0010204043803010808300301041c0202101020030101e01e01110f0501023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe010908102001be0700,386) else (0x1e01f0302040801d007000e0220030110010302081803011e02100301200103020808030110100202020e0201cf040003b1010101f00e010918050101e01e01090801ce06000c04200301040818030101ff030910140501101002021c0410030101fc030309150f06012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd04001802e7023104011802ec2e030101f00c03041d050101e01c03090801cc0600101004030101fc03020101fe0101cb030033e0010201895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b34b00203015a33d6030331e0010308010302be010820040110021e030110041c030101ff03051018050133d001035b33ce20030202b7010402ac010402a40719030210100202180810030120020e030120040c030102ec190203101008030120010310020601c90400,355)))) else (if page<58 then (if page<56 then (if page<55 then (0x30f201fd07030e0701e1070031db010101ff030204081001e0070002041c030104041803010390100201021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e0301020e10030120020201dd040001fc03030e1005010102030408020e0201dc090008021e0301081010030133d018020202a407110801d9050001f807030e10050101e1010204110709070101e1030301110c0401d8080006022003011c0101021010030101f8071101060a06011801021e020803011e0102060201d703002d33f3020102b7041f030101f80601111005015b33ea040301d60500080102042002011e01011c04080301040402010201d5020002b118020202a20d11020b050134ca0102349c010233f301025b01032d33f1020202be010302bb010302b6010302b3010302af010302ab1c0201d404000390010210021e03011004020202021c030102060202040418030102ec091010040103a0010220020e03012004020202020c01d1040001f00f0302041801d00700,379) else (0x34db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c030104040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7010402ac07010801e9050006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bb020201e333e102023389010233cf12020234b10103018934af020302be010302ba010302b7010302b3010302ab0c0201e40400020602020404020201f90602180401020e020208081001e10400,305)) else (if page<57 then (0x35ae010101f0010101eb010101e8010101e4010101df010101db02a9020001ea010101e1010101de02a7020001f4010101ef010101e302a1020035b8010101e6029f020035ba010101f8010101f3010101ec010101e7029d020001f5010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a010101fd010101f9010101f6028f0200028c010101fc028d02006d01fe020201fc020101fb040002020401f9040035b00101358701012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f50400358901f30200,305) else (0x1930101018c02fd020001950101019102fb020034e6010101a7010101a3010101a00101019b010101970101019302f10200019c0101019702ed020001af010101a402e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c2010101b602cf0200358a010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf02c9020001ca010101c6010101c1010101be02c702003596010101d8010101d3010101cf010101cb010101c7010101c302c1020035a0010101ce02b7020001d702b10200,292))) else (if page<60 then (if page<59 then (0x7501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a01017e01017603a7020001900101018c0101018303a102000192010101890101018501017e039f02000194010101870101018401017f039d020001960101018d010101890101018601010182039b02000198010101940101018f0101018c01010187010101830399020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019701010194038d020001a8010101a40101019303890200018f010101870381020034d8010101910101018d0101018602ff020034da02fd0200,272) else (0x3401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014c01014703d902005f01015c01015801015303d102006101015501014e03cf02006301015c01015701015403cd02006501015901015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a03b70200,224)) else (if page<61 then (0x18b2d02012b35c702002b359d02002b359b0200029001012d34ef02002d34ed02002b34c302002d34bf020041348102004133ff02004133fd0200019b01012b33d1020002a701012d7133d003000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002f01012701012301011b048102003101012d01012901012501011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901012e01012603f702003f01013b01013801013301012f01012b03f102004101013501012e03ef02004301013703ed0200,252) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02002d36cd0200018701012b36a30200018701012b36a102002d35f302005901012b35c902002d01b602015935c70200,74))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042).symm
def seedValue (i : Nat) : Nat := bankIn (if i<3920 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<3920, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3920,0x1a6e07403841b00d70648244082029,6,0x3f904ac10161a3434784d5⟩,
⟨1621,0x1b2204c0244090041,39,0xc04336041f0ffe3d403bf079d1e540c2c18e032d1ab021800270e471e9e07087130e280caa352c366068f1e5c3ce879e8f43095403f000186891bf21e2479e0f39162e1a3426a846b⟩,
⟨273,0x1b2204c02440c2041,22,0x185811101ca073079d0f3d1e86135437d04b70384014832a86891bf23cf079c8b170d1a03f02358003⟩,
⟨460,0x1ba9d6467442520e8070835c1400980388180092041014808003000d,28,0x60001985bb07160fe01fa46d60da502320f501ec83010d1e000c7958f2e09543ce458b87f90616135479d0f3d0d1a38fc7228e3b⟩,
⟨3920,0x1bd6dd483a01c20d705002741020710300124082029,11,0x1fc05bb0dac1b4a226008c867311481a3c00187f9⟩,
⟨460,0x3753ac8ce884a41d00e106b82600e206803001240880410148060028010,38,0x40d01900032141030103af0a483d401d6023906000bfc10c81cc1e5612a87a0030b09aa09287970f3a1e7a391471d800e01f838f402900031e963d047a78e3f1e783ce458b868d⟩,
⟨1318,0x6d3b5919d10b805002180e106b826012208804001c40d004902080a403000d,31,0x211829f8732042a3a441d788bd13de35e449a02ff0e70086429303010cf812a87a00f3c1e722c5c187030b09aa1a341250f2e1e743cf415e0225⟩,
⟨1070,0x1b4ed9088241da0e90340154088024,4,0x103a10b86ea8843⟩,
⟨3920,0x10007e83b01c20de0500274118060,4,0x148a1fc05bb07f9⟩,
⟨14,0x1b2204c0244082018,73,0x7d31ade2b1830b0716079a08640330399131224c018003281ea010b86d28898023219cc452052603983d2c1128f41001c39dc7228e101e9e051405b8e3b1c7a38e871f84940ed00928183030b06320c7033e0f2b1e5c3ce879e8f4305781a1c26a84aa1e8021d043e84b70284070802906891bf203f023580030df419543ff81111e783ce458b868d⟩,
⟨460,0x6b234da1e107b03841bc0d806b8330140096048823811808804381a009204401c00a4048008,11,0x6ec2bf87540d5827dc45e8b071d2c3bcc77c06fa⟩,
⟨1318,0xda76b235379d1070834415006802c0124010005,6,0x7298f4f008e1b9c7a00f3c⟩,
⟨1767,0x1b4ed6467442300f207083501500a004e026012208c04401a00c00550248104032008,19,0x3a583f109f80a4c24c020c002b06b819f00018f2e1e722c5c34687f906f43ce879e868f⟩,
⟨3921,0x8003c81c20d4068028013e0910470230110060,4,0x1d2c1f884fc07f9⟩,
⟨431,0x369db22104835c14009c04c0244088041,54,0xd781cc0e702b185640f511ca238f471c8989171a24c024a013a0f5215902f487690dce19f07970687095412dc0a101c20d1237e437d07f90ffe3cf079c8b1706f43ce879e8f4302221a3c26a8d9909a41a3472c82250016014832a80b4001c03f02358003⟩,
⟨460,0xda76c882980d104c0244088041,42,0x40d06a10e4e06ec24a06910ac81bf83b4877b06b81c5839c0526158c2b203aa8f3a1e7a3d0c2550f400f12135425b8142038401483448df901f811ac00186fa0caa1ffc0888f3c1e722c5c346800e⟩,
⟨1318,0x37adba9d646a6c29810007083401980a004e82300e206002e0128092044,10,0x52287ee16ec226039488430d221b5038b07f9⟩,
⟨1318,0x1ba9d6469b73a214c08003c01c20d7068028013a09104602200c005b0248110082029,38,0x28c050604621b5853b02430e7027e045e8e961df01f183f70b6f0a4c397071c8e3f0928178809d05640dfc1e7c3d005e90cf8000c79d0f3d09aa1be825b8f3c1e723cc83fc8b69⟩,
⟨1767,0x1a6d078016009a0490220104060029,12,0x1ca2076c71e86d4006e125037d0052000612dc79e0f39⟩,
⟨431,0x1b4ed9108241ae0a004c0244088041,52,0x16ec0b483e3056b0afe1b9c10a84fa070a06741ae07680a4c07301d20b69035e08940058e2a1c20396433e02bc0d0e12a843a087d0284070802906891bf203f037d06550ffe3cf079c8b170d1a02d0001837a001c3ce879e8f4302221a3c26a846b⟩,
⟨431,0xda76c881ae0a004c0244088041,39,0x12a440d00e602661da07a785830a081590431013a01ae044008d0e3a1c9c06bc79d0f3d1e8613542550f40096e05080e100520d1237e479e0f39162e1a3407e046b00061be832a800e⟩,
⟨1318,0xda7eb1c1e40f00390124082029,7,0x38fc7a7811a10e221707a58003⟩,
⟨516,0xdeb6ea74dd9d1106082440a10007b03841ae0cd050024411007103381900c005b02a0104070030017009002800c,29,0xd001e3e36946260c4d1de622803e307ee0b8e35bc16488980ed60810283050409c219f079907f9158c17881c403a0077c3cb82f48e81⟩,
⟨713,0x4001ca0e106e03341880ad05002440c004c,6,0x76e8ef60e261fb83fc8ac6⟩,
⟨431,0x36440d70500260122041,68,0x1ea224c03d48b6f0592294427984f504083cd42f10e3b1c7438e471f8494071004e8563056407400ef82f48716103a20683b4814400d205180a2869e035e19f0797068709543d0043a04b70284070802900fc0df41ffc05a000306f4003879d0f3d1e86044434784d50a4c195443e8df91e783ce458b86891b321348235868d⟩,
⟨516,0x1b220508260122041,25,0x7680056095c2128f2e1e743cf47a182bc09aa070802906550d1237e407e046b00061ffc0888f3c1e722c5c346800e⟩,
⟨1387,0x1b4ed646a6c2000fd0708354140091030012408a005,10,0x77a0d6b0fa81c5840e8144028c3d0079e07f9⟩,
⟨14,0x1b2207e8260122041,57,0x387186c27e078d0e96119e3bd077c07ee044a0730005856b1b3619f034387f90ffe02d01bd000e02221a3c293087d1b260e201d003be1e5c396471d013a0bd21e740c081af040813540a101c200a437e407e00030df412dc32a86891e783ce458b868d08d63ce879e8f43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨14,0xd910260122041,56,0xb7c1c20276873b0e521400299052410341ebc33986620c0222600070e771c8a39f87a78e3b1c7438fc24a013a0ac81e903cf85e90f3a06040d782040a4c05080e104b700a41be832a887410fa37e47a00f3c1e722c5c3468f3a1e7a3d0c26a84aa01f811ac0018689⟩,
⟨273,0xda76c8b5360fc04881c4092041,49,0x14500161d803c68219016a0e8032c02460e700eb02990524103419cc0ad060111300f5015e0687095403f01c100521e8021d044105790d1a135479d0f3d1e8638e83ff8805001c3cf07a78e3f1c6a38f47228e771c7604682358003⟩,
⟨273,0xda76c8b5360a004881c4092041,32,0x1a482d086e387cd1b2637782690b551970370c70101110ffe2014346846b166e1be86ff8b4a0d123a687668e981e243a6c4750f3c0cf81a1c007068f⟩,
⟨273,0x6d3b645a9b0500244092041,50,0x6c1866515fc261c2680d990efc1a9835601d602881c5856307ff008804743aa867e0f3a15b02b2057f0220394c71f8f4f10c404447890e9c1d363a5c47504b716943d0079e068f0cf83ce879e8f430d0e1354344800e00a4000c2358dff⟩,
⟨431,0xda76b1c1e00700248104060029,4,0x1e9e38fc4300495⟩,
⟨271,0x37adba9da66bc843a14008003c01c20d705d02801320880248104060029,16,0xd1436946e8810f1bb43808473076e130e13406cc868d0cf8000c5a7868f⟩,
⟨57,0x1bd6dd4ed33641ac6d3666e84481900a405001e00e105002641220880340124082029,35,0x1a980dd80390eaa051046907180f1a1f503bf8d96021e0c78405867c095403f01c10052000633ac2b085f30d1a13547458e9f1dea3a5c50d0b4f1e882cdc3478f33⟩,
⟨57,0x6b1b4d99ba09483c81e00a004c82441100720380124082029,47,0x13486c608e61ad6376838c0898103e00f433708a410401bb040381d1100400e474c0e97143423a44710b4f10c83d1042e884b1ca212cc7a78e3d1c7238fc346867c09aa2cdc3478052000633ac3d60f331c8a12ac7a68868⟩,
⟨271,0x6d3b5359ba09403c01400990440124082029,26,0x65c0a1a10040c785a781d1107e3d100df0110027812a807e0382166e1a3c37d0052000637fc2b085f31e661a3426a8f39⟩,
⟨57,0x1b4ed3666e82520f005002641220880380124082029,9,0x39035e22086ff85610be63ccc34684d5⟩,
⟨316,0xdeb6bc84121e808003c01d20ba05002641100710328124082029,17,0x898095c38083b708e6164e37785ed015a104e19f026a8b370df404703478003⟩,
⟨431,0x1bd6d906b1845220910285202000f207803841740a004c82441100720388124082029,26,0x38c003c0fa81dfc6cb04d216aa37686e38831101c04f07a2068d00a4201477a88e90cf83bf47898b58152a0470001868f⟩,
⟨450,0x358c210102878029010007083601aa0a004881c80e206002d0124010005,5,0x3c0e301d703ea077a⟩,
⟨431,0x37adb4ed6308a443a210104881429010007803841740a004c824411007102d0124082029,21,0x15a103a22606ed0e0211cc13406c601c21e8c06bc0290882100a3bd4474811c000619f03478dff⟩,
⟨316,0x6d3b645ac60500244092041,60,0x16b22db849e871800781e3459d877f1b2a13484730d2f1bb4207409e079b100406bc34680520f5838fc71c8e3a1c78394471e8e9f11d219f06ff8e971d303a6850d0b371e663bf45ac031e100a0e0826a8a95023800e408786890d0e3cb879d0f3d1e8611ac001800e19d63ce4088868f⟩,
⟨60,0x6d3b6440d50500244092041,63,0x19cc29908980e04196041407cd00781e346ef0d240ec02c9c3ea0d990ef42cdc37d00520f5839dc25585610be63ccc3468e391ca238f477a88e90cf837fc7678b58063c20141c104d5152a047001c800319d63ce4347887411042d507a78e3f021e0444007068908d61a1c7970f3a1e7a3d0c7a0013c⟩,
⟨57,0x369db220500244092041,34,0xad081d0efa3768473078e17ba364c01e0f4002780c78402811c007238e871f810f19d63ce4088868f0cf8000c7970f3a1e7a3d0c34384d508d61a241c1000e⟩,
⟨60,0x10481f40e60710300168082029,16,0x71a02d439485fd059a17f83398601095403f00018e681cfc1de043a8877⟩,
⟨60,0x36440a004881c4092041,53,0xd2f1334371c43c8dde09a42d54701089800781fe84388bdb1e263bf474d079d16b02a5450d07ac063c33ac7998f391e783d047a78e3a1c7e201408d011c0d1a19f00018f2e1e743cf47a1868709aa11ac3448382166e003834786fa1e963d347a50039⟩,
⟨57,0x1b220500244092041,35,0x2d6054a831e0ff2074441f81be022015842f98ceb1e6638fc79c8f4f1e78219842f803c00721a343478f2e1e743cf47a184d5095403f03448382001c0148001846b⟩,
⟨57,0xd910244092041,21,0x7ff100a3cf024a0f391e660c30132824a00721be87970f3a1e7a3d0c15e04d508d61a241c1000e⟩,
⟨60,0x1b2207e82440c0041,40,0x1a481f503e68bdd09a42d54701068d166e3bd44748ecd1d303c4874d8b58063c1b304a58df907043cb879d0f3d1e8613542358e9c11d43cf032986c00cf81a1c549065400721a24007068f⟩,
⟨271,0x1bd7d1f01f40e204101800a404e00c,11,0x11182758524040a19cc300868d095403f00018e49⟩,
⟨273,0x369daf4d646a6c46017008003c81c20d805d026412208804001c4082030,16,0xf1a1df833f054c0a9e20147a00f3c1d3e3bd4474867c152420fc5ac068f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨284,0x37afb2206b02440e2041,61,0x42a105016f46ef0ca1164e36846c98b371e243a6c33b01110d9e22640878049006e109871f80fc000620fc5ac04aa1e6e39ec3ce87ac1e660c781c10f2e19d61b304a58e9c11d419f05490df90ca815e434684d508d63ce879e86871e8621d043e8f3c0ca61b003478689007200f0402800e⟩,
⟨284,0x1bd7d9102440e2041,59,0x199433307c80cea366408e067602221b3c44c810f0092109801b8e7b1c7e12a807e00030af21a3443a087d1d2e3c4874d8f3719d61e743d60f33107e2d6018f06cc129637e41c10f2e1e743cf47a184d508d63a704750f3c0ca61b0033e06871524195001c86890d1e00f0402800e⟩,
⟨273,0xd9102440e2041,58,0x2758206088c01242920426006e392071d8e7a1cee044436786730c023d3c44c011c007820fc3ce8b580f580c786758f371e661b304a58e9c11d421d043e8df91e782a483298654100a15e4346867c1e5c3ce879e8f430d0e135425500fc08d6000c1c106c000721a3c344800e⟩,
⟨284,0xdd56c88122041,55,0x2db05970390190603cc4a30d0c1c5a38107220caf1b2c201c38c0917095a229055f8d561e4e3c4c4758e9b1d2e267854a899f04ca3ca84058ceb1e66194c3670f391e782f206ff886010c42198346867c00060af034384d508d62cdc36000390d1e1a240070111⟩,
⟨316,0x4fc22c10e867033410107f03f41ee0f406c03581aa0cc05d02e016c0a80500264122087,15,0x29645da0a4315b62d646db0cfd127e37506b08c8b1906323c7858af0⟩,
⟨431,0x369db2111808742fc10107e83dc1aa0d106482dc13209103f818409e041,12,0xb7c171456186061b6c20a859f0ca7194c1a3c4520885⟩,
⟨431,0x36441010700280122041,54,0x6738d610278323c0d788a11a18364c70207381aec12b46578abf15803c487928ea41d3e245c4cd8e9c1d363a5c474885810b823a86fc8f401e781b3079c880711481a3433e0f3d1e861a1c26a846b166e1b00347800e022239247420f4f0238195001c8689⟩,
⟨450,0x23008003e41920b8,3,0x32c06588f13⟩,
⟨460,0x1babd4e08c02000f005002641100700308120082029,36,0x88616f44150ca91bbc23987010426113221707a0049e0cdc3cf0403867219d62f6c36706cc038420fc5ac0efd0d1a19f026a84aa01f8000c59b86c00d1e38fc7248f4f⟩,
⟨465,0x23107803601500a004c8244110041,15,0x27f049a8bd91872284c58f0a951d743a3074b0e9c0d1a19f059b868f⟩,
⟨516,0xda76c874d81c60cf03a41c20d8064028013e099048821c052027,14,0x5c105090b7a298c2210443171020a869c893e1260261479b8451⟩,
⟨909,0x3645ac7d3608843f010007c83a41ca0e106c02a013a099,6,0x59d8b7217ba2d546978dda⟩,
⟨60,0x1b220800280122041,55,0x1f98563071602c220741c68b59040810982b08e981d3e3a9c2f9885c11d43d004748ceb1e66226479e0bdb0d9820fc01e06530ca807085ac01cc0d1a19f079e8f43095403f00018b37022238fc7a7811c1da23bf478981d10d8000e4347800e0d1213542358687⟩,
⟨60,0xd910280122041,17,0x6cc063c1fc840581af00781a343478f2e1e743cf47a184d508d60e080070039⟩,
⟨14,0x6c88122041,59,0x2d786968ce61e343bac6928f0f145e28b46640cc41364216054a8e9c1e80070879e0e0211421e743660f3907a619bc45207a91e661950129030c151e2a34132824a084a00f07248f4f023804443600039166e0e08007068909541354235868705781a34347867c1e5c3ce879e8f43⟩,
⟨57,0xd916b1c43a19806c03241700a104f826410e029,9,0xb0713da13406c98af014222e004c2891e⟩,
⟨60,0x1b22d6384001e00c90540184082029,41,0xad9190a2ed84bd8b6c16ca2bb853f80391e343c3c7870b461c040f4c24f84aa0d1a202c2080f2e1e743cf47a18e9c1d5823840e1091e0cf82a1059b8b3f0d1e37e44278858100a2020545000e⟩,
⟨60,0xd916b1c2000f006482a00c2041,52,0x114208d833783d300d60f202df87551a4a11805178a2d142225ec4d900930ab61e7413285f30f583ca823f803c1c9238c070e0cc81e9e2160427868d00062a282080f2e1e743cf47a188051d3823840e1091e0cf82a1059b8b3f101000383478df9⟩,
⟨273,0x3645ac70800324150094030813c082028,56,0x17782ed45b283d015b828c06ce83b401102d8c6c983aa14fe16fc4c38b0e190a1180508897b0d1a000c545880b08203cb87560df91e36333413288e11508156c2f98755145e26c83ce87ac08fe3ce879e8f431d38070848f067c19902cdc6a8803c167e2020007068f⟩,
⟨236,0x1b22d4d84001920a80308120082028,56,0xcdc22600760cf2120838c01c80b5f1b262d180498aee15e02bdc57d01110e701c586a087551a4a28bc51689b205501e7413287ac1e5411fc0018a8b101610407970f3a1e7a3d0c74e08e10384247833e0a841dd83c6c6668cc81aa200f079e0b37167e2020007068f⟩,
⟨273,0x1b22d6384001d00c904a8184082029,20,0x723c3849d8b4615dc2be8346880b1d3823840e1091e0cf82a1059b8b3f101000383478df9⟩,
⟨60,0xd916a6c2000c90540184090041,26,0x6e2868e1e1c2d185180d9d1b26261c4c60a11022203b06640d510078247833e0b3f1d38070859b8808001c1a3c6fc8f3c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨236,0x1b22d6384001d00c9054825c0c2041,27,0x1a384240b4617722f1c6c98a1f130e26284028b3f10fa2fbc4768df9123c2a1033e0eb51e743cf47a181c2166e2020007068f⟩,
⟨60,0x6c8b5361000648184090041,70,0x1e6843d110a176430a027d0b722c1c1308f2a17003c381c783901276364c5a30a8315dc2bc057d0bd408a2284450a80ec01e639247210e301e9e1c584278d2517de15fc5178a2d199023b44d509ac0d6c00f043e8df91e781a340018f2b101610407970f3a1e7a3d0c4028e9c1d6a3ae847081c2123c19f05420b37167e2020007068f⟩,
⟨236,0xd916b1f4d810006482540c2041,33,0x481022230006ac08621e9e38c004980031514202c2080f2e1e743cf47a188051d6a3ca813288e10384247833e0a84166e2cfc3478808001c1e743d60f33⟩,
⟨236,0x6c8b58fa6c08003240c2041,43,0x373c7a5868e14603d045a30cc81e9e02781438481137c1e346ce877e1b26261c4c3098a142203b04d900031514201474e0eb50f3a1eb014e026511c2070848f067c15082cdc59f868f101000382f98f33⟩,
⟨273,0x3643ac6d3604001b00c906302e016c0880380184082029010007c02c011,21,0xe3104da385839d01971a821d545178cc81aa221887a7828700961a3c001829c0be63ccc1da05bd⟩,
⟨273,0x1ac6d3604001920970480184082020,41,0x3cd09f6392427a0f4f176e213c50f8c0010a4120008885bf076816f41d509861318262858702fd0d1a2a2840588051d6a3cd079b829c04ca23840e1091e0cf82a1059b8b3f0d1e20202f98f33⟩,
⟨284,0x34d81a8070032417c0a9052026412007002080f0060020,17,0xe49079a3d3c2df884f08bc184c50f8c0010a413543468b37123c19f059f868f⟩,
⟨60,0x36441000648184090041,46,0x170e181c8a09d402584aa090204701cc8b7f07202d645770af414220444076029c1e5209942f98f2a1e663ce401e08e11d6a3a8474e01c2167e247833e00031508202c2080f2e1e743cf47a18805166e2020007068f⟩,
⟨236,0x69b0120041014808003c008,16,0x5c3860722827507140e98346800315080a701308f291e5417cc79984aa⟩,
⟨273,0x34d81400390104078029010007c022008,14,0xde818e0306017c1d8023b079a1a3414e05f31e6612a807e0003⟩,
⟨284,0x111080036015a0a104e82400c204101f00e0060020,15,0x2d9478d8c43199a21887010f4f07a038705458a8a100a2cdc404068f⟩,
⟨431,0xdeb04001f20d806682e015a0a104e82400f8070,10,0x78d8b65199a30fc701086211303d3c5458a8a⟩,
⟨460,0x6f5f4d810006c02641280880308104052011,16,0x1d382d60508883f130c02741438e3f0cf8000c4028b370d1e0a702f98f33⟩,
⟨460,0x6c882000a80440184090041,53,0xbc315b82d905b1838e1b8e1a387888f0f168c36746c98c85130e26185088e9c16b037a043106cf1e9e073033e0a8a1508201459b8df9169a3cf0367068f04c23ca45770390072203b002b0003090210407970f3a1e543ccc366003c1e7a3d0c404000e⟩,
⟨516,0x1a6c0a081c80e004802080dc052011,5,0xe3b052039147220f33⟩,
⟨566,0x37adba9d3607f02000f105081c80e0061024010406e029010007c022008,20,0x16ca310c70104f4113013ec1e7811104080ed03478f341e6e0a702f984aa07200e447950f33⟩,
⟨594,0x369c10007e83e41e20d806402dc1500a104e8264120089,19,0x31505198ca7184a3c446e78c43168c2dd45b28e0215082d905ac0de815143c6c6668b37⟩,
⟨566,0xdeb6c882000a80508184090041,62,0x6138c400b2235f87070738056a0ac43aa80890cdc226012905bd0b7c08d87600f1b1e2a3c1c5ac02a8199a37a043106cf1e9e1a3433e0a8b15142a104058805166e21f45a68f3c0d9c1a3c404029c04c23ca42f98390072203b002b0003090210407970f3a001c3ca879986cc00783cf47a181cc⟩,
⟨460,0x6f5f6441000540184090041,56,0xed81a3816a8dc51e1c1a6c413889305b8208835a083f0e8e1d28337066f022202602ea8191078a392471f8e1c0cf8201459b8df910fa2d3479e06ce0d1e20203ce87ac053809847948f2a0be63ccc25500ec00ac000c24086cc007810407970f3a1e7a3d0c00701cc⟩,
⟨460,0x36441000540184090041,32,0x16b037a058f08620d9e08d87a781cc07200e4407600560902000c54504101e5c3ce84028b371e543ccc3660f3d1e862d3479e06ce00781a3c404000e⟩,
⟨60,0x1b220800184090041,39,0x24c5088e30130e3d3c3bf084f0f1a3a70515068c16b0331842a891d039809843ce8f29169a1eb07950f3c1e661b38366003c166e201420808080d1e19f00018f2e1e743cf47a1800e⟩,
⟨460,0xd9169b02000e80548264090041,15,0x2cac32a08e11d4228a85ac0cc6150800383fc803c166e1a3c48e867c⟩,
⟨460,0xd9169b02000a904c81c0090041,10,0x43d885a0d6c30586090c1303981a3c545000e⟩,
⟨566,0xd9083a40e004802080c0052011,9,0x6d110c43d3c71f8096107e1a3c00184aa⟩,
⟨460,0x6c8b4d810004c81c0090041,47,0xa1000e05050eaa04445178204131816f46478a1112f624783670f3c0f801ff03ff8ad61d3833205ac023615dc0e401c880ec009603f024081cc05020a701308f290be63ca8799867c00062a28542000e0ff200f059b868f⟩,
⟨566,0x3645a6d0800264090041,18,0x5958ea111c21ffc0e1091e1e781b3079c867c1e7a3d0c542000e0ff200f059b868f⟩,
⟨594,0xd9169b04620d80640280132041,18,0x760056072211e4592838e00063cf47a18a84166e1a3c14082611e523ca80070f33⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨144,0x1b220800264090041,36,0x1ade0f5038b07ee012c12a8158075509020240607083f16b03be01290281165a098433506530ca83ca42bd886e1e54073079982360d1a1a3c0018f43151600383fc803c⟩,
⟨460,0x36442660e404601ee0e807082600c004802080e0052008,32,0x1c3001e403f873b00540984445031c0f561e9038b079d13e41de80c08d9309a6127c347867c000610547970f3a001c1b3079e8f431e783ce458b868d⟩,
⟨566,0x1b221180400090041,56,0x26391c70c8e121c5e38b8716039903f60e2802e80b40ef609841e0855b065a04fc79481370be63ca8230047f03980750647878903ec32485fc85da1b5a35580e10f131dae1a3c79584151e5c3ce8007014000061fe401e06cc1e7a3d0c6fc8f3c1e722c5c048068d⟩,
⟨909,0x33a011804801700820370180080032008,19,0x4c7238e191c2438bc7170e2c03f60e641c5005d00ee1a341308f291e5402d00018352⟩,
⟨934,0x364597608804001d00df06b82dc09004101b00c0032008,42,0x6280bcd0b66279c2c909200e2c28bc03c8032150810547970f3a1bf23cf07600ec5046c27b43660f3d04c200386640c920e7027980a000030cf83ce458b80900d1a3d0c7870dad193e1fe401e068f⟩,
⟨319,0x6c882000e80540120082028,70,0x67a0b76188619ec3be889808b014b830084fb0c08391c450019c1c3438701d303aa16b23c686d28b8d1e1e2c186d68a8b150805003fc803c1bf23a8411b0f291e6a3cc06cc89ed0d98069833e00b4193e11801c6877b027e000c3c4855b0be60cb479501d403ec3cac20a8f2e001c1a3c58a847f1e743cf47a18f3c1e722c5c048068d⟩,
⟨319,0x36441000540120082028,18,0x33b8858090a354409f847f0d1e3ce8545000e0d983cf47a18f3c1e722c5c048068d⟩,
⟨412,0x36459d008c03c0150098038813c082029,24,0x1c76386006e865d10e20ac833b8003151437e443e8f3c1e722c5c346849f1e743cf47a1832d04c23ca4795000e⟩,
⟨934,0x6eaf6459d008002a0090041,70,0x61f84f40b7433c038b005f074c2dd85b6007b001e38702928f4f1e600e346d28b06034c02d06cc89ed0cf805001c80f1a1e1e36b426a0b150ff200f019d832d15141b3024f8df90d1e0bc01c5001d0d2e1da03d602611e5203f03bd811b0f123cf079c8b170d1a02f079501d403ec3cac001841501203cb879d0f3d1e860038255013f⟩,
⟨412,0x3755b22ce804601e00a804c013c082029,3,0x213c0ce000e⟩,
⟨944,0x6b2353626611687e82200fe07883841a00ce04e80c00400190088038010005,11,0x35cc707071016de089438d0716030601e46bb0738⟩,
⟨29,0x36459d008002a0090041,87,0x1c406b98b761a5022600300225104e0b200058581037a386070b8e161c380ec00ce09eb011a0e9811b87381daa3b3478a0390071416f86d28d791e243c447878f0e003a0e345830dad0676069805a02610d2e1dec4f684d41b321da005e032d1e52046c58a85f30f583ca8347867c15162a2820a81400ff200f03660df910fa1e2479e0f39162e1a340ea01f601203cac79704aa01f8000c24f813f001c3ce879e8f43⟩,
⟨190,0xd91056028012808003a01ce0a80330120082019,44,0xb3c14706d380be0a08364c1e6877a03361ac40cc802a01681a3c33e01400ff200f03c48f3c1e722c5c34681d41e6400740db81f61e5603f000185e2079612a820a80901e5c127c09f8a84001c3ce879e8f43⟩,
⟨190,0xdd56c8822210007882a0090041,73,0xc5a088213cc38b04ea1e102f3802f806007823c44787000c05fe369c26c00b701040c643b4026106380cb019680be1e6a27b82f104510d3637381e581b7006e20804138e471cc838ec0de8e1a1c30385c33e0a84082a21f479e0f3903a807d87958f2e095403f024f813f001c3ce800e8d510d1e35080a000030ff200f03660b1701201a3479e8f43⟩,
⟨35,0x364411008003c419c0a80278120082018,47,0x1c405b78c3e1e240c002798dad00bc017c11287161e6a13600c480230bc40c64130830e06380cb054204151e783ce40ea01f61e563cb824f813f001c3ce800e8d510d1e35080a000030ff200f03660b1701201a3479e8f43⟩,
⟨412,0x3755b2208003d81e20ca06302a013a04f0240104032011,46,0x6708bcd1b9c1c3c5b789f3044a1c580c48079150810546fc8f3c1e7207d87958f2e093e04fc0070f3a017c3c3876d8f0f1e1024805178ed51e2236b46a1014000061fe401e0d510d982c5c048068d1e7a3d0c347867c⟩,
⟨412,0x3755b2208003c41ae0ce054013c090041,61,0xc7318a031302d985920b720be4130819c124028bc6ae8b591e103b5476c0b8d1e223c385830dad09b027b46cc867c150837e479e0f391d803a847628236003a35443478d4202801fe401e06cc162e1a3417e8199095404fc20a81d403ec02400070f2b1e5c3ce879e8f430168008c05f0003⟩,
⟨35,0x1baad9104001e20ce054013c090041,42,0x17b8708036e01e471e02611cca1eac3d206b10f3a1de80c08d930338066401500b4004635d801e04150f123cf079c8b170d1a07500fb00901e563cb825500fc0006127c09f800e1e743cf47a180be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨412,0x6c8b58f9d108c04401ac09804801800b20560278120060029010005c010005,23,0x139c142005f017e06247108e3c04c2399c73287ab077c17a4358879d0ef406046c98f2e1e743cf47a180fc⟩,
⟨422,0x364411008003a019e0a80278120082019,37,0xb061af213606cc819c05fa066401500b40d1e10540a000030ff200f06fc87891e783ce40ea01f61e563cb8255049f027e003879d001d13d819f03660b1701201a3479e8f43⟩,
⟨35,0xdd56c882000f1054013c090041,39,0x1f8018009f400bc35e426c01890632098418e032c034c008c33e04151e783ce40ea01f61e563cb824f813f001c3ce86a8868f1a84050000187f900781b3058b80900d1a3cf47a180be⟩,
⟨422,0x13f04001f20f207403841b00d7068033c18c029,2,0x69904d8⟩,
⟨18,0x6eab64410007882a0090041,63,0x180009081a0d5a00dc04c008c1c7839887338e651cbe1ac403f802a0168098418e07ab0bd21e743bd01811b2606984f607380e76008c05f0f4b10e219f054504151bf221f43c48f3c1e7207500fb0f2b1e5c12a824f813f001c3ce84370d510d1e35080a000030ff200f03660b1701201a3479e8f43⟩,
⟨35,0x6c882000f10540120082019,66,0x6e284411e1c31c86d68c4318803c1c0e6089909e6333466405040c0213ec64903cd0b7203200578029016837e40ea001d1aa21a3c6a101400ff200f036601b7104e1ad00df00fc006e38fc00181f61e5621f479e0f39162e1a344370f350bc40f2c7248f4f002412a820a80901e5c127c09f8a84001c3ce879e8f43⟩,
⟨18,0x364410007882a0090041,60,0xb6630c43f004f30b721d481800094051e065818c802e04c20c7019600231e6a178822886b4079606dc01b81be1c9238fc70e0f4f002435084370a84082a05003fc803c0d9821f479e0f39162e1a347600ec5046c07500fb00901e563cb825500fc0006127c09f800e1e743cf47a1801d⟩,
⟨35,0x6eaf591a9bcff67443980fe07083401940550220104070030012007c022008,15,0x30fc279870f1ade149402f82250e2c0ee0007802411423d3c05b8003⟩,
⟨35,0x6c882000d00540120082018,70,0x70d0e3d00d600dc15904ca109e008c11a0d5d0e700ea46d28d79171a2c1848e069e145e27ac20a8df9095403f024f801d00240cb43bd076813da19f079a85e2061c2a1076c0f0e1db63c3c76a8f111b5a136018c831c03a807d80a007f900780278130832c1e563cb879d0a8a001c1b3079e8f431e783ce458b80900d1a000c09f868f⟩,
⟨35,0x36441000540120082018,27,0x3d3c0cb008d0eaa008c130832c082a050000187f900783ce43660b170d1a07d80480f2b1e5c127c09f800e1e743cf47a1801d⟩,
⟨127,0x6f5f644100054013c090041,56,0xb661470583050408a213604f68d99079a16e40db819c015e00a47248e3f1c3819f054201400ff200f07600ec5046c1e2407e001d00540cec54506cc093e1a3c6fc8f3c1e722c5c34682fd033212a809f841503a807d8048000e1e563cb879d0f3d1e8602d00118003⟩,
⟨140,0x364410006882a0090041,55,0x3694583067b09b027b46cc833e033800c87228e1a1c7638f406e88711e9e01fc39c0d400cf805003fc803c10fa1e2400e801200540cec54506cc093e1a3c6fc8f3c1e722c5c34682fd033212a809f841503a807d8048000e1e563cb879d0f3d1e8602d00118003⟩,
⟨18,0x3755b2208002a0090041,55,0x1014450067b1b4a2c1826c09ed1b261de83588e451ccc38ec71e833a01ba1328438867c151605003fc803c10fa1e2400e801200540cec54506cc093e1a3c6fc8f3c1e722c5c34682fd033212a809f841503a807d8048000e1e563cb879d0f3d1e8602d00118003⟩,
⟨18,0x1b2208002a0090041,46,0x12b807c0f3a1f3c4f581811b2633204f30c920e7016e403f80291e9e0048046033b0046007424f80fc027e07500fb068f0cf83cac54504151e5c3ce8007014000061fe401e06cc1e7a3d0c6fc8f3c1e722c5c048068d⟩,
⟨29,0x1a808003c81d00d806a8324152041,14,0x4e38a1f14602ee46e2868e1e1c330c6ce89210cf833205fc868f⟩,
⟨35,0x1bd7da76c8b3a3977054829c09e04101c00dc060020,24,0x71208e81cc822d079a145c288882a08b4270c228868d0cf83cb854504d50bc40f2c7248a84001c3ce879e8f43⟩,
⟨124,0x8003a01b00d706482a414a041,9,0x90419862ee45e38bf90d1e24844f6867c⟩,
⟨35,0x6eaf645ac7ce883ec1e00b6054829c0f60500278104060020,23,0x8c42e026107a2023c288845a0bb216e4346867c000637e426a85e20bda2a100070f3a1e7a3d0c70e0f4f⟩,
⟨35,0x3757b2211883ec16c0b1054829c13007b028013c09a041,20,0xf20cb41350f2a004638707a78003082a3cb80070f3c1e722c5c346857f17de3ce879e8f43⟩,
⟨18,0xd910400090041,67,0x369467187f019e83c505788af315d83c3856f8dda195837380118c351870302454189c317a8287c03e088a1a56321464787381aec1c580bf8d400eaa34945178a2d13da364c00e8bef0d08332066489210d902fe40090eba1d6a08d86fc8f3c0d983ce40a00b1701201fe401e068d0d1e19f00018f3a1e7a3d0c542000e⟩,
⟨35,0xd916b1c4cc2310fe07e83c0100072835c19a0c505e026012a090,14,0x6958e0e1b0836943f707e919da2bc457987ff0ff22bb04040d99⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨60,0x1baad916b1c2000f907403981ae0c805b02c415c0a90520258120088,34,0x5958b5414262d340118d2215b22eac61a8c381dee3c687668f1417de30946428ea11d383c487878f0e1e2632dc6ed0dce1e743cf47a18a8a15082fe46478d99⟩,
⟨127,0x1b22d63850026c11008003a01a80a90538264082030,41,0x43d110a0f341e50b060c2817642dc8b801e542d640980aee0ffe28445958425184a3a8474e0b2516b02d3434680031e743cf47a18a84001c00485fc868f1bf211444c50920138e27084e0867c⟩,
⟨60,0x1b22d6384001d00d705882a414e041,49,0xd6f186e226430083cd0e2c18501ef0c09184c17640f107ff0ff23ce40a101f4082a202058b807f1c9239087140e1c1e9e00f05d9057f0d1a1a3c0018f2b1e5c3ce879e8f431508003837d0012131424804e109c3138219f06cc878e⟩,
⟨60,0xd916b1c2000e806b82a414e041,14,0x4040b580ffe3ad434208ed00782a100070bf90d1e37e4490067c⟩,
⟨127,0xd916b1c28011806b83201600a905382600e2041,22,0x3398678079416e43ff87f902841054404068d00063cb85420df91240270833e0567001c3ce879e8f43⟩,
⟨60,0x6c8b58e10006b82a414e041,26,0x3ff8b2b100a26405a6807f1c9238a07a78ea11d603a5c5e98c1c1834306442a803c0d1e19f05450a84001c1be80090df9⟩,
⟨127,0x1b22d6386601f20d505c026412c088,3,0x2bc05088b4d⟩,
⟨140,0x6c8b58e10007482a414e041,47,0x10f444283cd079432d030a05d90b721fe40a10415101001fc7248e421c503d3c6128f0e1d2e159c60e0c1a1832215434680031e5c3ce879e8f4315142a1000706fa00242fe43478df908a2262849009c2138219f06c9803c⟩,
⟨141,0x6c8b58e100054829c130041,44,0x175634a86e28c3801f03c3c7870bb20afe30943d586fe0f3e330c47d0cc10ec01fe479c816a082a202058b868d00063cb879d0f3d1e862a10007001217f237e449009c3138219f03bd0d9d1b2600f0347808c⟩,
⟨60,0x3645ac708002a414e041,12,0x1d3801fc5ac008d0118364c01e0920131419f05fc868f⟩,
⟨140,0x10007903a01b00d50548298132041,12,0x1772371450f868e1e1c33185a30bf9123a19f06ce868f⟩,
⟨140,0x6c8b58e10006a82a4132041,14,0x3ff8ad6100a306842a808c15e02a100070bf91bf200f05a6868f⟩,
⟨141,0x3645ac707482a4132041,15,0x2cac3ff88e11d42201460d0855150800385fc8df9123a19f05a6868f⟩,
⟨140,0x3645ac708002a4132041,11,0x28545ac008d130e364c0460b4d123a1a3c33e003c⟩,
⟨144,0x6c8b58e10007402a4110041,28,0x179a27c46d40d930d1c37146268f0e184a330c5db8bb9178e287c342067c150800f03ff8cc6198237e45fc868f0ff22020046000e⟩,
⟨158,0x6c8b58e0fe078033816c0a904c01c4092041,22,0x13e8e470cf609847950e1a1c380cb019680c206c8159c34680031e56202020a8f2e1e743cf47a1800e⟩,
⟨190,0x3645ac711488742000e806a02a414a041,67,0x17b438404e700e6017c13081e20284003c71401461e9e2034430009e191e26086280c541aec2f346bc86880a3836a03450831184a276816f8bb7177228ec21c8bc7177c1a340018a8a15081be8439087d007807d00090f2b1e5c3ce879e8f430ffe33186608df917f21a3c3fc88080118003848e0922012019f03c70d93⟩,
⟨319,0x43a0f207803a01ce0e106c035c1a80c6058829812c041,9,0xc7e179a36946bc8da80d1437503478f02⟩,
⟨412,0x21d07803bc1cc0d806b82c412c041,8,0x1b5426106258c48189a1a3c33e0f02⟩,
⟨460,0x4001fe0f907903a01c20d806b835018c096,3,0x2c186d28daa⟩,
⟨302,0x3757b2211883f81f80e106f835c15c0a604c0124082030,21,0x555025c16cc70e03c91e9e000c54204151e5c3ce879e800e1d803b1439c0d791e722c5c3468f43⟩,
⟨302,0x6c8b58e21d0fc84001ec0e806a02b8152041,60,0x1c3814742d480c20cec02781b2084f025c38386768d22175630d461c0b79184a000c5458a840df4004858b868d1d803b140e60f141d9a3c68787857f1bb4371409f8bef1e743cf47a18ba7017c3c446608bf900782e346bc8b060ff224703478df91244024033e0d930ffe2020046000e⟩,
⟨158,0xd916b1c36c0fe07b03c019c0be05482981300960388124082030,20,0x602391c33d85bf1e54386870e05a9065a030804f03640006202020a8f2e1e743cf47a1800e⟩,
⟨158,0x3645ac710e87e42000f60740350152041,70,0x6a06fe07520bfc34f8087055209840f107411cbc38a070e06a2105422847a7885c10c00278626012e07481ce05ac8d79171a1eec583000315142a1037d041503e800487958f2e1e722c5c3468ec01d421e380e6057f033804fc49107ff00782fbc79d0f3d1e862e9c05f0f11198237e45fc868f1b262470048067c0ff22020046000e⟩,
⟨212,0x1babd9103f81900b604c010406002e,18,0x1e685c50bb216e428201421c9238a04508f4f0d1a000c20a8f2e1e743cf47a1800e⟩,
⟨302,0x1bd7d9102600e2056024810406002e,23,0x17c273818b079609841a901e2028403087248e281c381a3400186fa082a07d00070f2b1e5c3ce879e8f43⟩,
⟨566,0xd91046016c09804001c40dc06802b0124082030,20,0x1cf0151872302ab079409842dc81e202841a3400186fa082a07d00070f2b1e5c3ce879e8f43⟩,
⟨212,0xd916b1c39c0fe07803b81cc0de05b0260112056024810406002e,25,0x7360eaa14c82a30e781c4a08d841708a00cf604b8427883e105003507a18a8b001c1be879c8b170d1a248848c067c⟩,
⟨35,0x1b22d6388743f21000740350152041,52,0x46348856e0bab186a30e0612851c01a832146478da6193e02780ce0dda1b8a04fc5f7857f174e02f878d0ecd1e223c3c79d0f3d1e862a1037d0012007833046648bf90f1c07306c989221238024033e07ff0ff22020046000e1bf21a3c76f8f14⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨35,0xd916b1c43a1000740350152041,13,0xdc51b4e32f40118bf90d1e37e43fc87ff101002300070d93⟩,
⟨35,0x6c8b58e1000740350152041,43,0x155407c857f1c3838385d38f161e9e323c7010bc71b8e373864f8cb71b4e32f46d68f0e004607306c9868d0006004820a8f2e1e743cf47a187ff198237e45fc868f0ff22020046000e12382488048067c⟩,
⟨35,0x3645ac708003a0152041,55,0x21807a782ab014201e02798c3810862eb469500f814760a6c5f80f351b8a276813085e20d1c3c44787031c0f561eb037f079f0bd2330c3b0016a1b3a1de80118090198c19f00018a8400242fe43478df9082a3cb879d0f3d1e863ce458b868d0ff22020046000e⟩,
⟨35,0x1b22d638400152041,43,0x33d061e0c3f1ade309438b0e020a380f781ea812e06bc0d480b680c21c5038707a78f190ace307060d0c1910aa008c3ff8f39082a202058b808c1bf21a3434780031e5c3ce879e8f4315142a100070012⟩,
⟨60,0x34d80f207803a41cc0e406002a4120049,6,0x70e06f91e9e216860e0a8a⟩,
⟨120,0x364410007482a40c0041,24,0x165a2384607079b0ff22a105fc87ac1e66247458b867c1bf800f06090c13182c1a3c79c8f3c00460048007068d⟩,
⟨60,0x1b2208003a4152041,27,0x3d3c70e084b07be201403c087b007830486098c160d1e2a280090b170d1a0a702f9828104c23ca4795000e1e663ce479e0023⟩,
⟨120,0x1b220888400152041,57,0xb59171c2bb85830a111b54261c3bd08a00efe1d6433a079b0f800f205d28b2b0b7a26b047089aa0ff220144278e471e9e386870b0e1c15162fe43d6029c0be60a041308f291e543ccc74e0ea114541e345128eb516b01a3c542000e0078247458b8f391e78008c346867c⟩,
⟨35,0xd910400152041,52,0x142202284c3839007141dfc017079b0b7e2cac2de8e491c5023844d50f4f0ff2218832b86f900f01e345150a251d6a3a8474e0b58007807ac140829c04c23ca448e85f30f583ca858b8f331e723cf00118bf90d1a1a3c33e000315142a100070012⟩,
⟨60,0x3645a6c08804001d0041,60,0x19e83c6c7010d73199a226443287f1027638fc0d784f40c0213ec0888b6316c839141c804ab10e40e4438c07c00ff81ffc07600221656109413082521d423ca43fc8b58166e3cd02f98f2a0cae1be42bf0481162e3cdc799868d0d1e2a2854206fa00aa008c79d0f3d1e8600480070003⟩,
⟨120,0x6c8822010007402640c0041,59,0x3e42ad84161b6a17cc7950bad08fe2d8069104d81a141fc03f48b0612fa3b346e28b00171a248848e0eec1e223c3c7870b591b2623844ce09a315dc2bc057a0afa16562b583ff867c00063ce879e8f431508003837d0012004637e474e0ea116b033245a68f3c1e7200f059b868f⟩,
⟨140,0xd916b1f3a01100800184082030,33,0x4b01020114c0ed023300d4017c034818f03140e2815503a404c2393c37501301e5204e42f987ac1e5401540118012000621f42080f2e1e743cf47a1800e⟩,
⟨144,0x8003f41e40f107403801b00c805d0274132041,28,0x15fe261c4f88da8138a36405b68dc5184a3c487878f0e1886330c6790d7316ca380833e0f1b199a2d885b20b63163c2cdc5ac068f⟩,
⟨158,0xd916b1f3a210007e0184082030,23,0xfa4300866e1c8a226071d8e3f022012e41e9868d00062a2c00904101e5c0038255047f00463ce879e8f43⟩,
⟨190,0x1bd6d9167442000fd0400184082030,30,0xe02b604c216f8450050407320f6c1e5040507d2391471d81be03a41a34545805500241040797000e095403f023f80231e743cf47a18003⟩,
⟨190,0xd9167442000fd0400184082030,22,0x223050407ba0fa40db8e491c7e02f8346805500241040797000e095403f023f80231e743cf47a18003⟩,
⟨212,0x1bd7dd5ec8b3a211008002700fc07c030810407a030,28,0x31e098436e023d071e0b0c28203990c040b7079581b71c7e015400900fc00060f2c72484aa08fe008c2080f2e1e743cf47a1800e⟩,
⟨212,0x6f5f645ac711884402000f104e0184082030,57,0x6500280e2412b0261032c1b706478a690892315849b01070a0c139c2230616079a03504508e370bc4114425c84b4079606dc0df01101c9238fc346867c00aa004843e84101e5c3cc825500fc08fe008c79d0f3d1e86000c44f03c116b22a100070ea10cde02f804f008c⟩,
⟨19,0x1b2208804001d009902080f006002e,71,0x17c00982580f5601103aa8d8018f0315828304e70d1a3cc87838ccd166e0f045ac8ea1114019bc05f0a8b0972376040e882015143d2c7a08f4f1c2438e47288e3d0bc40f2c7228e3b037c074806a0090013c202c5a68df90928201437d0b580d1e03f002a8012000612a823f808c1e783ce401e0023082001e07970a84001c3ce879e8f43⟩,
⟨19,0xd9104402000e804c8104078030,56,0x14222bd42c9059f195216e428880130c2c0f343468b371d383b002080f2e130a2d64750867c114019bc05f0a8b1c8a38ec0df01d201a8024004f080b169a37e45420494100a1be85ac068f01f812a802a8012001c000c23f808c00f03cf079c803c00463ce879e8f43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨19,0x6c882201000740264082030,79,0x260c6478d930e700070696819405542eb41308bbb071e13cc6790504073213ec30200131e6a17881e58e451bb038ec40e8f4b037c20807a088a003a43d3c06a066f017c26147888f0e16b2330c0480e02013c3c6c666849401f812a823f808c0cf83cac5458a8a15081be802a80230024000c6fc8b37169a3cf079c803c1d422d60347880b08203cb879d0f3d1e8600384028078⟩,
⟨60,0xd9102a0082031,8,0xbe611fc2ad849f1e743cf47a1800e⟩,
⟨120,0x6c8b58f9d0118885041a20908003fc16e0af04c82040da04101e00e004800c,38,0xa2865e10481ffc00602c615ac02d82c38af50b52269065489c4130c19f054200551e743cf47a1801200062cdc7600b4d0d1e18581e68e470d1a0a041308f291e54003801e0023⟩,
⟨120,0x6c8b3a0231110885041a20908003fc13204101e00e005c028,45,0x7b70e2207ec5b1069e0e2c0e281d5000c00e40ed005b05ba00f0210c100005f01fa1404283045300aa00480018e2d0be63cc02400f3c1e7212041e18f3a1e7a3d0c1e68e470d1a0a041308f291e54003801e0023⟩,
⟨120,0x1b22ce804001d009902080f0070028,46,0x5088af50b2416b4654898508c00ea828883b200f03c3c66208a00c2418581e6868d0cf82a2c59b8e9c1d802d6070e0e171c302d3479e0f3909021a3c1e1828104c23ca4795000e1c8e3868009803c00463ce879e8f43⟩,
⟨120,0xd9167402000e804c8104070028,35,0x1ffc595811c07200e3822c0600073213ec03c03c315082cdc7508b581c8e3868009803c1e6a3cc079d0f3d1e860a041308f291e5400385a68f3c1e721204011868f⟩,
⟨158,0xdeb6c8b58f9a2118840019a0ad04c820408201c,13,0x1af0cdc20143ff8b2b07200e38542000e166e3a845a6868f⟩,
⟨182,0x1b4ed90ebd358e20908003a01b009902481040780240100074022008,17,0xf1215c632f45780d9d103a1db00a301450d3c1edc00f008000062cdc3478e2d⟩,
⟨158,0x37adb22ce808c441210004c820409804101e00a004801c,36,0xe0a0800337005f08b0027801e0e741e6a3cc01308f290e2c20143ff882003a62cac1c70b371e542d343478a841d423cf079c848100aa008c79d0f3d1e8600480070003⟩,
⟨120,0x6c8b3a01000740264082028,47,0x22404f02aa0dd41ffc595838a071c02d803904360bac0b6c03c0f4b1e822d3479e0f3909021a345450a8400aa3ce879e8f430024000c59b8ea116b01a3c70b8e181e9e3870009803c00461e743d6028104c23ca4795000e⟩,
⟨158,0x1bd6d9108c440a1280800264082029,28,0x4a43ce459587f91e781f040e904b9096606f808800fc09542a1037d00551e743cf47a18012001c000c01e00231d423d307a70f4f⟩,
⟨19,0x1b2208003a0132041,15,0x1e023f809e1c76386070b0e1c00262d603478f3a1e7a3d0c01e0023⟩,
⟨120,0xa304400d006602b014009204401c00c005e0290100044010005,4,0x29c06ec04780fc⟩,
⟨158,0xd646a6c33410007083341400900300144092011,6,0x3f287380ea60aa454207f9⟩,
⟨28,0x6c8833412908003a0140041,51,0x32486648c8f0fca007039c006e04700bfc0c78020013c1a3c54201420df405003fc880804c2384871c802e0796391471d84aa08d41c581ef0e1a1c7a07880b68f3c03a80154001803c0046004820a8f2e1e743cf40070f431e722c5c009868d⟩,
⟨32,0x3755b2208003a00a0041,81,0xbad1e2234a85dd8c3d197a37686c98c92103a069864788200d581c202798078037601b838187380e761e9002f806904700e1417f81ff031e00803478a8a02841be807e01400ff220206fc82611e963d047090e291c9438e4017071607bc386871e81e202da075002a8f350bc40f2c7228e3b022012e479e0f39162e1a3400184aa08d4004820a80131e5c00f00118a84001c3ce879e8f43⟩,
⟨182,0x9f82000f207403841b00d7068033c082029,4,0x34c27bc347867c⟩,
⟨28,0x37adb220cd04001d0041,68,0x35e13cc30084fb16b20f346490b8a018e323c18e07f805721e746b6077e1b2602d839c073b0ea60aa415587550040007079a85e20e2c0f2c1ef0e451c3438ec71e811009723d3c3478a840078105479701420df412a823501400ff220206fc826103c405b479e0f39162e1a340ea005500463ce879e8f430024000c009800e⟩,
⟨182,0x1bd7d9104001d0041,40,0x6320c7005b007d0e701cec36c82a90eaa04400cb0e3f0078105479701420df412a823501400ff220206fc826103c405b479e0f39162e1a340ea005500463ce879e8f430024000c009800e⟩,
⟨19,0xd9104001d0041,37,0x77e0572135c647849419483c401558ea11d3e008000e0f4f016c09840f1016d1e781fe479c880808d42c5c009868d0d1e1be80ea00551e743cf47a18012001c000c01e0023⟩,
⟨28,0xd910400130041,60,0x9de20802a20078048001b811c005f00d208980c582ab01ea066405a02611e500f2c06103de113c078873b8e451c3439d07250e1207a805b471d8e3d1c7438e424a0f3c022012582550f39028410542350b170d1a3cb854586fa03a8015479d0f3d1e86004800700030078008c41f8013⟩,
⟨32,0x32ec09003401800ac05002481040600290100060022008,22,0x1c2877204660c60270806a00be00b80c5018f079612a87148e391ca238687330e3d1c8a38ec0880003⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨120,0x7203881a00b005002701240820300148078022008,23,0x13d4277806e0ce606142a20546028c02a80350113014a384871c8e741c74394470d0e3d1cee38ec0880003⟩,
⟨182,0x104856023406002c815807002400f0070030005,8,0x588160c2f28385016e1dc83b88318⟩,
⟨32,0xda765d812007203881a00c005602801240820300148060022008,21,0x81a0d42051803c014b014a02d813a027600402a2825500fc1c7438a471c8e511ccc38f40880003⟩,
⟨63,0x6c8b58e10002b8140082029,49,0xae40d3c2b580dd8d6c15e0367435307160ed81e7401f803b0ede1e0c54200551e743cf47a18b37095403f07288b4d0a4c21f46fc8b5400382a2879c86f910c0379c3478f4f1c7e386871e81100024000c41f80130078008c346800e⟩,
⟨32,0x6c8b58e1000280104052011,34,0xca8f2a050017c879480201e5c015479d0f3d1e8600381c10e1a1c7a149843e8df909263d3800e08601bce1a3c7a78e3f02200048001883f002600f0011803f⟩,
⟨120,0x6c8b2ee10007083601ae0c60388104052020,30,0x5838f0e1b4a334408c8e0207b60f503468f3a1e7a3d0c545800e166e12a87228e3b02200048001883f002600f00118987003819f026c068f⟩,
⟨32,0x3645ac70800140082029,57,0xda50a942c2c5200ad3163c2bb81c7821900f01ab011281bb001613604c38145016e1df83b0079d0f5609901308020007e2d5043005261bce2d3443e8df90cf83cac7970a8a00aa3ce879e8f43001c2cdc00e068f095403f071d0f4f1c7e04400090003107e004c01e0023⟩,
⟨32,0x1b220800140082029,19,0x3ca479502611e660a9879c8f3c0040003837d0e1a1c7a04400090003107e004c01e0023⟩,
⟨63,0x1b22d360400082029,28,0x150037281290ddd1bac13583fc884f0cae1be43468a8a001c1be859b801c0d1e3d3c71f8e1a1c7a04400090003107e004c01e0023⟩,
⟨32,0xd910400082029,41,0x25916de2e283f707e90e2c1ce03a982640da81b581558b5409262d2879e0494092c3ce401f875500403d387a78e3f02201a3c0018f2e1e743cf47a18a8a001c1be8009003c004620fc009801c⟩,
⟨63,0x25207102d012408203a0180080022008,13,0x233070a138402f005f0316063c70d0e291c7a38e400182ab⟩,
⟨120,0x34dc11005401c409204101800a0022008,12,0x4660e28229805e00be062c0c780030be60a0423f82ab⟩,
⟨182,0x6b203380e1054028013a094014004401a005,12,0x15b01c5822c006000be3ce42408f351e6011fc79d0f3d⟩,
⟨190,0x1bd6d7a6b1c3f014008f04001b00b80388164082030017808003e011,13,0xcd11b541df433d86730efc0f7011483b204661a34347886e⟩,
⟨182,0x6f5b69db2208001c408201c,69,0x71216ec1c5844c081d09fa140027f0843040013ec07e8453017c02d87450e9815a63c787898ede1db40c88577038e07200e2833e0a8b1514004c1c10b370be61e746fc8b4d0d1e0a0459687ff100a007070b81e01e783ce424082ab0f5838c470b0e471c3401e01308f291e5411fc010003c00aa0038001802300243ce879e8f43⟩,
⟨190,0x1b2208001c408201d,54,0x572069e1d382bc06ce81d615f81db035309850ee01dec3db83aa01000e641c8867c107e004c59b879d169a1a3c1408b2d0ffe201400e01e01e783ce424082ab0f5838b470b8e4f1c3001e01308f291e5411fc010003c00aa0038001802300243ce879e8f43⟩,
⟨85,0xd9104000e2041,24,0x1e823d2c7a780b61c3802f803c00550024000c01e0f3c1e7212041308f291e5411fc01000231e743cf47a1800e⟩,
⟨182,0x3755ac707c83a4120070,2,0x4278de7⟩,
⟨18,0x6c88200041,41,0x5e03fe0e383a98ef80fdc029059687030e2c1ffc04903de011838c070e0f4f016c01541408b4d04c23cf07948f391e54120423f8020166e0070009803c0046004834780031e743cf47a1800e⟩,
⟨19,0x6f5f757b22d6383a40e0041,36,0xffe223815502ac01f200842df03dc07900a041308f290d983ca8240847f006e00f002b085510b0379841f868d0d1e000c79d0f3d1e862a2800708a40024387071f8e49⟩,
⟨28,0x1bd7dd5ec8b58f9d00248104060011,19,0x1ffc44702aa055803e401085be07b80f20140868d0d1e000c00708a40024387072481eb⟩,
⟨32,0x1bd7dd5ec8b58e0a80380124082011,28,0x20e142871b85221be237c825a01b7037c125008800fc095411fc799801c00781a3434780031e743cf47a1801210fa38fc37d01eb⟩,
⟨35,0x3645ac7ce885001d00a9030810406c030,16,0xc2c0f702cd8b4d08202020346868f0cf83cb879d0f3d1e8600384520012⟩,
⟨85,0xdebeeaf645ac707402a409204101b00c0040011,35,0x503b4805f0bec139c2cd05d8086c145430b05e707b00f70346867c0006229074001eb0b723ce879e8f430ff222846e206011132370c3ff8023003839243478012⟩,
⟨85,0x6f5f757b22d6383a015204902080d8060011,24,0xb1e3a5c591091d132a266020b8415084a01543fc80230b721a3c33e0f2e1e743cf47a18a84001c37e4724801c⟩,
⟨28,0x37afbabd916b1c1d00a90248104060011,14,0x13f87ff0794148002a801c0d1a1a3c79d0f3d1e8622900090e49⟩,
⟨85,0x1b22d63e7442800e80548104062011,26,0x6c9807f0b481a144c30b4d123a16fc4e103e807c809f414d868d0cf83cb879d0f3d1e8622900090df917f21a3c2bf827e⟩,
⟨28,0xdebeeaf645ac70380124082011,48,0x75426141df88a114220fe470200930dd40aa860587ff1e222cb43418eb51d662c8834288ed1e502d3448e879d1e5205083d60f2a00aa09f82bf801c17f2008037d068f0cf8000c542000e114800486fc8e281c6039247380013⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨32,0x37afbabd916b1f5379d007403241600a904c8104040011,55,0x2118306873304da0efc1dc0987126a261417e838a1408284445080f30576024c70208851ab81c583ff8caf12042cb434189b2131c000c7a188a4002438c07190e841e541e743d60d4b0d0a3ac875a8ed81d603b587720eb411da24845fc868f1bf22a10007067c⟩,
⟨140,0x6f5f757b22d63ea6c1d00a90240104062011,29,0x8f90ffe0604404002011da24846a586cc0f3a3cdc3d604eb00aa0a5014a827e0afe19f00018f3d1e862a100070df91c5039245fc868f⟩,
⟨190,0xdd5ec8b58f9a204c0104060020,7,0xcfc3ff832d10101a3c0070012⟩,
⟨212,0x3645a6dce803841b00d70548264090041,8,0x164a1adc596868f1508003848e867c⟩,
⟨32,0x6f5f757b22d63ea6f3a00e80548120082011,51,0x2f4861a8a1f15b62ee47598c8312243a6c74d0e971422024c3ff80d41372261c3bd077e0ec01e3401006cc08bc16685a6891d017c18581ee079d07900a043d60f2a0d1a19f00018f3d1e862a1000708a4002437e47180e4909aa2fe4347808c⟩,
⟨212,0xdebeeaf645ac7ce883a015204802080c0040011,33,0xec00b521adc4c58c9f06320c7019f87ff1384166c011861604fa0f281ee068d1e5c3ce8542000e114800487140e491a961a3c49086cc1e663cf47a1867c⟩,
⟨32,0x37afbabd916b1f5360e80548120082011,28,0xb1e15502900e970ffe23a84cc098e04fe105421280d412421b30799802001182fe4346868f0cf83cb879d0f3d1e8600380090df9⟩,
⟨140,0x1bd7d9167441500720380120082011,31,0x111808283dc01280a3c20806b40a461fc80db81be006e012c07e04aa0d9811fc799868d0d1e000c7970f3a1e7a3d0c00708a4002438fc724803c⟩,
⟨212,0x1bd7040010407403601800a4040011,13,0x446020a0f100db81be009603f025500031c7e0f70724868d⟩,
⟨236,0x37afb22d7a6b1f3440e805b82a01320610240104040011,36,0xf6e0fd459f077e1b2632983aa8c9c1984244078909171d383a6c74b8a11123c1b30049880710161a340018f3d1e8622900090df91c6039247380b37169a1a3c4c3067c⟩,
⟨32,0xdebeeaf645ac7d4d81c0082011,27,0x1b303f9048101d8118006a079d017c0f2014085f30f583ca8046003c00400070346868f1e743cf47a188a4002421f47248013⟩,
⟨190,0x1b22cbb8500150041,18,0x3ed8412082a0f6c255047f00781a343478f2e1e743cf47a1800e114800487950f29⟩,
⟨245,0x1babd916b1f2ee0e80548104060021,27,0x163c74b85540a40265847687ff169a24744cc0412082a1094346867c1e5c3ce879e8f43150800380090df91e543ca45fc868f⟩,
⟨245,0xdd5ec8b58f9770a003a0082030,21,0x7f90b360cb00118616067c0f281ee00f50d1a19f07958f2e1e743cf47a188a400243ca879480be⟩,
⟨248,0x66eb2900f207403841b00ba05802a4132010,2,0x1320b22⟩,
⟨248,0x1bd7dd5ec8b58e0e80300104040010,37,0x5a41316060407c09c20b720f8445088991b88370c3ff87f90d1a1a3c33e0003150800486fc8e2804c03cac7950f290f3a1eac7970f3a1e7a3d0c05f057f01ea09840070e49⟩,
⟨273,0x6c8b58e1f80cc03d01d00b805b8264110041,7,0x364c03f8c9c130c19f05a6868f⟩,
⟨248,0xdebeeaf645ac70740104040010,41,0x4440a080f081f005d90b7204444508e04110a330878886831d6a3acc34288ed169a247440400f80d1a19f079d0f3d1e862a1045200121bf239087950f2917f202f8347857f01ea09840070e49⟩,
⟨248,0x6f5f757b22d6383a0082010,20,0x16442d3420a842501f015fc07a80be04c009843478f2b1e5c3ce879e8f43150800386fc8e49⟩,
⟨19,0x37afbabd916b1c0e0041,23,0x117830b05bf078a0f7014e027a050217cc6a58b171e661b3879c8020003803e0009868d0d1e22900090e49⟩,
⟨28,0x35e9ac7d3605002380f207883601320800308104040011,19,0x16f44c305bf14221a1413d0093123a2fc42f98f2a100e3cdc799868d0cf8000c59b868f⟩,
⟨32,0x6f5f645ac70380120082011,36,0x1d8118006a05f31e540f20046003c05761b3000e079d08000aa033e08a41bf221f47180e491ce002d82080f2e1e743cf47a18b4d10101ffc6e0084f00260048007068f⟩,
⟨140,0xdebec881500500208080022008,13,0x2107b8065801e068d00063ce879e8f431148004870e0e49⟩,
⟨236,0x6c8b58f9d00cc05802380e00440124082011,28,0x7781df81d50987130a28441fc80930dd41e743d60f2a0cf8000c452001208203cb879d0f3d1e862cdc5a68808001c1a3c15507ff⟩,
⟨32,0x37afb22d6381c0082011,33,0x3ca0046015407608ff123a023015501eb00401a3433e0a84114837e47180e491ce002d82080f2e1e743cf47a18b3710101ffc6e0084f00260048007068f⟩,
⟨19,0x1bd7d916b1c0e0041,62,0x1de072204960fdc1f800f30dbc1c6864781111c1c1cec3418f111e280fb475a8eb31d601e443660b220d0a23b44ee8f33123a09a479500be0f563ca4130026100402d3459b841010101ffc6f88df21b8002d842780131ce03924718068f0cf8000c7958f2e1e743cf47a18a84001c22900090df9⟩,
⟨32,0x3645ac705481c0082010,57,0x79907f20fdc7370e4707c01b782dc8c8f022238383418f111e283ad47598eb00f221b3034288ed13ba2474134868d0cf82a104520df9016c22806f904100c0222606f88a8b166e2d3440407ff1b80213c7a7801300241a3c3d58f2e1e743cf47a18f331e543ca4130800e⟩,
⟨85,0x1baad63e9bb3a2128054012408203a,4,0x97204e8001847f⟩,
⟨140,0x3645ac7cbb85801c008003f81600a0020,9,0x79907f20fdc3ff87ab1e5c3ce879e8f43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨236,0xd916b1c33007002f8164082010,41,0xf0e007212b41d4877e07801e0405b0df2166e2d343ce87ab08fe23a848f06cc00aa38ec72280be004017c87970f3a1e7a3d0c7998f2a1e52098433e08080ffe37004278f4f00260048007068f⟩,
⟨248,0x6c8b58e07002f0140082010,43,0x26d038b076c0e481edc1f983fb0cf8229005b08981be22a2c40404100ffe370042780120d1e1e743d58f391cdc391c36600551c76391405f00200be43cb87a780131e743cf47a18f331e543ca4130800e⟩,
⟨140,0x3645ac70380140082010,47,0x2c1c4f684da130e3a5c3bf00ec0f021eec07c008c0cf822904500df2151610405a688080ffe370042780120d1e1e743d5847f1cdc391c36600551c76391405f00200be43cb87a780131e743cf47a18f331e543ca4130800e⟩,
⟨32,0x1b22d6381c0082010,68,0x103a1970693871615c0367459e8d9316c82bb8256893b1e2400e476a8ed61da63b4851789b21d38266c48807550118247836600551c7639f87228e4408fe02f80100f391e661e7479507ab0be43ca4130868d0cf83cb879d0f3d1e862a286fc80b61e963d0444c0df115162cdc5a688080ffe37004278f4f00260048007068f⟩,
⟨85,0x6c8b58e19806481c00a2041,47,0x3c480888ed615f428bc50889b2123c02d859b8b4d0eaa261864788080cf81e742000e6e1c8e0f802df02b3114037c83468601113037c454588a408203cb879d0f3d1e860aa015507ff1b80213c7a7801300241a3c0070020⟩,
⟨85,0x3645ac70cc01c00a2041,50,0x508891d0126120479502041e661b3002a800310fa2cdc5a68986191e202033e0e2d1c881e742000e6e1c8e0f802df02b3114037c83468601113037c454588a408203cb879d0f3d1e860aa015507ff1b80213c7a7801300241a3c0070020⟩,
⟨85,0x1b22d6381c00a2041,41,0x481135c081036609b71d663a7074d005507c016f815982aa0eaa1a3433e08a41bf221f405b08a01be4202020807ff1b803cb879d0f3d1e86180444c0df1109e3d3c347801200262a2c0070020⟩,
⟨140,0x6c8b58e0c805401c0082028,33,0xe2d010c39ac1c502ae01121ba83d606cc08fe120401e068d00063ce879e8f4311481ffc6e008a01be422606f8884f1e9e1a3c0090013151600380100055⟩,
⟨147,0x19907903c41d00ba05c02a4132087,2,0x47f891d⟩,
⟨140,0x3645ac706402a00e0041,37,0x6cc0966065c01b8e191c7639187228e43079c12a804600560d1a000c452087d08201ffc6e00f2e1e743cf47a18601113037c44278f4f0d1e00480098a8b001c008002a803c⟩,
⟨236,0x3645ac70b0038010007f03e81600a0020,7,0x1d803c2077307f20fdc3a207ff⟩,
⟨60,0x1b22d6383240e0041,41,0x38a07d202187240e2d1cde39ac076008900780aa015d86fa0d1a19f000188a4016c22806f904101e5c3ce879e8f430c0222606f88a8b169a20203ff8dc0109e3d3c0098012001c1a3c0100055⟩,
⟨28,0x1b22d6381c0090041,36,0x381e747240e2d0f5839bc7358f3301d81b3015408a41bf222806f908981be22a2c2080f2e1e743cf47a18b4d10101ffc6e0084f1e9e004c009000e0d1e008002a803c⟩,
⟨137,0x6b2353611007a03c41d00e505c02a40a00490228080022005,9,0xbe31ae415fc38b018a028801a434f01eb⟩,
⟨32,0x1b22d6385840e0041,52,0x460a843d605e90f22076804483e1032e0a987240e191c9e39bc7368e6c0d1a000c05b08a01be422606f88a8b08203cb879d0f3d1e862cdc40407ff00aa023001e0dda103a20800e98dc0109e00480f5801c00402a280070f4b1e823d3c009868f⟩,
⟨19,0xd916b1c0e0041,28,0x7dc1e803bd86ea0dca03b0010001c00aa104044c08a00ffe37c46f90dc0109e3d3c009868f1e5c3ce879e8f43151600384520012⟩,
⟨28,0x2400e2061,2,0x4028808⟩,
⟨32,0x2000fe07203881800b60590280124060018,9,0x5280de239e07310e6506301e0c3b905e9⟩,
⟨35,0x21104001fc0e40710320140092030,5,0x546105c1bc04088e78⟩,
⟨60,0x1b22d6385f017c09903e81680b205602080d805c028,23,0x166804684dd08a6178828005ea0bea1de43bd87600cf83ce879e8f431508229000907f90038004c0070601⟩,
⟨85,0x6c8b58e17c08e02c013207d03a017008203a01700a004001d,24,0x11a2c88229826404c0140004005fa00063cac7970f3a1e7a3d0c54208a4002437e43fc87ff0038004c0070601⟩,
⟨60,0x3645ac704c81fc0fa0590280124082020,64,0x9c2081873a854b0f6a1ee03a1073b0e08086c1ce00551b843c6056b0af00ed81e083c0878d0ede0e142ec05e7007812a821b0515077018582df03ce07b80f847158e831cfe38b872300230f3a00803468a8b150821f43fc8dc30ffe00701c10b370d1e18040978003114800482b38013001c3ce879e8f43⟩,
⟨60,0x1b22d6382640fa0590280124082020,47,0x166804684dd08a6178828d0500103416fc30b05e70a8c15147a583ce07b8046837c0f411cf6392471f88a1114000f009786010d1a19f00018a8b15142a10452086e0ace3ce879e8f430ff237103ff801c00260038009068f⟩,
⟨60,0xd916b1c1320590280124082020,37,0x53c0e1020682df073b0c2a20b82e285330a8c3d2c1ee06f81e8239ec72488951132226001e068d15162a28452086e0ace3ce879e8f431b8637103ff801c00260038009068f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨85,0x3645ac704c8144092041,44,0x160a323c6bc89ef130e1b843bf0dc21d2e1e3478c08ea16441ce0592891d011a3ce43ed8f330f3a3ca83d58f2904c8098013086d605561a3c33e0f2b1e5c3ce879e8f43150800486fc87f90ffe0070009800e⟩,
⟨140,0x3645ac705b82a4132041,23,0x2f1c4728a1f11fc3a5c4cc099516563a7c4d489c2123a023433e0a841bf21fe43ff801c0026003859b868f⟩,
⟨67,0x6c8b58e26704c8124082020,36,0x1c9e010c72287ac078601583ed808c1e961be07a0810d07a814802df8c8f0b7c1a340018a8b114821b82b38f3a1e7a3d0c6e187ff0038004c007068f00241be801e0055⟩,
⟨63,0x6c8b58e0a804c8124082020,24,0x23401e001f826103c03ca42f987ac1e5401583ed868f000600482b38f3a1e7a3d0c00e0013001c1be801e0055⟩,
⟨60,0xd916b1f3a009902d0124082020,27,0x3e40f00dc203d63c601308b251e522cb4795068f00062a1000905671e743cf47a187f90ffe0070009800e00780154021803f⟩,
⟨35,0x6ea42820fe07e02000e40710280124060005,7,0x8c0ad08a0113039187220e49⟩,
⟨67,0xd3767442800c005b0200060020,2,0x1e505b9⟩,
⟨60,0x3645ac704c8124082020,24,0x781eb00218023011800fc02a868d00062a2c452087d0ace3ce879e8f431b8637103ff801c00260038009068f⟩,
⟨63,0x6c8b58f9d00a00320130041,18,0x4500e280a5c05080018a8b1148159c79d0f3d1e8637103ff801c00260038009068f⟩,
⟨248,0x6c8b58e14003f0124082020,24,0x6a40f3806106011c382254450068d00062a2c45205671e743cf47a18dc31b881ffc00e0013001c0048347803c⟩,
⟨63,0x3645ac70a00124082020,37,0x145003c385c0b2079d04c20bfc061031c06580d481e700fd0a08139c28a83b801f000fc1f403dc0d1a000c45200120ace007000986fa03e800f00070f2b1e5c3ce879e8f43⟩,
⟨60,0x1b22d638124082020,29,0x1e204c205b41558e240046391401f81f400781a340018f2b1e5c2a2c452087d0ace3ce879e8f431b8637103ff801c00260038009068f⟩,
⟨63,0x3645ac7cbb8124082008,62,0x9f89c310501aa8356054603ac39ec729851d028a261c6cc87600efc370874b86f80f1a3c602dc88ea01ea2c887998b2501182474046879d1e5402f83d58f290cf82a106fc886e0ff2109420b802300aa105401e0f2e1b88370c3ff801c0d1e159c79d0f3d1e86004c43e88a400242a2c0070003⟩,
⟨248,0x369db22d90eb1f3a208003881a00b4056028012407403000f0070010005,15,0x53835501d60a4e15187280e781c9a38ac0a283850ec03ce879e8f43⟩,
⟨269,0xdd4ed3b643a6ece889981fc0fc07d02000fc0710340140074030,6,0x39d85270e3439ec29e88a0⟩,
⟨32,0x1b22d638124082008,62,0xed81461ca6206844c051e0040147c08687a001f03d2c6e106f81e82148c3c68f180aaa17642dc8c8f16442c94046008d0fb609d0140827604c200fc3468a8a150837e443707f9084a0d1820b802300aa105401e0f2e1b88370c3ff801c0d1e159c79d0f3d1e86004c43e88a400242a2c0070003⟩,
⟨32,0xd916b1c092041,74,0x223822e0a8c141011c8e7b0a480e2428e85c5072c261c086877e0bb23d2c2cd879d1e54094437c0f410f1a370863c87ab0be43ca464780f50d0a3a5c78a8ec204c2023004688ea11d20130029005603ea00800118055082a109401e06fa0d1a19f00018f2e15162a2854208a41bf221f443705671e743cf47a187f91b8637103ff801c00260038009068f⟩,
⟨35,0x3645ac70a00264082010,31,0x1df83c686b716443ccc592891d011a1e7479500be0f563ca4132026004c21a3c33e0f2b1e5c3ce879e8f43150837e43fc87ff0038004c0070020⟩,
⟨60,0x3645ac7ce88500132041,29,0xdc21a863c604cf0b25084a010c647808c0d981f6c799868d0d1e19f054208a4002437e42b38f3a1e7a3d0c3fc87ff0038004c0070020⟩,
⟨35,0x3645ac70a002a4132041,38,0x3bf078d0d6e11785910b25123a023426a868f0cf82a106fc87f900402cb43ff801c07901e743d60f281e523ca830b03dc050200f001185670026003879d0f3d1e861a344520012⟩,
⟨60,0x1b22d6382a0082018,14,0x36607f2063c1a343478f2e1e743cf47a180120038004c0070020⟩,
⟨63,0x3645ac70648280132041,19,0x37086a18f18133c2c94347867c150800486fc87f90ffe0070009800e191e023001e0382⟩,
⟨63,0x1b22d638324132041,16,0x1d4226dc5958ba2007e19f054200121bf21ffc00e0013001c023401e0382⟩,
⟨85,0x6eab58fa6c10e88242fc170088035c15209604402000fe07d03881600aa05002080dc060011,19,0x18443da85cc105c150c41402d3118201500268243032e01ac33e000305023ccc2e28779⟩,
⟨35,0xd916b1c132041,62,0x15c0055130e1df83b00dc20f1a3a5c78c08ed11d42c943ce8a1b165a1eb02de82511e661b3001f83151c3239e07320e81114022607a78e461c8a39107218e49191e008c046091d011a135401e0b37070419f05458a84114837e42b38f3a1e7a3d0c3fc8dc31b881ffc00e0013001c00483478020⟩,
⟨60,0x4041d00e106c032418c0a90388144082011,9,0x70a0e7628bc15802b20eaa1a3c490867c⟩,
⟨63,0xdd56b1f4819d10bf05782200a905381fc0e206002d01580a004101b80c0040011,11,0xe9c2e40233011e20a022d09c30cf813540358003⟩,
⟨85,0x36f9b2107403841b00d706482a414a041,7,0x24105dc0bb90d1e24844f6867c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨63,0x1b22d638504082018,58,0x2dc803f1384287c02a803c120027b418c82611e54178818e032c065a0c387958a8a150837e42b387f9082a3cb85fc8c0512421fc879d067c0d982c5c3468f3d1e8600804500dc40ffe007000980120d1e2a2c0070e811cd2390c70c8e461e823d3c724816d1c4839140018023⟩,
⟨85,0x1b22d6385041ae041,58,0x29d073b0e2c1f105fb0c381bb420b85418dca1050323c4e089c31384287c4768eba00aa240035b8a8a150822906fc886e0ace1fe479c8bf9180a24843f90f3a0cf81b3058b80230d1a3cf47a180201130370c4500dc40ffe007000980120d1e2a2c0070e781c8c3d047a78e49⟩,
⟨63,0xd916b1c282041,26,0x130807d0f561ac43ce877a0302364c02a8352007e05b47320e241c8a1a340018f2e1e743cf47a1801c002600380100023⟩,
⟨85,0xd916b1c0b6041,34,0x11f806b1c38141015b83d9079c01f81a9026106381eac3d607a400062a2c6e207ff00381a3c1ee003f0ace004c346841500463cb879d0f3d1e8600384520012⟩,
⟨60,0x1b22d638318082019,39,0x141028a8021112a00f00250e1c0c02094c1ec83ce06a4000c54587f91b8637103ff8c050fe4007034786cc162e00801ee003f0ace004c346841500463cb879d0f3d1e8600384520012⟩,
⟨32,0xd916b1c1ae041,38,0x2d48c9f131627081e500431e540cb401e0ec013da1adc54207f90ffe24843f9001c0d1e19f03660b17004018581ee003f0ace004c346841500463cb879d0f3d1e8600384520012⟩,
⟨19,0x6c8b58e041,11,0x364c010077a02c81e7402a80230038004c001800e⟩,
⟨32,0x6c880e2041,45,0xa800b4230704c3045e0b7a184c30b03c807b8391c7a78e1a1c381be448e84d50ca60c783fc801c10dc1a3c33e0f2e1e743cf47a18a8a114800481c18b170d1a0a0414e02611e523ca800705f31e663ce479e0013⟩,
⟨35,0xd9105000c0041,42,0x3fe085a165a304c60905a11bcc261822f05bd0c2618581e403dc15142290140829c04c23ca4795000e0be63ccc01007f909aa247418f03831e5c3ce879e8f430d1e004833e0b171e723cf0009868d⟩,
⟨60,0xd9103580c0041,71,0x8f4082022705cc20c41dc03bd0b7a322c1d50986130a0bf44428a1118162bc06d08f111e161dfc6ca86851d6a3acc75808a00f361ff05f889ae1be4370042b884f1c62390471b0f4f1c863924011891d09aa0c783fc867c00063cb879d0f3d1e862a2c0090f3707061eb059b8b170d1a1a3c14082611e523ca80070f331e723cf00098020⟩,
⟨63,0xd9105040c2041,55,0xa4041285be0d6a0acc04e81b1009603f01dc027909020e2815d80860c022cfc44c08a00d9c37c46f90de60cae213c70c8e711c7638b47a78e461c8a3910724868f0cf8000c54588a400243cdc58b868d05020a701308f291e5400382f98f331e723cf00098020⟩,
⟨85,0x1a9a07c83a41520900380184060020,7,0xf7c70e06ce1e9e214842b0f39⟩,
⟨60,0x6c881ac041,41,0x8621e9e26b870e0eb007be2c083670b43167e166802a89860b7a184c30b03c8100e0f7001f803c0cf82a284520012166e2c5c346868f05020a701308f291e5400382f98f331e723cf00098020⟩,
⟨63,0x6c880c2041,27,0x117802a84d50c2c0f2040383dc007e22900090281053809847948f2a001c17cc7998020168800f058b8f391e78004c346868f⟩,
⟨14,0x3644041,55,0xe7c040039015dc18043ac8a1111301f040498df11b803d3042b884f1e9c38b47a78e441c86392448e8023063c00fc5a209871b521e3801e0020050209847948b370f583ca858b83831e663ce479e001300242a10545800e1e5c3ce879e8f430d1a1a3c33e0003⟩,
⟨18,0xd3667401e20d80548264082020,24,0x53814bc132845e14340f8845208ee198c2fc44d70f371c923d3c7a4000e166e33a82f984d5123a19f060b068f⟩,
⟨19,0x35e9ac7d3769003300e806c02a413204101d00d8062011,14,0x6c90af00b4828444e1098609ba0a5014a857f166e1a3c48e867c⟩,
⟨19,0x19d008083c41520990300104040011,43,0x2bc03b60a11073e261404003aa07140ee01ee00130c02024c44c88a10ff61e701f10df11be43700452068d000638c07248f4f1e90003859b87ac0be6247460b068f1e6026ac33e0cea1e783ce400907f9⟩,
⟨32,0x69b82000f106c02a4132041,5,0xbef0d182d6060b068f⟩,
⟨18,0x67401e20a904c8180082020,30,0x33f089b04d2099413085be113222843fd801307c437c46f90dc000403cf079c801213562474347867c1c923d3c7a4000e0ff233a87948f2a⟩,
⟨19,0x674043a19008083c41400910440180082020,23,0x12a81ec04770afe282444d8f300b7c226445087fe07c437c46f90dc011481a343478e491e9e3d200070cea⟩,
⟨19,0x67401e20990300104040010,21,0xde5199e2d600098e941d343a5c7898a1a152a246413282610cf8003859b868f0ff233a87948f2a⟩,
⟨35,0x4601000788360132041,7,0x37946678b581e26003859b868f⟩,
⟨60,0x1af40fc04001e40e806c02e0082030,18,0x79c8f3c0b7a36482908da81bc436747010dcb1946330c65e8dad0d1a1a3c7a4000e⟩,
⟨63,0x6bd358e1f906c03580cc041,6,0x3470d9210563d3079f800e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨126,0xd7a69bb3741f906c02d815009902080d8060011,12,0x1e723cf02de803f0524026023000031c7e3d3c7a4000e⟩,
⟨140,0x35e9a6ecdd07e436c1a00cc03c81c00d8054028413208802080d8060011,17,0x59f16fe327c53f8d8c15dc2bc057a8a11130c01f8346867c166e1a3c15e0f0e⟩,
⟨141,0x87436c1a00cc04001e40e8070036016e0a104c8240110041,17,0x9c7160c26905c00b7f193e29fc6c60aee15e02bd450889860d1a19f059b868f⟩,
⟨190,0xd7a6b233a010007903c41b00d7054026411004101c00c0040011,49,0x9f30e2c372c07580560d141db0017039917003cf01c80a7f1e722bb82408a110524261c6cc868d000638707180e491e9e3d207960f291e543cf4664008d1e1c00f06f2800e165a238433e0cea1d803a700118eaa199a2cdc34782bc⟩,
⟨190,0x35e9ac8d3767402000f207883601500990440104040011,39,0x2b705e18b6316c82d644c28dcb14221a385780d9d1b1802f8641808d0b7e02307878f0e007837940070f2c05783a7c7550ccd1d383b0059688e1004619f059b868f05401a3467505f3⟩,
⟨190,0xce804001e20990440180082020,40,0x8a20a0c07e04aa0b320a942408f391e781fec6fb8df61bea02f8150079c10001ff859688e10d1a19f00018e3f1e9e3d200070cea0f5817cc00900131e363c806668b370d1e3b0001187f9⟩,
⟨245,0x19d00ff07f01e60f1070032014c06002080c0040011,18,0x15285be1e7203e479e06c30ff637dc6fb0df50d1a000c70e0f4f1e9000383fc82bc⟩,
⟨248,0x33a010007903c41c00d8064026412004101b80c0040008,21,0x60111320f3404803b407200e2801705bf0d1a000c70e0e491e9e3d206750f291e543794007068f⟩,
⟨260,0x19d008003c81e20e006c032016e0a604c825812004101c00c0040008,27,0x16a4654861611420f3433c860107b022640480390005c1a340018e1c1c923d3c7a40cea1e523ca876000231bca003834780f8⟩,
⟨245,0xce804001e20e004c8180082020,64,0x16f231305c485a913082c2864f877e0f1a319438b073807bc024879e06cc1e721204255010400fc03e07890f0e0078379407a8f3d05401e7040007fe0d1a000c70e0f4f1e9000387960cea0f5817cc7948f2a00240af00098ec21e0e3c6c7900ccd166e1a3c76000230ff207d448e09201244247805f067c⟩,
⟨91,0x67402000f104c8180082020,33,0xf3a0ab6016c0c50d690eaa1fb83db808000bc0e641c70b2d01ea07d405f00231dea33340018e1c1c603d3c7a4000e166e1a3c3fc8f2a0be6004815e0013⟩,
⟨18,0x33a00f104c8180082020,33,0x88f055803e401086cc00ac0f7079e87f2054016f840007fe063c0f886e008a400b60af000980120d1a1a3c0018e1c1c923d3c7a4000e07043cb067505f3⟩,
⟨19,0x21d07882e8162091,3,0x308055a8ab4⟩,
⟨91,0x674045821d0c803f81d80b805b82c015c0a004b024408201c,18,0x6530b0117762ef85bc8a9a12980f041c8038a0d1a1a3c33e0f2a1d763b046120cea⟩,
⟨91,0xd7a6b1f4dd9d013388b043a1f80c803f81d80e806c03301700b005702a012c08003e814009e04d0248104062021,39,0x32703bf0dda0b842078288072808a6083c0590394043202d402d850118481a3c72d8e841e9e33a82f9842504c20a047948f2a0c02323c0a200030b7e17142df08a11e9000387a60f3f⟩,
⟨18,0x19d007882640c0041,70,0x6d0868b198434285b10a671388231c498805b0ff6261829107381e78323c2df07161e721b306c48d8a11362b1c3aa831e11aa258c50488ee00263cf444c88a10f3820003ff0e941d1437c46f90de61b80229074d8e9a1d303a5c0118f131dae286854a891904c20a0421280121e521eb06750f2a1e5819f07a4000e07042cdc34787f9⟩,
⟨91,0x1e20ba04c82440c0041,23,0x3a745488eb0131e1a1447987db15701fec3ff0de61b80008c54a8b370d1e1fe479e0f391e66004848c867c⟩,
⟨190,0x2020f105d82640c0041,14,0x3ed859b0ffc14886f30dc00d1e19f07a4000e0ff20048672856c⟩,
⟨245,0x1e20e004c82440c0041,36,0x96a04e83660947199011fc3ce0de51e7a00803d487bf0ff620003ff0dbe0cf8000c71f8f4f1e90003859b868f1e783ce479980120be22e185b48e9c004602f802d87f9⟩,
⟨91,0xf104c82440c0041,42,0x6bb0d7b0e0815543958f3a13f03cf46b78c8f126a365049e07ef0fdc26845480a13118a2b2854900f51d383bd47498023199a02f82b60ce718722da402d89190d1a19f07a4000e166e1a3c3fc8012⟩,
⟨190,0x1a9cd3688c433410007402e81400990300104060029,35,0x2c2826d0b8d13441efc40a84b509601b300df00371e243c385ac891e124424700fa89a3163c238433e0e3f1e9e3d200070b370d1e1fe479e0f391d3812a807e0003⟩,
⟨245,0x1a9cd3767441500a104c82240e4041,8,0xd9806a448f01f50cf800381c10f33⟩,
⟨63,0xd3767442000e807003241700a804802200e00600240104040008,37,0x904007e00f03ce07ab04c206583aa8a2f13dc209c415844c037c06dc01b867c1c7e3d3c7a4000e1e5c12a807e0003093e11fc664068f0ff23d3043907bf0ff63cf079c8f33⟩,
⟨260,0x11686683300fb06c035c18c0a104c8220082029,10,0x5ad0aee1700284458504da130e19f059b868f⟩,
⟨63,0xd4e69b82000990380180090041,55,0x372c518068e1b2404106958c8f1aec02346a08a2d1e243c3848589b200781e703d58261009600fc366067c00063aa874e0ec01e5c33202128f4c10e41fec07a87bf16563cf079c80be092c127c23f8e9f199a2cdc34780231508016c79980200ff20048431800e⟩,
⟨63,0x6a734dc10004c81c00c0041,32,0x96a04e801f87bf07962cac21280be092c000c71f8e491e9e3d2079e0f391e662a100118e9f199a2cdc34784aa093e11fc00900200ff2016c431800e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨32,0x34dc10004c81c00c0041,34,0x58504da171a3c48491091c16b236504d188e115dc2bc05958ad61bca20006fd8f3d007e11fc010067c00242a1002d8e9f199a2cdc3478e9c00461fe4431800e⟩,
⟨32,0x10004c81c00c0041,44,0x1bb02eb45b00d221b9a1fc03f48ecd16002e347888f0f12382d646ca09a311c22bb85780af415f42d005958ad610b63cf43ff0f3b1e74008074e0ef51dd83a7c0118ccd0cf82cdc34787f91508016c431800e⟩,
⟨18,0x4c81c00c0041,38,0x5780d91142232704c305b907c41a0c78884251d6a3acc4c788f011fe2fb448e87db0ff61ff86f30dc000402a1002d8f3c1e723ccc00907f90cf839247a78f48166e1a3c431800e⟩,
⟨32,0x34dc1f60ef07382020fa07b835814209904b81c00a8041,42,0x38c87360e4809b41fd83b8077e0acc3b50de0075409943d60f39191616e42de8b7e130c24d44c2898c05fa19f07190e701016004845208a11be422646f885be07c4109434788631c923d3c7a4000e⟩,
⟨32,0x69b846010106c03581740a104c82200e0041,45,0x3b807140f70043055b04ca17cc54884051d3a024c74b8a1100402bc03bd0d911bec33086d0868d0cf8000c7180e491e9e2cdc00908a41bcc228444c8f48084a3b847790f0d1e26338c78c0df11be41a3c431800e⟩,
⟨63,0x1a6e0cc84041e40ba05082640e0041,31,0xee01c503dc010c156c13285f31522101474e80931d2e1a3433e00031c6039247a78b37002422906f308a11be422646f8868f10c63d200070425⟩,
⟨32,0x34dc23008083601740a104c82200e0041,30,0x15e017204ca3ca82dc8aee19382844341803f130e36a4010067c000638c059b80121bcc22646f883e2084a1a3c4318e491e9e3d200070f13⟩,
⟨63,0x69b84cc0fa050826411208003f81f40c2041,18,0x1882b30ab609942f98405123a24640fa868d0cf8000c70e0e491e9e3d200070425⟩,
⟨91,0x33a0266050826410007f03e81840b0041,14,0x1df83f907140acc0430265000638c07380f4f1e9000384058425⟩,
⟨32,0xd3708c02020ba05082640e0041,33,0xeb31d7c26944c08bed0b72101402d8b4c16181e60010003f19c63c60346867c002422906f308a11be422646f885be07c4109434788631c923d3c7a4000e⟩,
⟨63,0x1a6ece886a02020f105d0264082020,16,0x11e02fb448e84050d1a19f07248f4f166e22906f308a11be41a3c7a4000e⟩,
⟨32,0x69b82020ba05082640e0041,37,0x4dd134a0a5014a855b0afe0f701dc038a010c099479805f3007e2a4475a8ea100401a3433e00031c6000484520de6114237c844c8df107c4109434788631c923d3c7a4000e⟩,
⟨32,0x34dc10105082640e0041,24,0xb28261820285b7150833a86430ce500400f88212868d0cf839247a788a41bcc22846f9068f10c63d200070f38⟩,
⟨91,0x1a6ece883c41d00bb054825810e036,4,0xb282a106430ce5⟩,
⟨63,0xd3767442020f10500264082020,20,0xb2e26605f6803f00b626182dc840507c41a3433e0e491e9e22906f308a11be41a3c7a4000e⟩,
⟨91,0x1a6ece883a01520a004c81c0082021,28,0x1282282076888d01d3e3a4c7580df71bc236a44c9899211e023b8208867c166e107455c038807260eb4208080c0d1e0048431800e⟩,
⟨190,0xd37674433010107883441500a004c8244110041,25,0x58301620b842b0056411b8148864785be11362b08346867c000622846f90601113237c43478f48001c3ccc255047f⟩,
⟨190,0x69bb3a219808082640e0041,56,0xbcc10683c200400ec41e782050564027406fc25a805202a01b043cc0cc21bec21ec6c709431e20234005f09a1133a19f071f8f4f166e22846f908991be23d2079e0f391e66107455c038807260eb4208080c002412a807e047f00b600fc0100de610c600383478003⟩,
⟨63,0x34dd9d108082640e0041,53,0x7240bd41c5816f076a016203ec2c185600ac814882df089b158e28204680e941d323a6874b80be01f812a823f805b15700e201c983ad083a104001f8f391e661a3433e00031d003d3c4060012114837984508df20c0222646f8868f10c63d200070020⟩,
⟨177,0x6641e20d005d0280122088,5,0xe941412004c74d0e97⟩,
⟨190,0x69bb4da10104c82440e0041,36,0x7e81d8836e81500d822d103cc09a1143402c444d89190cf8000c59b880b114237c844c8df1004033a879885be07c4104c01f80120d1e218c7248f4f1e90003879e0f39⟩,
⟨245,0x34dc10105402640e0041,27,0xee01c503dc0748156c0b900be100e1a340018e301c923d3c45208a11be422646f8868f10c63d200070f2a0be6104c01f8012⟩,
⟨260,0xce809981d00a9050026412008003f81f40c2041,31,0x23b84bc857f0f300f701fc83b8077e0e281598aee074809840b9068d000638c07248e701e9e3d200070b370d1e202c67504131e523ca848e867c⟩,
⟨32,0x1a6e08082640e0041,26,0x4a200be1136041007a85be07c4104c675003f004019f07248f4f101600484520de6114237c844c8df10d1e218c7a4000e⟩,
⟨63,0x19d008082640e0041,33,0x776129016f836683e21b441da80ab04131e621eb0675067c000638c07248e701e9e202c00908a4114237c844c8df110c63d200070b4e1e7a3ce8010068f⟩,
⟨190,0x20209904801c00aa041,39,0x117c64e04ad1e243b584dc89b607fa1b340ab0d940ee41de8001880b114837984508df2113237c45a70f3d1e7400fc4d58a840cf800801f104101018004834788631c923d3c7a4000e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨190,0x10104c82400e0041,29,0x2b304c20fec3d587a00ed402f82df03e2082039247380f4f1016203045208a11be41ecc79e8f3a004022646f8868f10c63d200070012⟩,
⟨245,0x34de0d004c82000c205c02d8104040010,17,0x99e0d9a092c1c403ee07400ef83d0067c1ce03d3c7a4080c0d1e37f879d800e⟩,
⟨245,0x10104c81c0082020,45,0xaae134c175c1ec09b00ad83ad476b0948136e1ae03668da202ac1e7807a889b0b7c0f88346867c000639247a788a41bcc22846f90dfe1e762d383d98f3d1e74008044c8df10d1e218c7a4000e002400fc15e00be⟩,
⟨32,0x8082640e0041,45,0xa170162117c44d81120b7c10282e306050f4005583668977152a26ac1c40393075a109407a8919017c00fc3d98b4e1bfc3cf479d8f3a004022644508df11be4229033e00031c7e3d3c7a40863001c2030009068f⟩,
⟨63,0x35920ba04c82440e0041,10,0x54a8cc11bca2d386fd8b370d1e218c0070020⟩,
⟨190,0x4c82440fe07d038010407e021,34,0x2d70b4b199a3af44c308d00aaa226c2df05c5081418583468f48166e008048c867c114422782128ab81e743cf401f838807260eb4406068f10c600382098012⟩,
⟨190,0x266079826412207f03e81c0082021,51,0x1aa0304865902961d9042a883f0f3c26703a208d00dba226c71f8e531ce03a1059b880b0cde3cf079c8ab81e743cf401f8863082602f80a8079800061b044730df61bea246433e0020084a0e201c983ad10181088346868f00243d3c7a4000e⟩,
⟨178,0xd3767444ce0f106802e814009904881f4092041,16,0x16411fc170898d11b823400588003001c246433e06011570323c2df85be⟩,
⟨190,0x79826412207f03e81c0082021,36,0xe3c1cfc39c071615922b1c05900be0d821e604730df61bea39c07a78f4810c6003801009190cf819bc21284131e7210883468f3a1e7a00fc1c40393075a2030009068f⟩,
⟨190,0x26412207f03e81c0082021,39,0x1c7839f87160e702b1c3cc08d511a0238474b099c16b0379405f0ab81e743cf401f83881e720e4c1d68422082610943468e701e9e3d2059b8863001c20303478020123219f03378012⟩,
⟨245,0x3c81a00ba04c82440e0041,16,0x184a2ad455a08d016962a4454a8ea116b037943478863001c008048c867c⟩,
⟨260,0xd3703f01e20b10488200082020,10,0x255047c07b02ad455a0aae0afe1a347a4000e⟩,
⟨269,0x5d028013209103f81f40e0041,47,0x1d881fa01500dba3cf03608f39100e30584ce08d00f3c10003cc08e6000639c059b868f1016008048c867c114436706d48df51bec03d444d85be07c039247a78f480d1a18040820f3a1e7a00fc05f089e0cde0048431800e⟩,
⟨260,0x2e813209103f81f40e0041,27,0x3ac84780c161d3e10145488265021a041079d0f3d007e1a347248f4f1e902cdc3478863001c0af048c867c0cde004844f00be⟩,
⟨190,0x13209103f81f40e0041,47,0x27e447d8aae182c24d022b8d7600ca089438d01fc01e614201c40515077012a816d83dc07b015b06750ce71872313c082089b0b7c0f8005f0601113c1a340018e301c923d3c7a40863001c20303478020123219f03378012⟩,
⟨260,0x5802a413209104001c0082020,27,0xf282ca056c19ca3ce85df0b0c1522099479e8ba713263a845a80b580d183058346868f0cf839247a78f4810c6003801002bc⟩,
⟨269,0x7e82ec15009903f81c0082020,28,0xe2e32a80798b4e07103cf41dc0f3a07b810142b60cea19ce339034680031c6039247a78f48166e218c007080c0d1e00803378012⟩,
⟨273,0x19d006682e816009904881f00e0041,27,0x26145080b5915ee2a3844b8ea31d3a3c787490e91016203d446b08d3158e2cdc34788630040246433e08991e90003813282bc⟩,
⟨275,0x2c013209103f81c0082020,33,0xa9500461e601f803bf071403cc38b0111080a3ce879e803f021a3ce440381040d1a1a3c0018e301c9239c07a78863101600803378012113202f87a4000e⟩,
⟨281,0x1ac8d3688c41e20cc05d02c01400990488134082029,24,0x960204c0ec81cd00a4051039c07540d822cfc3cc08d5152a3a5834780031ca63d3c7a4000e123219f079e0f39⟩,
⟨284,0x69b44600990380134082029,16,0x7a014841f86c10f302d60011868f0006394c7a78f4810c600380090020⟩,
⟨281,0x69b73a20ba05802801320910380134082029,16,0x11922318563894d02323a307508e960238218c00709190cf83ce879e803f⟩,
⟨284,0x69bb3a223107883341740b00500244110087,7,0x2318464894d1d183a8474b0ac7⟩,
⟨302,0x69b73a20ba05802a014009904881f00e0041,38,0x4c285ef14202db057b88971e3c047009d06cc107e32ac4ce0da91b38234005880f5158e1c5808c847f000638fc7a78b370d1e218c01009190cf822647a4000e1e723ce879e803f⟩,
⟨275,0x16009904881fc0e0041,20,0xb630580970f3a1e7a00fc1c40393075a1088209842502261a34431800e1018004834780be⟩,
⟨313,0x10005c02b81580a80308104060021,16,0x2240708613047a184a0e201c983ad0826000c71f8f4f1e900038406068f⟩,
⟨190,0x9904881fc0e0041,39,0x11802cf8f3a078832246fb0ebd1e7a138007a8c22007e14542e286160bce04341ee013915762ad455a0aae0afe044c44c80be0cde1a3433e0e491e9e3d2059b868f10c600380090020⟩,
⟨269,0x1740b104c82440e0041,17,0x47c092c3ce85ac0f3d184a00fc34780200afe2ab855a0ab51e6e2af0431800e⟩,
⟨275,0x8003fc1f20f307403801760b8,11,0x2dec78f8eef1e1e3c3866b0da91b382e186728ce7⟩,
⟨315,0x8003f41e80f207003581a80bb,10,0x6b80b5f19f0339878d8eec1b1c2da46720ce7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨320,0x8c41fa0fa06a82f01640ac05402640e0041,13,0xcf8178c2ed46658adc16862bc059b8863001c0080701068f⟩,
⟨322,0x7f83f41ae0bb05882640e0041,14,0x7900c7a199633346d50b44166e218c007002019c83394701068f⟩,
⟨422,0x69b41fe0bb05882b01500990380104052020,29,0x13b0280044c5ac04961e7a36880a10e0207a612a83468f48166e218c007080b004015fc6720c8619ce1e783d48b86101800483478b69⟩,
⟨269,0xb104c82440e0041,37,0x89902ae050835f8da2169c216c79e8f3b1e7411fc0d3079e0f5233a85b48b86021a04e479b8abb156a2ad055e0aae0afe000c59b8863101800483478020114202f87a4000e⟩,
⟨322,0x1ae0bb04c82440e0041,37,0x45d0b7e12a81e98cf71ba4340c09c8ec01e403c6c3460023199a37946d50b441b521a3433e0b370d1e218c0090020114202f87a4000e021a33906728c4f1872339c675056c⟩,
⟨422,0x2ec13209103e81c0082020,22,0x1f481040c0219b83468e491e9e3d20007010d19d43ce879e8da202841e783d48b86101800483478b69⟩,
⟨320,0x7f83f41ac0bb05402640e0041,29,0x13b0280044c5ac049608fe2cdc431800e101600806720c39190c339c6750ceb0ad83ce879e8da20f3c1ea45c3080c00242da4701068f⟩,
⟨320,0x1fa0bb04c82440e0041,19,0x4ec5a181130d1830580a00e02166e1a3c431880b0024008045080be1e9000380868142⟩,
⟨320,0xbb04c82440e0041,11,0xe201c983ad034c22640a00f48001c2030009068f⟩,
⟨91,0x34dc0a904c81c0082021,8,0xb630583478863001c10942098012⟩,
⟨35,0x13209103e81c0082021,46,0x39d803e0e0e1b782b200520164196424b083f0d821e606fb887b16b0008c07a811c158e1c5808c847f00b63ce42110413084a1a3434780031c7e394c7a78f4810c6003840580120040246433e010d1e743cf401f8140⟩,
⟨91,0x6b234db9d008003fc1e20e9058028012208803e8184082020,40,0xb7c16fc36f03e507f018583dd8d031b703c8c46b0d7e15921ce01f6076402a01bb43660df71bec35446f2868d0d1e19f00018e491ce03d3c7a4000e10163cf433706010f583cc479e0f39⟩,
⟨35,0x9904881f40e0041,39,0xfbc38b0738158e1e6046a88d6152a3a585ac005b1e72099440383e90208008c300866e0d1a1a3c7248e701e9e218c00900200578246433e08a1017c3d20007010d1e743cf401f8140⟩,
⟨91,0xe804c82440e0041,37,0xf121b2033545778ca911b8323c5668ab611a03c6c7838eec13382d0c5a20a91152a3a8474e0b58166e1a3c431880b0024008048c867c114202f808681401132008c7a4000e⟩,
⟨178,0x8c42000ff07e83e81ec0f407883a41a20ba0500264122087,16,0x1a063c7c5c28f1916b233e05770af711b8323c5668d871b0c246474e0ea1⟩,
⟨245,0x67441500a004c82440e0041,5,0x12e1e6604340a00023⟩,
⟨178,0xce808c42000ff07e83e81ec0f407883a41740b00500264122087,3,0x23580590919⟩,
⟨260,0x3401500a004c82440e0041,51,0x30c456e8b7716d82dec76083901d243a441c88a02075424d44c288dc142002c4468068d166e24646ce0da91e543bc87918aef1e3c3bb80590df71bec380845080be0cf80080405801211323d206f2805b0d1e218c007011101ea05000868023⟩,
⟨35,0x1500a004c82440e0041,31,0x2d7c5b60db319f036180820f1e1ddc02c808880f50cf8202c0090020114202f808681401c0422640118f481b3837d86fb8de500b61a3c431800e⟩,
⟨35,0xa804c82440e0041,15,0x125823f8f3306180994011838210c6003815e0f3a1e7a00fc0a0005b⟩,
⟨35,0x4c82440e0041,6,0x60b002300b61a3c431800e⟩,
⟨63,0x5482640e0041,18,0x7878cd611de23d05f78eb516b026ac60b091d0cf82cdc3478863001c00805420023⟩,
⟨91,0x1a9cd36e6883f00fd07403441420990380104060011,29,0xd6a0e2c2d9401101301e3601583608b4b167e330c5ab8e02000638707a78f4810c6003820800231018004801f8cd600402cdc3478f39⟩,
⟨91,0x6a734db9d00fc03a01a20a104c81c0082030,24,0x4760e281ee00860cdc226402d806b0eaa1a340018e1c1c6039247a78f48001c1040011880c0d1e00487950265⟩,
⟨178,0x34dd9fe07903c41de0ed054018408203a01800b0050020,17,0x51507b822843388dd21886310422c04530d1a3d347a50f471c923d3c7a4000e⟩,
⟨190,0xd3767f844010007883a01a00b805802a00c204101d00c0040011,20,0x1b9637806ec0cd507a612a805900a1108631cc639068d00063d3c7a4000e1e0c3358787868f⟩,
⟨245,0x6bdb5921f808003a0132041,10,0x6e58da8197a36b46d10b4e001c335859b868f⟩,
⟨260,0x1a6ece808801d00b005082640e0041,27,0x16c79e8f3701ea09e43aa80be1e6a156c1328f301e6217cc70e0f4f1e902cdc431800e00401040011880c0d1e004801f8f0f⟩,
⟨260,0xd3708801d00b005082640e0041,38,0x40981be096004e802b06c1167e3cf46618b571c040f4c79e03cb01f812a879c830c08fe3ccc082068d000638fc7248f4f1e9000381c10b3700401040011880c0d1e004801f8f0f⟩,
⟨269,0x34dd9d106c82640e0041,24,0x102606f82580f3c006e127c07e04aa0d823ce423f8f331c7e3d3c7a4000e00ac2cfc3478f3d16a0000c01f8023⟩,
⟨190,0xd3708801d00b004c82200e0041,41,0x738012435903608716032e0a983aa80be0060098479a855b1e523cc02f98f2a021a015879e8b3f16a02384082067c000638707a78f48166e218c0070a840820008c4060012007e2d60010068f⟩,
⟨260,0x69b73a022407403641600990380130082030,23,0x1ce062c80920e2c1b0479c80031c383d3c7a40863001c0080542041010181a3c00902611e523ca80118b50⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨273,0x33a022107402c014009904401c0082030,43,0xad42df0197054a04100180df71bec37d402b0d8d1e7a2d105a80f20133e23844d0099c0d1a19f00018e1c1e9e3d2059b8863001c202c54204101018004801f8e9c16b000803478f1a04c23ca47950023⟩,
⟨281,0xd3667401d00b805802a00e006102080c0040011,22,0x7880f0719aa31d865488990eaa0a1c33702790902201c3390f370d1a1a3c70e0e491e9e3d20431800e⟩,
⟨284,0x44a10007c83c41d0099,5,0xb4b19ac33347880b37⟩,
⟨91,0x1a6ece807e01d00b005082640e0041,41,0xd730e2c0f4c04704aa016402844218c7318e4016c79e80f519ac1a340018e1c1e9e3d20783811c0040218c0070f311e6a3cc079c811904c23ca4795055b0be600fc20800231018004859b868f⟩,
⟨178,0x34dd9d007903a01a00b004c82200e0041,51,0x243038b0090072035cc082002e07a6012c04704aa016402844218c7318e41a3433e00031c3839247a78f4810162a10783811c0040218c0070f351e603ce408c82611e523ca8208080c00242cdc3478ed51e22016c088855b0be6008c01f80be⟩,
⟨245,0x674043a0f207403441600990380104060029,39,0x1c046a08c58032402401c8038a020800b81e9804b011c12a834680031c3839247a78f4810162a10783811c0040218c0070f39023209847948f2a007e1040011880c00242cdc3478755⟩,
⟨245,0x69bb3a00f207402c013208803e01c0098041,48,0xe2e1b3062c8d41012435d839d87090cde0f202300c8f011a04100018e1c1c923d3c7a4080b15083a707600eac16b004700100863001c04641308f291e5410404060012166e1a3c07a80b21e1c016c08880be0ab617cc011803f⟩,
⟨91,0x34dd9d007e83c81d00b004c82200e0041,45,0xbb615b232145b28b6315dc02341c806c201e614a807a8e02113c000c70e0e301e9e3d20007080b15083a707600eac16b0008078d011904c23ca479504101018004859b868f1e1c016c088855b0be6008c01f80be⟩,
⟨91,0x1a6ece803c81d00b004c82200e0041,29,0x23b07140f70043066e1132016c035875501641a340018e1c1c6039247a78f48001c1040406068f0024156c2f9803f04c23ca47950023⟩,
⟨178,0xd3706d81f80f605c02c81500a10308104060020,14,0x2cf84600a5e16fc255066e07a62264346867c1c923d3c7a4000e⟩,
⟨91,0xd3767401d00b004c82200e0041,46,0x57c87b7142202001cc86c2130a0e400980a7f16cc02c86448df71bec016c08c811104c2156c79485f31e541a3433e00031c3838c07a78f48001c2cdc405841000462030009003f1d383b007560b5800401a3c78d00be⟩,
⟨245,0x4621fc0ee03f41e60d804c82200e0041,22,0x44b8aef15ee28444c28a7f16cc1a347a4000e101600480100e9c1d58238433e0a8400462cdc347889e⟩,
⟨273,0x88443a19807f83f41e40d805b028413e0990440184082029,22,0x38d80f31aec092c4c202921b5436345780a11130a0f0433e00031c603d3c7a4000e166e20303478c8f⟩,
⟨91,0x69b81d00b004c82200e0041,46,0x5db0ad916ca2d8c5770a7f022222843378043190a023407a8f0e198638081e988e1093e12a8086847f00b63c6877580be0d1a19f07248f4f1e90003859b880b15081040011880c002400fc74e0ec01d582d60010068f⟩,
⟨190,0x1fa0f207403601aa0c805802640e0041,21,0xa8618d431c86ec0b421b961a38405801200463b88783811c10c600387878cc31c042cdc3478020⟩,
⟨190,0xd3767441e40e805802640e0041,41,0x4050cde22845c70b0609b4363405f0f0f16b2330c0480e0207a6127c255010d08fe1a347248f4f1e902cdc431800e10162a1020800231018004801f8ea116b00080347891c1244247802d867c⟩,
⟨302,0xd36e68819009c0480184082030,12,0x1e7a021436603900260000c70e0f4f1e9000381308f29⟩,
⟨190,0x69b81e40e805802640e0041,55,0x32a445085a90770118029783dc095419b81e988990714024019103a4025c03e00820119006009842ad8f290be63ca805f068d000638707248f4f1e900e0859b880b15081040011880c002400fc74e0ec016b004700100863001c1a3c0fa891c1240247802d867c⟩,
⟨178,0x69bb3a00e805802640e0041,39,0x2d980590322025c041008c803004c2156c79485f31e54000c70e0f4f1e900e0859b841000462030009003f1d383b005ac0f1b02380080431800e0d1e07d448f005b0cf837d864480be⟩,
⟨91,0x34dc0e805802640e0041,22,0x25a8037093e1b3023f8f3301643cf46fd887b017c24780fa805b0cf8000c71f8f4f1e900038011803f⟩,
⟨178,0x1a6d07983a01b00990380104060029,29,0x4b5006e1b3048f01f51e7a03d46fd887b0cf8000c71f8f4f16b03bb078d811c0040218c1e984aa0d1a3d200070410004620303478012⟩,
⟨190,0x34dd9d105402701200610248104060008,22,0x155019604c20e3c07784b51e561040406068f095403f079e0f391e6600dc0018e3f1e9e3d20007047f⟩,
⟨245,0x69bb3a20a803f8184082020,7,0x1014337868d1c923d3c7a4000e⟩,
⟨248,0xd3767441d00be04c81c0082036,36,0x11a23842c90ca90b7219f04058a841d383b007560b581e1c330c70103d309541a3459b80200164043423f8f330afe016c45080f5007e1040011880c0d1e00487a4000e⟩,
⟨248,0xd3767441d00c804c81c008201d,34,0xfd0f3d043e03c436604ed091c03e030b03cd01de0e6405a868d1c6039247a78f48001c1040011880c0d1e00482bf805b095403f023f803f00063cf079c8f33⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨190,0x69bb3a20e806402640e0041,46,0x6b28d7310521c5c79e87390d98065005f009800960238130838f01f002400018e1c1c7e202c7958a841e0e0470010086307a61a341e584aa0820008c406068f002439247a78f48001c02c8086847f007e3ccc2bf805b⟩,
⟨178,0x34dd9d107402640e0041,47,0x2b645db0b6c16ca2bb853f8111190a0234470891e017c228407a80b21e1e3c386618e0207a612a8086847f1e661a3433e0f48166e202c542041000462030009003f1d383b007560b581e3604700100863001c1a3c2bf805b⟩,
⟨190,0x69b81d00c904c81c0082029,43,0x28bc63f898c16ca3320508899f167e247833e0b3710163a705ac0f1b023800804318e0207a61a345770390005c12a80258261000615fc02d8e491c383d3c7a4000e1e521040011880c0d1e004879500b2⟩,
⟨245,0x19a207e83a01b00c804c81c008201c,16,0x16cc02401c70b3710160048542002316b03c6c08e002010c600383478390⟩,
⟨248,0x1a9a06402400c2041,7,0x195c3670f391c383d3c7a4000e⟩,
⟨190,0x34dc0e804c81c0082029,38,0x67a0b701ae61c5807c0b5001ea02f85b603901c0400b81e9804b011c12a834680031c3839247a78f48082020300090f1b02380080431800e0d1e15fc02d82611e523ca80590023⟩,
⟨260,0xd4e69bb2ec0c805402400c204101d00c005001f,18,0x229823300be063c0c682aa0d9801580018e1c1e9e3d20007041010181a3c1308481⟩,
⟨260,0x34dc0e806402640e0041,53,0xc9f0b5216e829789200b7e19b850883d31132261c048038e1b442d386fd8f3d02080e2857703a4025c1a3433e0e491e9e3d2059b8863001c202c5420410004620300090e9c1d802d60010068f0afe016c2f98f311e603ca479500b20902120005f003f⟩,
⟨269,0x35edac9cd106601b00990440184082011,10,0x5770a110720261c0428da20cf8000c59b868f⟩,
⟨91,0x34dc0e804c81c008201c,42,0x39c00881a821d54517898c14222bb81c8038a000638707a78f4810c60038208080c0afe016c79c8481017c00fc6640b37021a2cfc48f01040cf8098479480231e623ca80590e9c16b000803478012⟩,
⟨91,0x1a6e07402640e0041,45,0xaf7142233d04c28d731c041edc0418b5902e602001cc83a400b62cfc48f01041e72120405f02611e523ca8059067c000638c07a78f48166e2a1020800231018004801f8e9c1d422d6078d811c0040218c007068f⟩,
⟨131,0x33440e806482640e0041,38,0x37d86fe13181e78508810d15dc09841c80f2900463a705ac087c1bfc3cec48f00f3000638c07a78f480e4a1c5c69f89b60cf833205a70b3700401a3c431800e1e7a3ce802d8012⟩,
⟨178,0x35939bacd186601b00b804e8264110087,8,0x1b441e784c383be14220ea45770b62⟩,
⟨131,0xe806482640e0041,53,0xe0e19e434ac6d50c8f120828b45850b0513da3c487870b5e1b282d5c5780af715f428445c0098516b202c80418d761a7e350447089b6123c19f0405880c00242a100118e9c1d422d607760f151e360470431800e19902d3879e8f3a00b62cdc010068f⟩,
⟨178,0x33a223108003c81d00de06c035c1a80c605b02a012c08e0440184082020,19,0xf08450845f1b5413684428451160c05f4346868f0cf8000c7210e491e9e3d2000705d7⟩,
⟨190,0x6b240fe061028013c082020,4,0x7f81cfc337880b⟩,
⟨260,0x69bc3f810007282f01000610280124082020,15,0x1ed01fb88990dd205583d003fc000639c07a78f48001c202c79e8f3a⟩,
⟨190,0xce883a013e09904a82200e0041,68,0xe5833c838488990cdc04106910bad1882308862b0d00114202f836a87391aec34e04f780b21b961a286478a7417002dfc04688e11e902cdc4058a840820008c4060012007e3a707600eac16b03c8078d811c10c637f879d800e169c1b3404189850cf82bdc57a0d9415e03c387888ecd1e1e2d5c57d0f3d1e74016c3478020⟩,
⟨269,0x11084001fe0f907903a01b00d706a031813e096,3,0x2c186d50b8c⟩,
⟨260,0x34de21d0fe04001b00d405e02581000610280124082020,8,0xd1437343dd810407f8202c79e8f3a⟩,
⟨190,0x67441d009c04c82540e0041,58,0x22f8112160a0e582bf8b89071e316439c82610e9e1b5415501040cde22840868922017c3c3c7870d9416ae2bc057b8afa0d1a000c71f8e491e9e3d2079584101018004801f8f1b0238218c6ff0f3b001c2d3879e8f3a0d9a020c02d898516b23a845ac00200d1e2a10011867c⟩,
⟨260,0xda86b273a210007903a01bc0d806a031815009603f8184082020,25,0x45209ec0f7022283e307c017141e1082b0bae117c6d40c9f09b422145830d940d1a1a3c7210e491e9e3d20007066f⟩,
⟨260,0xda86b273a210007903a01bc0d806302a012c07f0308124082020,11,0xfb83cf87a00ed41de8082066f1ce03d3c7a4000e⟩,
⟨273,0xfc83a01aa09904a01c008201e,40,0x15ce02a044c82aa0cdc092c1f706fe07401e7c3d00dcb0ed41a383bd00031ce03d3c7a40410004620300090dfe1e760038366808312f22d3879e8f3a00b619f074e0b5800402cdc3478f0f⟩,
⟨190,0x33a20e804e02640e0041,39,0x4346ca01111e1e33144508104170024884bc8a11017c26141e08b590cf83d2059b8a840820008c4060012007e3a707508b5800403d306ff0f3b001c2d3879e8f3a0d1e1b34041805b⟩,
⟨32,0x19a307402640e0041,28,0x2ac0ef844c83a901202d8805f0f2a00063d3c7a408631016203000900201508008c6ff0f3b001c2d3879e8f3a0d1e1b34041805b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨32,0x7402640e0041,27,0x1e801fe01560cdc226407a82aa010a098479480200d9a020c5a70f3d1e74016c0018f4f1e9000384058410004620303478012⟩,
⟨91,0x6b1f4dc0f305402400d00610248104022008,20,0x31401a82ad86ed0be61eb023f809d0554000c70e0e3f1ca63d3c7a4000e10161040406068f⟩,
⟨91,0x358fa6e07982a01200680308124082008,13,0x13a1e5417c8794826100b6000c71f8f4f1e900038406068f⟩,
⟨18,0x2640e0041,27,0xdc2bf046d0d98016c02b0f3c1e7a03e079d8dfb1b5235446f48de5107e008001f80230024218c34780031c7e3d3c7a4000e⟩,
⟨32,0x69b01d20c80548264090041,23,0x148047305bd165a1b283fd8df61bea306c48e868f0cf83d2000707f9100a3cf03670f3319d615ec3468012⟩,
⟨32,0x34d80e90640264090041,62,0x22104e8102404a83df8716133435ac69788271b1a36886e584db1bbc334470108991d303c4c0878a1a03a21b0c024826504c217542288037013a12a821d8481063c00807948f310be63ca82bd8f371e661a3433e00031c7e3d3c7a4000e07042cdc347886e0ff22014009083f1e5c1b3479e06ce⟩,
⟨35,0x6d401ea0710340110082024,9,0x432103c22646ed0e020d1e3d3c7a4000e⟩,
⟨63,0x6b274dd9d007a02a0140099044010405200c,36,0x9b803ec102840c1132142829285201b860f683348cd109b43c4c6d1076a11c23cc42f987ac19d419f07a78f48001c2cdc34787f90af21a344000805002412a807e0003⟩,
⟨91,0xd6484001ec0f40500264110041,13,0xe9c11d03c4c6ca0cd1164e19f059b868f0ff220004028012⟩,
⟨63,0x6b274dc0e90540264082029,47,0x81427388990bd226683cf04421a5e36506d108291b96136c6ef005b0fb600fc0118054009207d41250426006e027407e04aa0cf8000c71f8f4f1e9000381c10b370d1e20fc79705790d1a200040280121e9821c843f8dfb⟩,
⟨131,0xd3703dc1c20d70540264082028,19,0xe401cb0b200ce8148445084601b54327c3478e491e9e3d2000705790d1a0048795047f⟩,
⟨133,0xd64e7402000fd07b035c132041,22,0x5c683aa160e0e4478709220720334402d8b201c04003859b868f0ff23ca85968800100a00484c3867c⟩,
⟨144,0xd4ee7402000f606b826408201d,36,0x1e203bd466887e91bb41c5c40f0b8d0cb617dc1d5039f07223a007a78b370d1e1fe47a6087210fe37ec5968800100a180433980120ef222640428f48001c1da83d60f3d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<57 then (if page<28 then (if page<14 then (if page<7 then (if page<3 then (if page<1 then 0x9401240240047008c011402200420082010001f003d007600e801c0037006c00d401a0033006400c4018002f005c00b4016002b005400a40140027004c009401200220042007c00f001b0034006400c0017002c005400a00110020003c006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x12c025404a008901240244047808e011602280440087010c02100410081010001f403d807a00f201dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016802c805800ae015802a005300a40144028004f009c0134026004b else 0x1b8036c06d00d901b0035c06b00d501a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0017e02f405e00bb017402e405c00b7016a02d005980b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027404e009b0134026404c0097)) else (if page<5 then (if page<4 then 0x24c0494092012302440484090011f023c047408d811a0230045c08b011502280448088010e0218042c08501090210041c083010502060408080810001fe03f807e80fc01f603e807c80f701ec03d007980f201e203c007780ee01da03ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd else 0x2da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a18141027c04f409d0138026e04d809a8134026604c80988130025e04b4096012b025404a40940127) else (if page<6 then 0x36406c00d701ad035806ac0d501a8034e06940d201a3034406840d0019f033c06740cd819a0332066003c0197032c06540ca0193032206400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e else 0x3f207e00fb81f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a0073c0e701cd039607280e481c8038e07180e281c4038607040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3))) else (if page<10 then (if page<8 then 0x48208fc11f023d047808ec11d0239047008dc11a8234046608c81188230045e08b8116822c045608a811402250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c1028203040408040ff81fe03fa07f00fd81fa else (if page<9 then 0x51e0a38146828c05160a281448288050e0a18142828405060a08140827d04f809ec13c827804ee035013a827304e409c4138026f04dc09b0135826804ce0998132826304c40984130025f04bc097412e025b04b4096012b825504a80940127824e049a0930125824a049209201238246048a09101218242 else 0x5ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2016382c505860b0816082c0057e0af815e82bc05760ae815c02b7056a0ad015982b205620ac015782ad05580aac155009e05520aa015382a605480a8c15102a0053e0a7814e829b05340a6414c0297052c01f8046029505280a4c1490291)) else (if page<12 then (if page<11 then 0x6340c6418c0317062c0c50189831206220c40187830e061a0c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817002df05bc0b7416e02db05b40b6416c02d7 else 0x6b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a2834406860d081a08340067e0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b) else (if page<13 then 0x7400e7c1cf039d07380e6c048039a07320e601cb8396072a0e501c9039107200e3c1c7038c07160e281c48388070e0e181c2038207020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835d else 0x7dc0fb405903eb07d40fa41f403e707cc0f941f183e207c20f80021805507be0f781ee83dc07b00f5c1eb03d507a60f481e703cd07980f2c1e503c8078e0f181e283c407820f001df83be07780eec1dd03b907700edc1db03b507680ecc1d903b1075e0eb81d603ab07540ea41d403a507480e8c1d103a1)))) else (if page<21 then (if page<17 then (if page<15 then 0x86c10d421a0433086410c4218042f085c008c216842c085610a42140427084c109421204230842108020f841e083a107020d84190830105820a8414081e1038206840c081610242040139080e101820204030804100420003ff07fc0ff41fe03fb01d80fe81fc83f807ee0fd81fa03f307e40fc41f803ef else (if page<16 then 0x8f611e823c047708ec11d423a047308e411c4238046f08dc11b4236008308d211a0233846608ca1190231846208c2118022f845e08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c2250448088e11182228444088611082208440087e10f821e843c087410e421c0437 else 0x982130025f84be097a12f025d84ba097212e025b84b6096a12cc25904b1096012bc01f84ac0a4c12a825484a8094e129825284a40946128825084a0093e127424e049b0934126424c0497092c12482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c)) else (if page<19 then (if page<18 then 0xa12141c28305040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009dc13b427604eb09d413a427404e709cc139427204e309c4138426f84de09ba137026d04d909ae135826a84d309a200e426784ce099a133026584ca0992132026384c6098a131026184c2 else 0xaa415442a8054e0a9a152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7614e829c85380a6e14d829a85340a6614c4298003c0a5e14b8296852c0a5614a429405270a4a149029185210a40147c28e051b0a34146428c05170a2c145428a05130a241444287850e0a1a1430285850a) else (if page<20 then 0xb3016582ca85930b2416402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815a82b485680ace15982b285640ac615882b0055f0abc15742ae055b0ab415642ac05570aac15542aa0553 else 0xbbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e285c40b8617042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416802cf859e0b3a16702cd859a))) else (if page<24 then (if page<22 then 0xc4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030906100c1e1838306860c0c16182830486080c0e181830206030c0418042ff85fe0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017b82f685ec0bd617a82f485e80bce17942f205e30bc417842f005df else (if page<23 then 0xcdc19b4336066b0cd219a033386640cc6198833086600cbe197432d865a0cb2195801006520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a03138626 else 0xd621ac035786ae0d5a1ab035586aa0d521a9c35306a50d481a8c35106a10d401a7834e869c0d361a6834c86980d2e1a5834a86940d261a483488690001c1a3c347068d003a01f0042868c0d14067009f86880d0c1a1002d86820d021a0033f867e03a2023433e867c0cf419e433b86740ce60048338066f)) else (if page<26 then (if page<25 then 0xdf81be837c86f70dec1bd437a06f30de41bbc37706ed0dd61ba837486e80dcc1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586c90d901b1c36306c50d881b0c36106c10d801af835e86bc0d761ae835c86b70d6a1ad035986b2 else 0xe841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb439507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07180e2e1c5838a87140e221c40387870e0e1a1c30385870a0e121c2038387060e080b2438187020e001bfc37f06fd) else (if page<27 then 0xf141e243c407870f0c1e143c207830f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875b0eb41d643ac07570eac1d543a987510ea01d3c3a7074d0e981d2c3a487480e8c1d143a20743 else 0xf9c1f343e607cb0f941f243e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721edc3db07b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b))))) else (if page<42 then (if page<35 then (if page<31 then (if page<29 then 0x101c2030405880a101220204030805003820104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c7a807d21ea21f443e807cf else (if page<30 then 0x10a62144428084f016c2138426884c109421244240847108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44138826104a208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c409080f else 0x1136226844c8898112e225844a089211222240447888e111a2230445888a111222204438886110a22104418881110021fc43f087d10f821ec43d087810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2194432086310c42184430085f10bc216c42d085910b0215c42a8854)) else (if page<33 then (if page<32 then 0x11b8236c46d08d911b0235c46b08d511a8234c46888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c else 0x123e247848e891c1236246848c8918122e245848a891412262444488090f121c2434486090b121424244840907120c241448209031204240448008fe11fa23f047d88fa11f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd) else (if page<34 then 0x12ca25904b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d129625284a48948128c25144a18942128004f049f093d127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920 else 0x135e26b44d609ab012626a84d409a7134626884d0899f133c26744ce099b133426644cc0997132c26504c989921322263c4c7098c131626284c48988130e26184c28984130626084c0097f12fc25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b38966))) else (if page<38 then (if page<36 then 0x13e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b5136826cc4d909b1 else (if page<37 then 0x146428c45180a2f145c28b45160a2b145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a1600fe285450a0a13142428445080a0f141c28345060a0b016228285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f2 else 0x14ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34)) else (if page<40 then (if page<39 then 0x262adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a91151e2a385468a8c15162a285448a88150e2a145420a8315042a0453f8a7e14fa29f053d8a7a14f229e053b8a76 else 0x15f62be857c0af715ec2bd457a0af315e42bc45780aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8) else (if page<41 then 0x16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345858b0a16122c205838b0603982c145820b0316042c04580010d15fe2bf857e8afc else 0x16fe2df85be8b7c16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db05b58b6a16d22da05b38b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab011c16aa2d505a98b5216a22d405a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c)))) else (if page<49 then (if page<45 then (if page<43 then 0x17882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5da8bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171a2e2c5c50b89170e2e185c28b8417062e085c08b80 else (if page<44 then 0x181230206038c06180a30106018c0218022ffc5ff0bfd17f82fec5fd0bf917f02fdc5fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd217a22f405e78bce179a2f305e58bca17922f205e38bc5 else 0x189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a)) else (if page<47 then (if page<46 then 0x1918322c6450c891910321c6430c851908320c6410c81190031f863e8c7c18f631e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b else 0x199a33306658cca199233206638cc6198a330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196632c80e10cb1196032bc6570cad195832ac0898ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d) else (if page<48 then 0x1a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b06758cea19d233a06738ce6027633946720ce319c4338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce else 0x1aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d10))) else (if page<53 then (if page<51 then (if page<50 then 0x1b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b1036146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d51 else 0x1bae37586ea8dd41ba637486e80dcf1b9c37346e60dcb1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d95) else (if page<52 then 0x1c34386470c0e171c2c385470a0e131c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd8 else 0x1ce639c87380e6e1cda39b07358e6a1ccc39947320e631cc2398072f0e5d1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e421c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e341c6638c07168e281c4e38987128e241c4638887100e1f1c3c387470e0e1b)) else (if page<55 then (if page<54 then 0x1d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a087408e801cfa39f073d8e791cf039dc73b0e74 else 0x1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb9) else (if page<56 then 0x1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa else 0x3d3c7a70f4c1e963d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 19, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<3603) : wantedMask i=outRhs i := by
  by_cases hh28 : i<1792
  · by_cases hh14 : i<896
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
      · by_cases hh10 : i<640
        · by_cases hh8 : i<512
          · have h := outPg448 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hh9 : i<576
            · have h := outPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := outPg576 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
        · by_cases hh12 : i<768
          · by_cases hh11 : i<704
            · have h := outPg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
          · by_cases hh13 : i<832
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := outPg832 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases hh21 : i<1344
      · by_cases hh17 : i<1088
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
      · by_cases hh24 : i<1536
        · by_cases hh22 : i<1408
          · have h := outPg1344 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hh23 : i<1472
            · have h := outPg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := outPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
        · by_cases hh26 : i<1664
          · by_cases hh25 : i<1600
            · have h := outPg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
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
  · by_cases hh42 : i<2688
    · by_cases hh35 : i<2240
      · by_cases hh31 : i<1984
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
        · by_cases hh33 : i<2112
          · by_cases hh32 : i<2048
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := outPg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
          · by_cases hh34 : i<2176
            · have h := outPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := outPg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases hh38 : i<2432
        · by_cases hh36 : i<2304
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
    · by_cases hh49 : i<3136
      · by_cases hh45 : i<2880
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
            · have h := outPg3072 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
      · by_cases hh53 : i<3392
        · by_cases hh51 : i<3264
          · by_cases hh50 : i<3200
            · have h := outPg3136 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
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
        · by_cases hh55 : i<3520
          · by_cases hh54 : i<3456
            · have h := outPg3392 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<3920, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank82042) j)) : ∀ i<3603, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
