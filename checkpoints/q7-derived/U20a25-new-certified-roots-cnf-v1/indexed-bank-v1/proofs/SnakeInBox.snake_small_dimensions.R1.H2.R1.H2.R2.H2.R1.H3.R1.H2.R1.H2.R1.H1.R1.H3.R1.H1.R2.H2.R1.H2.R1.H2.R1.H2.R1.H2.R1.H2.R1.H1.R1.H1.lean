import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<57 then (if page<28 then (if page<14 then (if page<7 then (if page<3 then (if page<1 then (0x80802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a070432a701e0020701a70a0e0208050435bb10010707050301d60a0e02080106070301e007090b040401d709110a04410602048732b8231d143c0602049d2ebc03ee100f210719080401c027110721050201c0300f031e050236ef03211304091c0702318a018040200404318a0180411f1805032d02a530e62f1008396008042eea02d6166a4020060430e601802f141d10180702378a042507040330b63001804f090810031509025b32ff01b03008060a0106300a0331a2018008381728060301c30c0821040401c02018030402e9019d32917f0a07070907090301c0201906040336e31c031127041107022f32ff55018b100807320f090203c008241804033782082913040301c30419030531c001c0110f100f060336f21c25030503c520070c0403048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050337930b2d030336f22d0803041d060337820c2518040301d50a0c1a04042d33cf01a20d2505053793010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b05080b030201de020e020d050403050a0001dd0101018301015c01013d01010e0223030101c02018070510060101892d01b3019d32d2171f0f0306082104040e00,548) else (if page<2 then (0x1c03008030401892d01b534b50707060336f22d0b041805022d338b1c0309032d0f590704250c0331c001c106030501c003041910050301c0011f010f050301af141d07090f0602318a0180610304318a7b085e18050301c0011f030501c1061910010e0602019f1c44030334e8251f030303c51b0c030333ad01c31821040401c0201c030c050232d658280838201f0703378a09200b040301c02018030401c1021d1007050301e1180608040231881f1c0445572907080201b4712d31fd2b041e730803063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c0901019d020849040301c020100f040201e0100e010a0501019f210f21040401c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f03046e32e8102f100c060208010231c604172107018806033c01031c01030c010331b801e11e080408060103db32d410542018060234a6010601b433fb01b629120e1508080202d61601b119100f0603039b3a080715030507080133d42018018704023c0102328c08670303202002021c010234e8251c03140502300103101002020c0102380103180804050400,444) else (0x2d35ae45030433fb01b60141040401c038020401b72819030435b235040807050301c039020401f1070106040301c126140410050201b55b01f731f0018821060401b70a200304048731b801b70c1e050401b718020533b101be11030501c00f1217040302ff30f931019738050401c02f020401c12e020432f003f6301804045b33af01b707220f060432f004b7020504a80f0709040301e32d01f733991205070702048732ef0c38040337820c2c030336f60c14240414060132de78081f28081118080231884f350704311b2108130a0101b7291f030201c0201807040201c0380601120501318a01800858180a060201c00f020501c30c111f040301c02f100311050132880401830302400102080102041002015b31be0395130902010839090235a6172a04060e1007023796020f07050407050f090131936818405705022d2f33f1026319060433fe17020533d70180080707020f070301e0100b04040333ac10107512050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c30060231b80180402027050236e605300f040336eb2b11031c050233fa482a1d310837070334e8071120040301c0271803035b019d329b7c040431f12a562611050301892d01b3019d3397050501b5019d32df38030e060301c12611030402e8019e3291060476060a07180c050c00,514))) else (if page<5 then (if page<4 then (0x332b0c0227050101b5019d32b9271632060231b801800838040331b80180020531a25d2337092f060231b8018037030401b532c91018040331a70191430c040334e8070a0304018732ff01ee02080720070231b801804017040301b72808180402029059019d31e170030c21070f110b0234970807110f050201c11e020401ef1a0807120e060201da071f19040332c7600187030401c01f0811040330fc019008292f08060333d97345030502e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df12080624070101b7390f030201c030080704023003060604022c040802052206012d33f901df120e050301c01f19030430fc019008580807032108014001022d33d901f0080724060232a96e0c0904020801020420020136da281904060e1f0701028f4331df4f121706022eea02d6166a4719060331e643040c0d100602019d319101800189070b051b080136e313090314050301bb140c240402000636eb3c0204038c0c350c0310060234d432091407050236da250335040303ad0403082d050301c708111c03180601028e019d31a90180181f58070233db01d71c0507050332ff55018b0e0a01060703130e172216170c0530090201e0130c032d050201b718082804022e2d33af01be061427070201f932ef0921040301c10e12030331dd0192200a1e0502019d31a93f20019917060201b532f4087e49050333fb420273301806035b33f93801c0071014050800,538) else (0x5b33af018003031b3d41030202b35a02043d380952040136da180409035006015b33af018003045b01062e2d33d7583e050335ba58281604032e2d34af030534c2010633e7483806064f060136da15020436e303090318050236e6090310040336e31309030848060133d1601003090645070134aa0401830128050236da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f0602018934a664370705060302e8338e1040200910070436da1c09030436e31804030c44060101e0100807040201e0100e01420501029e4902018c09100f070301e010080703410601101002021801030c0c04090403080802021c01030c0103040440030136e3080403213f0601029134a90c041c30060201f931b801804f083c06012d32900a1e37213b0701019d31a90180401f080735080132d41818271107114020330a0131b87a060859050201f932b8372a32050102b2150901070a06060311060f0901510f022e32d650121e37200b31090136f2101904062d0601018733cd64180f2101021d09022fc402fc02053192740c2f180503030c0c150719060231f3206711040231f32070082b050101805b150c030917070236e6240c14040236da301d0328050133d7330b1a060e060232b8332b0c0227050700,511)) else (if page<6 then (0x32dc018040201018060132d301a70a0e0a0730070201895b33c9041a60031c090f290b0301f730df01c02018050301c02117030332f004aa0d0709070602080f200948183906110901318a01804020190503318a0180570a180b06022d33af01bb250405339e49018622040501c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b90739030401b70a38030401c020190605050201b2101707110e0203080201c038020501e0180703020c060102d6186027084018070232de68372808110817080232dc01c00f21040302e9019d32a9580f110604019d5a30e701c0160505019d31c101af12150a10070336d70f091f1a0f0f070232dc01c0160a10010e0908010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e6010701c02011030435ad1c7f0908012f010e050a0201c0201f030401c030020501e0100f03020408070031c204052801c305012d33af423e0193050102e30f0e100b070602018901b80811060b0608010608210c031009020423050602eb010702e7010702e3010702df010702d720100804040a160a060a0503060101820a012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c131c050235a9083851040335d540450c0f5c060101b732f3612601115b070132d47010370953050700,557) else (0x1c0201c030908060102e9019d3291430c370a0c0411030b0101c020100f03020c070001ca31fc10080187050101800101328c01041008474004012020020110010330010220200202100102380810030140020e0301380802014002060904004431b718370960060101f81731fa181012250950090132dc78081f28050233ef0f1018040232ff018f020433fe100711040202bd32a558286707020f080233fe01065b33b601a017040533bf01f902062c5b32ff01e00e02080741090101e30d0807033e06015a33cf06020198050501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060101f932b83729040231b80180370c1d30060136d70f0a0f08071928080101e1170106051b06022f96028c3711201807093017180b0201b5019d31e17e38030e0702019d31a9724e2e0a06032d33f9020632c701c03008040301c031020434b37e3a01070721070101c03807031e0501019d1730be5401981003150d320a0301c001300e040336a14f29070509060301c030020501c12f0205019f0e2c030503018027110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a767073108190601318a0180370c14210602028f32a240041d1706022eea02d6166a1f411018080900,500)))) else (if page<10 then (if page<8 then (0x1f00f0438040110010202200201081802014001022001022010020202100201019d5b30e6018040010608070a170a0c0108080201201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e010938070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e300e010918060135ad4737120d23071701110e0b000180010110104003010180010320023e030131b8018040202b05012d2fa502bb24110c0c7324090140010210010204200201318a6120105e0913070140010220010204100201202002023010040301240c0f0312050301c020100c030501400103019d3382152904032002020d040033fd60130903410601027e6010020d0603018060100c04045b32fb01804f0c1b06030909022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0236da0c41030436da113c030436eb2b11030436eb300c030918060130e6018040071910140701048931e1045c4105032d30db1f1c04019c210c0802019f1c41030401c01b21030433ad01bb251c0309080c0800,446) else (if page<9 then (0x2e9019d32ec2b03050301b70930010e050231b7018f0203100103019d3397020432910186020431d8724d0908050232e9018801211d1356070302eb019c329a460f310718080136d830020636f018110e010915070101f107010605050201f00807030213060132ef400202338f20100301019d319101800a3660060201b5328d0180184b1c03043a09022d01f730f001e01f09092f08026e31c068582010060233fe210f1804030102d031d908018f2711070336d73f07040607090f080130df03d10408070c0c070131c0019f241d17050233af01032008020230e36e01986a040a106850090332ee01a719210403019d5a30e7019f21161a0708090101bb14111f090311070031d7180a0e1901a0060131ef40020231d92020019104015b01f731d7292017060232af010331f92008030231d3250b151b040189070131e601025b31b90180030131ad4079030130c001af141d280502318a1c03110c03090418780a012eea01d6019619312801770801329908137604012020306104012f8902c04056040231d940464b040101e01f0302043806013299085e2b0401180a5e030201c03f03020418060101c0102f0304020a0608100a0131c320200185040231f920018303033299087b020c050131d940020331f9200189030231db40026f040201c0201f05040301c03f02051a061903020408070102bb01cb5a2eed02a83107222f03113004100e00018001016020400f0400,534) else (0x34e04d01881309050436e30106039c0106039518040311050235af01a4020536e3130903080930070136e4010534d4010503a1010503963704030336e3390314040236e33903011305020395350304021206020390281409040436e30106039c3804060e050202e9019d2eea03f33307020f0203100b01028e34cc1c07162b060231a769772010050201c12e0907040201c0200117040401e0010e09010605070101c020180703021407000180010109100f2019092650080102eb2fda02e80202523709084f0a0102ec0189020303ec0920030202ec0199020333ab226d030303e7021c1040050120010310023e030120010310043c03012c5b32ff01d7090e020f080203ec2902032001031001032d3281019a1f142d10300f080a02020638030134b1612f081137060132c502e97c1020100602338a48780f30050133ae4f020318374003023010020233ae06126e040301f8329118214d050333fb010432914f370303019d3390020432a967070904022e338a4537040520070132c502e802020189050531bd02e8047a0e01090830090235a30e010325190602018601b42fc102a1220e0f580804018601b42fc143160801a6120830070811470b061f110110021e030110041c0301049d31c2200121018d0602049d31e201211d70060233c62020504818110700,490))) else (if page<12 then (if page<11 then (0x2043d4304015b5932d6423e3e42070101f80703023c050101b533ae18102629060232c6681810301f31070102e9019d32b9271009030c08290a0133812858030233cd10020332a008110751050202d331de1a2f091947070232a7383128040132a2010331df5d23030133ae181067040231cf102740040233c511081f310f060233d6084f0709190601319043250b370e083f030608180c01339f3848104f081807021731fa28085f0811070131c94019076910060132a237202009050130da01c818011e090305300902019d319101a8183f0908100809013288047c030232a2010431df7a02041805000180010103f06002010840020104a8280201380820030104c0010201c0380701900402018001034001030810100301319001c03f090810090701400102200102020802013808020201c03e01050c0187060338010318010302060217040036e1180601113006014331c70180403806060702018040380601051c070101804038071105020180403e0305018078020601c0380601050c10070134e8072218070316070031d21603071007080a0802041c02720401600101084002012801012401011e01013c0415030001872d0187019e2d5b2fce01af490722730c0136da1c09031130140700,465) else (0x40c020233fe17020433e620183811060a0730090103851920172117111001072f0b0101e0130507052b060101801f28030132933737210401329118020333ae0612030333b80e6f0302082002013488181030602a0602021e020101b5019d31914c020a07091805034741170e0110010231b801b70c1d0f050232ff01c00203348738020335bc03072a0710060132ef01031040020208380202202008030132e901e0031c1130060201c10e08210402338f180191030336ff01160a17050202be2e32cb437a16060235aa081801a0110503019d3191018022021c3f0908100a0232f004b7020434a80709200199050436ef380709040201c0330507040101ff050c0110050232ae019867070a0b060702081801c00303200206030135af019b09172405020180403f1113050240010320040419040002d22eff0297091f1101900701328f0103202001890301328a01022d31df020231ff010331bc23020231ae01c03f090810080702329c02040180040131cb407f030131f92010030233ad1019030333bd08110779050130b801c01739700501308a01c02018031606022f9602c31120180709016f090133d601030233e609181810126e080101b231b908514805025a34a0232648050132a20103233d43180400,470)) else (if page<13 then (0x3e0101200103040838030101e01f030608330601200103041030030101cd31d00a1f3e582407014001020420020133cd7c010b08301f07011e0101018040013e0a07130701101002013c01021c040201021d0200328601022d31db018003012ef102d92018077d060103980105038d3c031110050133b201024332d9020231ff019d020233c21b02710402019d172ffa01c03f09081060220a02200c020e021c06000180010133c638020232fb01af110709011717031e170b02329118221558050133a757020333c6380203329029020432a910271048050132ed0851480402592f32df592747060132f62068100741060134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140050108023e030108043c03015b34af3e01053b06012538110f3805010180601f060b37060101b01107131e07211722090201af2b0e172117111136090132c401803728040225381117040225381105120502348101042f33d4019a030308100202018832ec2a021c100838100f0a0234c2018007030d30190700,428) else (0x1e01f03021305025b02d0309701e01f0909062909012fa002b10e0a0a0601030e100e1208062720100230e302ec018910031d2107010180400b34031e0601019d319101801828441c070130fa018028183f061b0701318a018708022f20060232ae01853b3f0905020180403f03020406020180403f060318060134eb3f080801b00503018041023c0a0502018040013e0505170701019d319101800a3650060233a1104019200f31070232dc01802f18040330e601804304190502019d31910180404205030180403f030e050235af3c400305019d31910180053b0505019e319001800a363f060435af3c4f30040435af3c5f20040402a532860408400f0907030180403f05040401807f020602a601cf30030204060301ff0603080402019d3191018040490503319001c03f0a071006010180403f0504090f0701019d319101804044040c0c080102eb33ec3f1804020180403f1404092007000180010135d81e384704031e024003013c0101020838030120010302103003012001023e0220030101fe01090522111f07011c0101400103020818030101e801ff0c271d05020210020208081003010180403f090b040a07013e01021e0202010180601f09090629011f090032b201021732850180030130c001cf111f05040169080134b1100f1e04000180010133cd7c010b084f060134e801031c04401d0400,509))))) else (if page<21 then (if page<17 then (if page<15 then (0x1401010e010108040321019b05023c0425030036da0c09030436e3010603a40106039d0804032105022d3298029c040181131120080134db01840924031d060136d703110403101918080136fe041904060e0601039931ae01c0300f09010a0c41020a0c0131c2027701051c1d11080301b70a300707050234c90f053408010605080101c030080703022407000180010132b801037131b1086f040132b801034331df020333ae2837030232c02f0202102802024003151803072607022540020132b80103329c020457040232860c020332a201040204084f0402202020030102b13f0908701f06014004020202021c030140100202040c02020808100301480a02044720110f21090003f031bf3c1828050202e9019d32911810186007015a2d32bb01800f08381128090231ad01f0030c090830301f03060b025f30700504030180601f03020406020180601f030401806f100603380601018701cb30c030018f21100f0901071f0902360f0133ac110f0849011e0c35090133e960220e04020180601f03020c06025b32e7018060010225070303d931b71b027c1f0907030180601f03050180631c030605030180601f05040401807f03020408060235ad021c7f09010707020180601f03090530070135901b021c7f0908012f090133e9600f100905030180601f03060b060230f001e01f0909022d200800,507) else (if page<16 then (0x33b4010532970c02040180050133bb010332cf4002030709200302338407090f290f69070131c401c3350a1e050231c401f1070c1c0502338418161a0f096007013488010434aa073119215f060133c6225e0301020703023c05010e206003020903021c20050132f7160a2f0f5819070131d84079030232fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c51080201f832a9214718050102b310271a0f09014706120a0130c702b30130070184060233b80104329b0e7203023384101a2563050230d15f0e20019619090126090f0809470b0e100133977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a20650402339801047132a97a030333c6010532a96e0c02042806000180010103f0500201100102080102024002010207051c2105012020020101fe0118092017060108040c03014001021001023008020202080201300e020238010302083604440436070308060227040036e1050a1806230601038f080601212006010180350b35040501110801018040380601050c070132c6019030300807032608000180010150010118250200,433) else (0x33fe010331d9018702030134a93057040335b1010434a90186010840050108023e030133a767070a2705012d35b8020301e334de02033486010333d7018702030101b5019c31e0105027070335b10104039309020308200202021e0202041c020234a9018609051b2006015b3385410f580502180709010e38500702018833d5027e29081807010810020101c11e020f0f0501020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d32c1352a040233de4f020330100202019d32e00204039b010432914f37030303cb010433de4f0709080501029033cd07021048111628190a022f32fc0801a811050233a70191020301b6338d18682905032d33f901df0304339f3801a7030435b129020433d7018027030401c01f1207070501100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040133ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010233c002040180280500,408))) else (if page<19 then (if page<18 then (0x339001024332d102024332cf01800301019d3390040f0401338a01044532c70878082e0600018001010c0440030110010304083803010420200301400102041002010e010132c901800903013c0102301002020c040201022d020032d001022d32a5020245328f0180030101f00c030938050101f00c0321200501019d32900401830e0501019d339002080b050131fb430c3a070406013490010201cb3285700302338f081863040234b20103019d339702033381010303da010303d7010303d2010303cf010303cb010332910180060c040271329b018003032e338a7c04080502040305022c05000201032001023801f80708190101ae070102b708081120018f06010180010102203f6f040102bf060111062a056808015b31aa018501c00f11170206125e0b012e2d34b103032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d80840290400,383) else (0x18858338e10401150070130bf02af20090f2022160802339c201008490f410701339f1d1040110f09070201f00f03020438060101f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d0109060301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d091803080235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d0701308902ea7c010e28060231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e091906060231c07808430419060131ff01f00f0918030617080131fc01f80e0a102077070201811e213f0402319001a818013e050201ff030607110f060201b532f20c580847060302bc32ee0818214f280811090101f730e1019f0838110f092e0902019501f0010d0109181608022d01b3019d30e101f00f091801150a0b0135ad0201bb030605020180403f03020406020180403f060308060135ad023c030435aa0818217f0503018041023c0a07300700018001010e0240030102083803011001030220020208182003013001023e021003010c010101fe01260208180602400103020808030101fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070135ad023c7f0908012f0800,536)) else (if page<20 then (0x2b803152a170712070201b718260a21050331f202bf0a30010707130f090201c038072808050201c038072e020502319802b8112a070e06047501af1131060806040e2a07050207210151090102f33b010701090601090f2714160d01010d1e130505070a10090305040105020a060109560a020a01c035030601071019470a0b0171329b7b0504017130c701f5030c0c105c04360a00018001014201014001010a010108010103d3040333040001804f20090601053208000180010133c4185f03012ee902e73f180907120702021618380a56060133ac4f020233c4010333ae010431b718370302202030030233c6010418181f030233c6221540040110043c030131b7184d030233de1f162a040102d231da350505174827080110200202021e200301731702017a01024a01033392023b0303019d32b3022b040333de0104019d32c11f03031030020233c64d1a1004014004020202020c0301019d3291020431fb186e03023291183737040235b208484e200502329367020333c6184f0303019d32e0020432ca300709040140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3023c050302bd019d31d00818210a0186080131f3120e78300500,459) else (0x1b4019e31d00818395f080709013381067a0302019d309101c049071060070231e040203b0214063a080001800101019d32910a7d04013c0101329b0e670804010439020032c401800f10021f30070131b8018008391f38060003af010238080180030140010308047c030140100202040c700301041c6003010810300301202050162405010820020210102003013e0208030101fe01110d0a19060201fe0118090f1107070135a4020b013604060133c61708500402080237030004b1010133b60102338801024332c902024332c70202019d329b020232850102338705018003017132c3040878050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b016f0601338b120e180a69060131a501b13708040332f91b1e0a071063070101c335060121050201c0380601051c0602019d309b01b706381b0603318801c03818040301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e310306111001200406028011270a070703106009013f0a0707030603070e520a0101c03b030130050201c0380601052b060243308402801206090117060c270b024201b60711111f01111f090201c03f110502180602019d31e9101a150504101a070e101251360800,478)))) else (if page<24 then (if page<22 then (0x31df1020090813114c0801019d30a901c02e1109060301c03f07030707030618090201b40101f62ecf02df290711480901019d31d1182e0a07091801470a011f2009082a050240200b460401019d2fd502023801c00304211e020711263a0f0132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b07010565021440050001800101040c300301019d329b096c0402023e023f040001fe010c0530050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612113e0800018001015a329104104005013801013c043d030035af7c06030401fc0303060830060101fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc0309191f050101fc0311130419060130fa018523183f053c0700339501014332bc020101800101202066030131d9401056040140010101fe01090833050102bb31da018025040101fc0309182105012001016a0214050401040101023b020031c2102901860401338901022d33870180030101807c03030301807e012120050131fb18401f0f3a0600,489) else (if page<23 then (0x41c020202e933c6102704031010020232f330660520050132ed0206510f39060218070a0e290f0603251801e006081103060103340a05311f0f0101fc03030618050201fc030908101b060101ff0c0c0a1a0501318a0180083817050134cc0319030301ff110b0c140501019e31b808681008400f080101ff0903150f0c06012e31aa02ec071008093f080201b5019d31a901802d32060231b80180400f0805013383212f510741060033ac0102338301022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03016426019a1f2009060301c03f020601df20030204050301c03f060308700601038b272303023c0e020232fd400803022f309b642601a910310769090101c03f03020405030c0c091b070218070201c03f030e040302a43f0205019d309101c0013e05055d01c0112e0905042f30ff01c044040501c03f05030501ff030204040402a43f070208050302b1010631ac01c03f0a040426019a3f0703071007023001c00f09180f11010f090201fd3f0502110960070132f1401f5e040102a43f070a17050233cb01032f6f32af0303019d5a31d608040202a53e05020a100759080107111017072906022f9f02b13f09270502022028030333bd01042e338f0818040207029d0738071a060330f301f94602180f51070133ae181008500501221d030e100109084e400a00,504) else (0x1f807020412060103020c060132b601e0031c0405018a308d02d031100f03063c090201e0100f030204480700018001011001020820020104a018020108010202100201602002021010080301100e02022d328402a708064257070318010308060247040001800101100102080102042002010f0c041104012001020801020410020110100202100c02021808020208040445040044019c100f03061c100f090a01018060100c030306070132d101805b0c0a120544080035e1010101b7010102920f03019404010180010101a80e0a10030c206808011810010e200464070101f931d003071f3e0602181028071058060102b60906043e050202ad01090e01261b070202ab020801060901030e150b10550d0102aa1701382648060102080808010707122f09020e0a07270a0721070233c90a0254071106020a070901031a0a071809036801c90f091001070a0c0a08170c0331de220719100f06030e1a0f031d1006041a08160a10050502c1183008070809070267160801980e0a08082116080908470e0131d0430e01c0102106082101460b014501015b34b60864023e060102023c030102bd019e32a810081f0602020e0202040c300301292f020132ad18039a4b200502021e20410400,462))) else (if page<26 then (if page<25 then (0x1f00e014b04000180010132dc50301f28050132f5010431d90801870302019d31d9503f040233fe010332f50187020335b1010820040132ef31022411271117080133d413483f040233d4130186030334e801045b34e60204348e010434da3037070110060101e301f6329019500f060133e9630c19030c06012f03d731b5313f050202e702018c030302ec0189020303e7020c030303ec0920030202ec0199020303e7021c030332c503e8021b04031010020220181f160a05021001030808080301019f32b827210705012001031002060301200103100404030101805d0a090f0501490800018934a8080801a1050132f620019103015b3587020233d2010233a701022f33a50180030132f91b216f040135c1010332f41002032f34b0084004023384211f61040131c601b31b270960060132f91b3203021b10225e04013394010332f4200203091740030233a1063c1e0402338e410751040131a50401d10b10123e070231dc01e107031e400601338704102b040301b530bd02d8082722060201b530bd02b71809011d1121013f0b0101f80105020703021c050101b530bd0387180a27180701100f0908071111270612480b00,439) else (0xe0220030110010302081803011e02100301020808030110100202020e024f040004b1010133f8010233cf01022d33cd0180030131f801072d31cd01e0100e0a060301e0100f030501f00e01050438060202a6100e0a0705042810090202af100f093503400701018633a320080711080722090201e0100e014602394e08001c01030c0401800301200878030108384003010c0420030110010304081803011010020234e801031c0410030133cd019f030d04015b34e604070905012001030408080301101004030101e0031c03060906022001031002024d04001802e70201b104011802ec01ae030133fa010233d101022d33cf0180030132ad1802e50838050232ad1802e5103075060102b5100f0918100c44080102c1100c020141060201e0100c03033e060202c408080807053c070201f00c03030638060201f1030c15080403050c30400b013201ae0b140310092002080a0201b501c8081107092f21013b0a0132ad1803e8023005011803ec02021803866603022d30b502e61f09170a18180d2e0b011802ec019a03021b04050f09170d0f31140a012d33ba100183040233fa027e03022c33a327384b024c07000180010110010101f00c034b0400,449)) else (if page<27 then (0x5b33ee103104025b349f020318073103032d104103011c0101180741370a05011e020803010457020001e333cf01a20301349c01022d33f101800301028f33d2792604015a2d33cf6b040706015b34ea040356050001800101082002011e0101101002012eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c01020404020102550200349e01022d33f502022d33f30180030134ef01025b33e64903035b349f103e060501359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e040235c601035b34ed020333d710473f040331c202c419212d050303a30104039b010403970104039301041c02621804030c020a030333e701800604025406000180010102800948030201f010093f093f0601100818030133a30467030202ec0189020331d501e0100f41170603038666091010050104a00e020102020c0301046810010e160a51080001f00f0302041806010180601f03020406020180601f060308500700101001804f0400,379) else (0x2b00f0907090f19101909025b33ca27120c18071208025b319702c81f3805035b33d6020602d131e0280f29050301a001901f090f19100f0a090201b430bf02bf21074106031f050507160a100f0901270b0134b1130617210f0b26080118039a4d021d050135ab0d12090803111c241c0a0130e3018601e003250830261a090134f0010334c2010333e76d13030132eb0e32510402319902be29380a17060233de096e02106006000180010104041803012d01cb30c001bf041d100f090126025f0d00018001011802ec018d10040131a101fc0318295b060234cc0103041c0403012002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee020132f5010143329c020131d92020460401329c0241030131d940020331f920083e040131d940103604012f8902e120100f09012c080120010118010131cf102716040101fe010908130501040101025b0200359d01012d359b0201349501032f349301800302319802e008180811171011065a0b000180010138185003015b01f732b8030302d030ff60030333a7010401862f01b331f2303708070134ec04020101b533a5670701590600028e01cb31e828195058070034f20101018001015a010101892e34831047050233d7100c3b42570600,474)))))) else (if page<42 then (if page<35 then (if page<31 then (if page<29 then (0x3930c0264040031c2019802010180010102bd019d31d33e18103707013019180302082f020102021c03012801021f0102020e0202040c1061040034c001023497010233e901025b33e70202338f010233cf18020234af010333d41302025b34dd120180040179010101e01f030204087007011802e702316c050102e7021c1008690601381849030132ed083803035832f611101719060232ed0830091848060101e01f03020438060201e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c08020196019a0e1104050b07040196019a0e11090803070446019a1f090902131a40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b2d013f090101e01f0306083306020603040a07090404181b0a0231e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d0801019d31d008510f050201e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a012708092f040201e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a0103110b033e03112c08011f0302043807030e08020e110d0430010e030204280b0133e71f020307020f19073a06020711070c050711181927600b00,507) else (if page<30 then (0x5a33d7074004025c31d701f00e061c200739090131bb02e50927103021070135ba60020201e333ce1059040235bb3120030102be339c27090f0918070101e3329f01f00f180a17070133cf087e030234b10977030233d70a0272040234ce0f314f027006000180010102040c0301020e026f04000180010104020e0301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b208480302019d31d93003032e01e033ac0304018733cf0803040328203f0401329f01b008280e2928070131d908483609050132fa2b57030234a90828071040080701100404690400018001010c01010801020e020803010e010206026703002d34bd02022d34bb020233e3018066030001800101081002010e01010c040803010c0102040402010265020034e801022d34bf02022d34bd0180030135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd027e030233ce204033040235b1010303970c02640400,380) else (0x2f5204012040201d601c70f0a100f0a08027d0a0035af01022d35ad0180030133af01fc0d261140060133af01fc0d124421060132ad18039a4e027c060003840102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20467b060018039a52030101fc03020301fe014140040103852d133f040102f52040177a050001807702000180010104020675040035ad010134ff010134d6010101e301025b34d4020133fc0101018001012f34bb027104012f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b10940377205000180010131bc4a020135ad027b10040131a802a50302050e640f080102020c030102bf338b110f18180a1402710a00358a010234e101022f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a908018003015b34ba79030134af020a0274050131c2206903015a33d7072059050135c1010333ce1002035d31f102be094039700700,400))) else (if page<33 then (if page<32 then (0x1e11707050c05022eea6c6a018f10303007032f9f02e10f11040401c81116030501c812150a1f0503018d01c003130a07021608032f9f02e1200305019f22020601af121f030530c001c0031d0405018d0401cb040d050502d40107029101070289010701f116020602e10f0207019d30c101c0030c070a070501e13f09081005040a01c020030d0f06031f110f11110e06030401dc010f0405019d30c10401d20a040c040b090301b709013e080503029f3807050418080509090212200601060b060302b61e1221040402b6102e03052d34b9220f0707130808037501eb0302080709070803060b020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0031c2010103ab010103a7010103a30101039f0101039b0101039701010612203b040133c70106028d31ba07111020320701328c0226030107212f030231c94008030202ee071a280403338627040607072307013f0908101a050131ba3f18180b050101c020100f09050101c020100f040201c02018030301c030020401e0100807030501019d1731d22718180902018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c5018601e0031c090830227e0a000180010118039a4d030201ff413b027d0500,474) else (0x1c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1020702b7070a040c010e070301b70a040c040b06030401dc040c010608070302b70722030431de0198111804041302ab0a0711050401895a319702bf190505328101072d2f2d31ff040731a701e0020602be0a100807050331a701e007090b050431a701e0020731ff01d010100803060401e0100902044106020291040c010e050431a701e0020702be0a100b04033e070201990711100f1130070201b0070a0709010e0f1109037501af020f31050401c0032e0e04030f01a0074204040191071138040407050c101e0a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b1010701b60a2e02080721070230b801c0172804030199070729111f06035b32af019f59040402ac071a38040401b70a020501c0013703040703021c040603020c101e050533ca04180b021a1a070401cf0107019f1a20030502d91e021804045b32af01b72a1707060301c03801061105026701d50209100e190910090302ce062307090e0101870800,443)) else (if page<34 then (0x1b7093f0315050201f00807030213060201c106020530c001c30419040401c3040f0a1005036001900f09073106056001900f091820030d0803190f20030434a60b0110270505300f07030501e7040311040404060e030407090f19040534a30e011027050602d40107019d31d40c0907111607060a072003040a07090f0902019f1e2a030501c0200717040401a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d10030c060202b7071118300503329001042801030819010e0f21060331cf030e1008021e011e090301af121f17040302ac2237030402d9082010040408160a07090504520f0181020199030106031c0201091202020e0807130312200703040b1d100106080a070112080f092202030909090138010220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e020803011f031d0a0711060301c02007170111060201af1819100f0503200b050703050307080110030617210504019f1031030501c020020501af121f030501af181910040401102908070906041c140c0309040f07030c140c100309030505090102b30806015e05023e0102202002021e0201870300,465) else (0x5b02d12f9f02c048050331de01090738050302c910111e040333b511020301a701092e020f060302c910210e04032d32fb01c038040431de011031071006026001980711103806030185019f071c360503019f2435030330b8019f19172905030722070f1a0503019708043d040402a507113004040a1008071105041c0c110c180503019f301217040301b007490304019801a61a03051001b0102f040402b30141030502c9010602bd38020502cd010601a61a2803050a1f110807090712080130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e270108182106020711010f1a07051c08024902b7022d0e13060201c0200f0f01090602060204111f030f070101d0091e021f050307070a1f121e06030185019f0752040401c02018030401e10e0907050d060102be011903042d2f2d31ff01d709100f080301e010090604030401ec0405030338070201d70910030501e007090f0335060201e01906053305021e120e072905020705030a0f020d191f090202aa0e3a081e05025b32f901b7390f050301b709310e040301c00137030431de11181904045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09150a01870800,464)))) else (if page<38 then (if page<36 then (0x10100202180103080802021e01030e0103060240030101e0100807053d060133e820020234b11a17030201895a33d70f19073a07010711030d080304113109010711070a0818060202a40b071e1230060101cf10190601052b070102b00f09030d08071929090102af0509012117280701319902d8080720050202a7080601211d060208070d0b04110603018801b629020f050331d8070109100f0f020f09024f01b0220e12050302b8081021090e060201a80705020a020e2808032108071904035b01b3019d31d10f102011080301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020534b11c020b040531f302b30b0a100b0411080402d231df1a08070f0208080301c107073b04040a10080712070707027c01b709012f0a0507022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba050901182906022d32f901df030501af3002050a1008071907031f080101c0300807051d060102ba15090111271807010c10030503042c160801040d110e040302be0121030402be0a1807040301e00712060403110c07080430060202b83008072105022d32af01c00f020f1f0702029e1e0a0e121e1201870800,478) else (if page<37 then (0x1c020100807018906000198071a080741060101cf14100c040301e0100807033e060101e010080705050201e0100f030401e018020501f0080703023c0601061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403018801b60a310404019f2912070721060101c03807031e050101c0300807040301d908010605050201c0300f030401f0080703021c060131ad01d00a0e09180601432ecf02b611091e021f080230a701b00752040330b80106028f432fdf01c00405432ecf02b61a2018060332b101c02117040302c9102f09071106015b32af019f241d1f060302c9102f030d050334ff0d1241040401c03807030e05012e309902b13311070510080201c0201f030401e0180703020c060101d70910030501e007090f03350602018d01c00f070a1f060202801116111805022fd84202a303050837070401a821161a0403308d02e1200304018d01c0160305018d019f280f0a100603019101ac142803050f070201c3041910030c06020283111e0f0109050908010801d80808080a050336080a01019f1031030501c020020501c31d1003040401af2d040c0f060301c1021d13040401c1022d030530f92d031d030d030c08030401dc040c040b0306080101c020100f040319071007050305070201c0201f030401c030020501e0100f03042c0b05030c05040c141c03090303020401880a0001e0070c08044201870700,530) else (0x2001020210020120200202201e0202319601f0080718050230100202300e02030101c020100e01018f060001b001e0100f040401b001e01e030501e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602b6010602af30020502b80a290e010918070101c02002050183019f0d1e161e0604019f1e2a17010908070101c0031d030d0f03018e0800101040030120010310083803014001021001020420020140010220010220010302b13c06051005020410020101c020100f0401043c0202201c0202300103100c04030101c0300c030401200103100202018d040001e0100c030306380701030c090c0c200321080102c5010602c0010602b8010602b5300c030918060101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c070008043c0301380820030108041c0301201002023808100301083802022001030818020230010310080801890400,380))) else (if page<40 then (if page<39 then (0x2ac370203019d3290070920050101f0030c091b1d1f070140021e030140041c030101ff090310251b060131c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d3297020402f7090803020206020202a430200303040418030131ef010343319640030210300202328f01034331b602032020020201b927020301d90719100401029107090f19050301e0180f0a10050232fb11170f11090f070140010320020e030102c03c03090705024001032004020201c708111c030c060133cf270434040202b8211e2104021018020231f8270810040240010301e01908030202060202019f30300303040408030101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f030204380601303102012b010101c0300f03021c060101c0300f09040201f00f03020418060101c0201f03020c060101f1181817090709070101c0201f09040201c03f020501e01f030204080190070010043c030101fe01092704014001021001020220018f0300,396) else (0x28170321040301960700600101044002012801012401011e0101100101400102380102040802013c01020404020102c841020302dd010402d4010402d1010402cd380403019505000402a90205070a040242090102a4180d030402bc0409030839060102ad130c080435060102bc010602b9010602b4010602b1010602ad1804031130060102b8142904060915070102b937040c0414060102bd010602b8010602b4010602ad3804060e10060101bb14200d0309060102d9170721040202d0091e021f050207052b29040302cd1721030301ab1129030402d9010502d5010501e9010501c520180705050101c020180703020194070002ec0920030202ec190203101040030120010310023e03012001031004020202023c030102e7022c030302ec290203200103100802020206020204043803015b31e746019a031c09040b0f0a025b33c707111f080729080132cd4002022020020233ab010301f731b6100302019d31e037092001910600,365)) else (if page<41 then (0x2ad180403112b0601083002022028020131d708100c1b2106014001020820020101f807051d2005020201023801f807111f11011e08012d319602c9010f2f060210010232ef07090f3008060202c9100f190710060131ef400202328f20020201b927020301d9071908040102bc1d38030202cd1b1d030207031e031d18060201c028171110050202d91e11030302b4100f19040430d60119030630d60a101e0a0709070801400206030134a604184404024004020202d9010501e9201803040199060001e0180703023c060101e018020401e5130711040202bf020407030e060201f80703020c30060133ac28020102b8141119121106015b01f731fa2e10050102be37040606040c070202ae37041408050201c0201f030204019807002001020240020120010202080201201e020197040002ba010602b7010602b2010602af010602a71806011105020703040a0a060407030106070a070901030e300a0102a41b0601110f2107014201b607031e1a07070302aa35020502c70216060111060201c0380601050c100701071101060a38060202a10106070a1001030e27090b0102a7050901070801112008080b0102b7031807112d060201b70c020501c0031d18070301960700,458) else (0x1e02019f030001e01e010938050101e01e0111040201e01f090830050101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060133e8040739040101fc0303250402040838030101fc030c0c180502200103041002020808300301400102200102042002011e01011010020102a4301d030907060101fc0309084b05023c01021c04020102019d020001e01c0311040201e01f0204000601fc03090830050102a83c03030915060102a53c03030e1006014331d90202019f5d020201e01c02019c040002b00711030231d101f807050c050202b007070a040202a50708094f050101f80703021348060101895a33d7030332ff010333cf08020333d4031047040133f001025b33ce20030202b7010402ac0719030233ce0917030202b007110f040233e608020233d7100740040101f807050c10050201ff030e030d3f060120023e030120043c030102a4180d030834060131f302b00707290502338e1802022010020202cb09070c040202af010602a81d0708043001990700,402))))) else (if page<49 then (if page<45 then (if page<43 then (0x1fc03111037050102bc09040330050120010201f804032004011801011401010e010102b82b0c090401400102380102040802013c01025b32a901ff180a0e2007020404020102cd380403040140010308020201a5040002ad030c1804030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a8080403212006011302a4020308041f1213090102b8050307170a130d080102b811380705050101c0300807030201a4070035b752020120023e030102023c030120100202040c30030131ef0103433196020301b9010320202001a1040046019a01021c090816080202ab0830071a050101c31c200306050201c03f060318050101c1023c030401c31c2009040301c33c0306040301c03f0504040301ff0603030302b1211e070208100701211718030201fd3f0513040201c31c2011070901a007001e024003010208380301200103021002020808300301202002011c01014001030208180301401002020808100301019d329002130d05013e02019f0300,381) else (if page<44 then (0x1fd07130e2f050131d101f80721012e06015a32ef07082805022d34b8020333de010331e8010310010302ba010402ab0920030232ef28080720050102bc080403211b06010830020218200202211718030133b301024001020810020102b007070a0709200f080102b007071a21050202c9031c12040202b1070831090502020e020132cd01036f31e0020330bd01042f9f02c0400302019d31e0020402bb010402ac37020311030d080304030c0803019d3290020402e307090804012e308d02c91f040332fa1c020b19050201e130be02e8030401cf29110303150318090c0807070140020603014004020201c001300703040601072d01f00f0504012d0e0301a90b005b5b32f5232c050101f008020401f5030721040201f80703021c20060101c030050a09050101c0300f03020401a80700024002014001021001020208020102e30e0302040101b709300e040201c03008060101a7060002b6010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b30a022e0807060201b709300b040301a6070034fb0101500101044001a50300,424) else (0x1f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040801ae07000c04400301100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c010201ff0418052b050201ff04180c2405020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001fc03090731050101f00f091820050102a1030a0334100601019d3290020402e002080b040102de0e050301339001026f32a302022f9f0383020233b20103019d3297020302f7010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010434a906010840050110023e030110043c030131d101f82803020f04029d0704032d32ab01f8010621060202b001050191071011040231d101f80711040301ff03020c040301ff060b102f01a90600,385))) else (if page<47 then (if page<46 then (0x1ff081029040101f80711102001b606004201014001012501f80703152e06010a010108010102f7010302f2010302e3040301b3040010023e030102023c0301100838030101f00e01211d05013010020140020e030102020c030101c03e0105040501b1070001f00f03020438060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f906050517050201f00f0309150502070305050410060306080a0f080502020b010912020420080101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d01090714080202b0010732b301f00e010919060301e331d701f00f091801021d090101f00f0a18061906012801c80f090304090f03160a01030c0903090c0c14080111072011040101090503060a0e120e0901030c0903090c140c080101a90e01090714060301c107070121050413029d0e01091806042d01f00f09011703070302a40f09190213060232862d01f00e01091b040f0a0a0102b31020090801b006000e024003011001030208380301100103022002020818200301301002010c010102080803013e01020e0201af030001f00e01093801ae0600,455) else (0x2a5070204319902b10608040332a601fd0c031905022d2f2d31cf01f8050501e1010501c9010501c1010501a907020431d101f8010611050301f80705030401ff03020c040302b0010631fe02a507030501e10106070a050331d101f8070a0710060201f80711030d050202a50713020c050201e80810030330bf010702b007110304019907070a070920070101f807050c040301fb04080911050202b0071110011f0601319702b028030402b0072102021c060102b00730030201f807062a040202b00707030302b703020229050201f107070c05050301f807140418050201e331cf01f807180a0e070202a50723020b1106010106060b08250301b8080006024003012501f9060502013a0701021030030102a4021303022501f8030411042d070102b0010532ab010631d101f8071110050201f906051309210601080103022002021010020201f80705130a050201ff050c10012006010213101d0401329601b10721040302b007120f0f12060102a60e0901210f0601083802023e0208030101fe0105011b05030501050c07032007080132a701fd02060635010408014001020802020102b707111808090101b7080003b1010101f503070e33050101f80601113001b60600,458)) else (if page<48 then (0xc10140c040131cd0401fb04111f0801c1080001ff0302040830060101ff03020c102001c0070002043c030102f0010204043803010808300301041c0202101020030101e01e01110f0501023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe01090810200601010501030e0a061a0801090718080301be0600380101021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc0318090f1101bc070033b101013295010101f701024331bc020140010101fc030918210501030902120a021907010401010201bb020001fc020141040101f903031e23050101f9060a300701ba06003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b040201fb0403050930060101f107050c040301a907020501ac04070a0729060101f80703021c050233b2010532ab010531cf01f80d1b2001b80600,442) else (0x2be010820040110021e030110041c030101ff03051018050133d001035b33ce20030202b7010402ac010402a40719030210100202180810030120020e030120040c030102ec190203101008030120010310020603012001031004020202020401c9040001f0080703021c060101e0100f03020401c807001001020220020120010208010202100201100e0202080602030101e01008060101c7060002fe0703040a0709010701090b0101d709030d0b040301c608000801020420020133ec07110301080102041002011802ec290c0401100808030101e00711030201e01008070401100c0202180404030101db1d020301e018020301f0080403040108020201c5040002023c0301020602020404380301020e0202040c0202080830030101fb04030e27050133c8200202021e0202041c020208180202101020030101ff040d101b050101fb04031e0402081902025b31cf01f906040401fb0411101701c10600,354)))) else (if page<53 then (if page<51 then (if page<50 then (0x33f301025b01032d33f1020202be010302bb010302b6010302b3010302af010302ab1c0201d404000390010210021e03011004020202021c030102ec091010040103a0010220020e03012004020202020c01d1040001f00f03020418060101e01f0302040801d007000e0220030110010302081803011e02100301200103020808030110100202020e0201cf040003b1010101f00e010918050101e01e01090801ce06000c04200301040818030101ff030910140501101002021c0410030101fc030309150f06012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c090118060210020201cd04001802e7023104011802ec2e030101f00c03041d050101e01c03090801cc0600101004030101fc03020101fe0101cb030033e0010201895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b34b00203015a33d6030331e0010308082001c90400,355) else (0xc010208080202040402010201e5020002a608020234a40d01020b05015b01032d34bb020201e333e102023389010233cf12020234b1010302be010302ba010302b7010302b3010302ab0c0201e40400020602020404020201f90602180401020e0202080810030130f201fd07030e0701e1070031db010101ff030204081001e0070002041c030104041803010390100201021e0201df040001fe0105040810060131cb01ff0501080d0601de0800020e10030120020201dd040001fc03030e1005010102030408020e0201dc090008021e0301081010030133d018020202a407110801d9050001f807030e10050101e1010204110709070101e1030301110c0401d8080006022003011c0101021010030101f8071101060a06011801021e020803011e0102060201d703002d33f3020102b7041f030101f80601111005015b33ea040301d60500080102042002011e01011c04080301040402010201d5020002b118020202a20d11020b050134ca0102349c0201d40300,376)) else (if page<52 then (0x28401010280010101fb010101f7010101f302910200028a010101fd010101f9028f0200028c010101fc028d02006d01fe020201fc020101fb040002020401f9040035b00101358701012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f504003589010134db01015b34b0020134ad010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c030104040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa020301e333ce02030808020234aa010402b7010402ac07010801e9050006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040801e50400,317) else (0x19702ed020001af02e9020034f6010101b4010101af010101ab010101a7010101a302e1020001bc010101b7010101b4010101af02d9020001c4010101c002d102003588010101c202cf0200358a010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf02c9020001ca010101c6010101c1010101be02c70200359602c1020035a002b7020001d702b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001ea010101e1010101de02a7020001ef010101e302a1020035ba010101ec029d020035be01010280010101fc010101f7010101f4010101ef010101eb0299020001f9010101f6010101f1010101ee0297020035c60101028802910200,296))) else (if page<55 then (if page<54 then (0x7801017301016b03b102000188010101830101018001017c01017701017303a90200018a01017e01017603a7020001900101018c0101018303a102000192010101890101018501017e039f02000194010101870101018401017f039d020001960101018d010101890101018601010182039b02000198010101940101018f0101018c01010187010101830399020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019701010194038d020001a8010101a40101019303890200018f010101870381020034d80101018d0101018602ff020034da02fd020001950101019102fb020034e6010101a3010101a00101019b0101019702f10200019c02ed0200,282) else (0x3303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014c01014703d902005f01015c01015801015303d102006101015501014e03cf02006301015701015403cd02006501015901015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b03b10200,225)) else (if page<56 then (0x2d34ef02002d34ed02002b34c302002d34bf020041348102004133ff02004133fd0200019b01012b33d1020002a701012d7133d003000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002f01012701012301011b048102002d01012901012501011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901012e01012603f702003f01013b01013801013301012f01012b03f102004101013501012e03ef02004301013701013401012f03ed02004701014301014001013c03e90200,245) else (0x2b37ab02002b36ff02002d36d102002d36cf02002d36cd0200018701012b36a30200018701012b36a102002d35f302005901012b35c902002d01b60201590101018b2d02012b35c702002b359d02002b359b0200029034ef0200,90))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565).symm
def seedValue (i : Nat) : Nat := bankIn (if i<3603 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<3603, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨825,0xd4ee7402000f606b82640d0041,30,0x8e03bb01c01d346610a571bb20cb419c87bd0bb2000c7090e0d0bbe28ec2ef072b1c201e683d30ce21bde28c839907380b841a883700e02⟩,
⟨825,0xe90640264090041,51,0xf8c6c48d7e1abc173040288610fd220e410d02491958377834704ff096c0f9829187c5092632b42dd87c806720fc06f70a3217b837bc1f90403085a1cc83d30ce209c8380830986160b5a185c2ee05c81c1a177c51d85de0e561ce02e1076c⟩,
⟨995,0x67403300e106c02e0132088,2,0x4940a32⟩,
⟨1069,0x23108003d81e80a80500264110041,9,0x98d0b9620242ef05c80f2c1cac39c05c2⟩,
⟨1453,0xcd0384142099,3,0x26345180999⟩,
⟨1069,0x748324132041,33,0x86043a10146fc0dfe1c02294c2d6842d1ad02e943920cb619ba337061e8c3e188c2be441f05dc0b90000c68d0e121c1a177c51d85de0f2c1ce02e1076c⟩,
⟨361,0x34dc0a80388124082011,11,0x5a40d88d0101e834687090e0d0bbe000c27205dc⟩,
⟨1497,0x4041d20e707002a0132041,49,0x89f14fc053442e866f18502b406620db80b961e586af0d61125020e451d872b043a215033a84a30f8a16ec2ef076c09c817703e40d451bfc101439905c8043405a46f70def08061cc039c00f4067210b42e10d1a1c2438342ef8003⟩,
⟨1497,0x2020e907002a0132041,75,0x2260544089d16402b4463e8a5c12ca29184cb09040b98195834704ae096a1d6c3ac0cb40bb2215033a84a30f8a2ff02dd87c81a8a1db039904e40bb82f707080e040da01b804028dec0b961e586b70d661ad635f8406072d1c0237f82028d5e1abe24a041c821a1bdc37bc2e40a3b0bbc1cac10e816908061cc039c00f4067210b42e10d1a1c2438342ef8003⟩,
⟨686,0x1d20e006b82a0132041,58,0x32b04ae055c1d6c2e204940a5214903e283e6192a28e444f8d1d1a8a0c903b6073209c817703ac0cc6178617646ec85cb0f2c087441c821a02d237b86f785c8025c1bc43958a3b0bbc384070206d00dc0100c39807381c0237f820280f4067210b42e10d1a1c24383400185df⟩,
⟨2608,0x6681ba0d806a83341740b00500264122087,3,0x2970537885c⟩,
⟨686,0xe907002a0132041,81,0x7c5173817105bb84b513c0123c4b303da1206243008188540cac30a8518068e0b981b084f509f50d6a31e01570ac0183c1d6065a0cc6178617646b10d5f1acc35486ec8dab1250201440605cb1072086810e81691c2004b870206f10e5a1b406f70e010aa41b805ee0def1bfc100c27204050bb817206a28a3b0bbc1e58395876c01e80ce42168d1a1c2438342ef80030e601cc839c05c2⟩,
⟨276,0x748380132041,62,0x5f204ad14c2196008a090d12061f8c4bd87701af412946b08d5a0d1c1f2049408a70b60217c5820de41b68087436803fd133809a0370063d09cc2f746fe0df81bfc38045298cde19b81e886438b11107a0ab82ee05c81a0228ec2ef07960e561ce03b600f4067210b42e10d1a1c2438342ef8003⟩,
⟨686,0xd3603a4132041,25,0x4930a282c101fe899c162218f420284e617ba17702ef0d010e561ce007a0339085a170868d0e121c1a177c0018114⟩,
⟨1021,0x6b23536170070834412208003e81c40dc068,5,0x6680cac1a0c4e7068e⟩,
⟨1254,0x1e60e905d0264122041,44,0x1366266842f83fd0eb61d1009587c50f7a32b83e40ad4100e2e9c6e18999133820e42e400031a8a384870685df147617783cb072b0e7017083b60339085a04507008dfe055c321c3d10c9419c432d86608cc9⟩,
⟨1300,0x8083cc1c20710340124082030,14,0x31584b60a461f142498cae195a1f202ee05de1c1a177c3d10cde⟩,
⟨1456,0x8003d81e80e905d02a4132041,11,0x16b46b40809160820f42ef05c80e561ce02e10114⟩,
⟨1254,0x1e80f307482e8132041,23,0x2b506e085b01bae2f0428a04d309cc177c51d85de0f2c1cac39c05c20ed80ce4216811419ba32d86608cc9⟩,
⟨1254,0xf407983a4132041,48,0x167a31a05f987220928274c591851c170437986e48dbb1baa22785d78bc1124214504cc883909ae26345970b4417ac2f542730dfd196c339066f0cdd199233042ee05c81c1a177c51d85de0f2c1cac39c05c20ed80ce42168114⟩,
⟨1300,0x2000f407482ec132041,44,0xb723578648880b113e1ac42e88c8d0d4437646dd8e020b9620306ff86d2133220e420006dd131a2f645970b4414d62a182e407960e561ce008a0401162213982ef00f4067210b42e10d1a1c2438342ef8003⟩,
⟨1456,0x34de10007e03c81d20ba04c8244082030,28,0x95a187832b8719097e170c3de8e0c1c1a177c3b60339085a38046ff02ae1338359840608390b9017784cc81140e561ce02e10dff⟩,
⟨1456,0x34de10007b83c81d20ba04c8244082030,33,0x5c40f8a12fc64a871518fe29704578a250b6038086ff8e0c1c1a28ec7008dfe055c307865a0cc60bbe26706b3080c107217202ef099902281cac39c05c2⟩,
⟨1456,0x10007b83c81d20ba04c8244082030,40,0x968170c334061e0f7a19584578707191a31f06fb03f0080616c06df0999133817206a28a3b0e561ce03b600f4067210b42e10d1a1c24383400181141bfc0ab858885de183c32d066305df⟩,
⟨361,0x34dc0a804801c4092041,11,0x37b810d0def02d2100c07a0d1a1c2438342ef8003⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨27,0xd64e7401ee0900388124082030,21,0x36c0b88006c3e2825a036208c464a821a191a37b86fb0def0bb817780018d011a3a384870685df⟩,
⟨1465,0x1ac907b81c40de0680338124082011,21,0x6d80c941a885c10116022e2e7033c019d0f8a19f42fc075b0bbc000c6938e121c1a177c0d8825a⟩,
⟨930,0x66881380900388124082011,10,0x28815d065e0e880018d011c2438342ef81b1⟩,
⟨1465,0x34df9ba07b83a41880990338104060011,28,0xdb822bc3690c7f191a32543e287bd0b88129012385b904b417206a28e121c1a177c51d85de0b841db019c842d02281e8c7010dff⟩,
⟨27,0x8003dc1e40e905d0264082030,40,0x65c289419a05c409281f141f28c951724323436906df043416e400d8e020e8e37fc0b485b0183c1d5465a0cc60bb8347408a0df008022c442ef00f4067210b42e10d1a1c2438342ef8003⟩,
⟨1456,0x8003d81e80f207082e8132041,21,0xa0d1516210841e0a5c116c20244fa05ad13ba35a06b18dd41bb22f0c2e40a3b0bbc1cac39c05c2⟩,
⟨27,0x10007a03a4132041,61,0xc2710ba31fc52e08af144a1ef433403d80d060f1c33e86570cec27383470d660fee1730402880c1c041d1c41c8dff041030783aa84d109c0139012904ea1968006c66307ab0b6014502ee05c81a8a0c9051d872b0e701db008a0401162213982ef00f4067210b42e10d1a1c2438342ef8003⟩,
⟨594,0xf40748264082031,44,0xcd0195c34189ce0d1c17303ad88390e8e37fc10404d609c0139012904ea0bb817206a283240e561ce03b604011622139807a0d1a0f901f14657012d0f7a32b400d85de0228000c19c842d0b84384870685df⟩,
⟨27,0x7a03a4132041,34,0x6560dde096018a84ce0bdc0a4605a42018493093609483e287bd195c32b400d8b1109cc17702ef072b0e701db007a0339085a170868d0e121c1a177c0018114⟩,
⟨27,0x3a4132041,48,0xe3227386b3065610c226705190bdc0cca1e800b484030aba16e036905c30abc1e983d1879f0dae1ef4588812e19a2322067407aa19b8006c7008dfe055c045007a0339085a17782e400031a3435207090e0d0bbe1cac39c05c2⟩,
⟨276,0x3d41e40e105d0264122041,40,0x11a62c602ea895b122a20e43cb0c8818e035806ad8d61129629706b20d5e1126232464f8bed13b42a84501089f11fe17206498cb41984177c6460bb413ba27f851d85de0e561ce02e1001b⟩,
⟨594,0x8743600f207383841ae0d40588264120041,12,0x11a2262c2ea85dc0f2c1cac39c05c2003623fc44f85c8⟩,
⟨686,0x66e82020fc07d038419c0a804c82400e8041,24,0xcc419d42d884ab0cb2148c2498dfe09c00b0c2ee05de06481ce02aa85c30b8415783de8d481c2438342ef8c63⟩,
⟨276,0x1ea0f207082e8132041,39,0x23281570252022835ec6af09d81126319855081541404231c44f8cac192623fc6460bb41bbc32d04ee88961910330867409fe15821ea82e400030bbe28ec2ef07960e561ce02e1001b⟩,
⟨594,0x1e40e105802a4132041,11,0x16b46b208ad1aee205c41e85c80bbe28ec2ef001b⟩,
⟨686,0x43a0f2070835c15009f04c8224082030,38,0x34704a60e2e2eec3ad85c4093638083a387c50c2e37fc3aa8c9507e0115465a0a0d0bae2a2c2ee0d451c2438342ef8a3b0bbc1cac39c05c20036321044f85ad1ac8210841f05c8⟩,
⟨686,0x43a0f2070835c1740a804c8224082030,24,0x936185c1f80455176a2ed06ec8a2314b80ab841f05dc0b9038342ef8a3b0bbc1cac39c05c2003604502d68d64⟩,
⟨686,0x21d07903841ae0ba0540264082030,21,0x49b0c122ed01f804551008202015705ad1ac817702e40e0d0bbe28ec2ef072b0e70170800d8114⟩,
⟨825,0x7903841ae0ba0540264120041,20,0xc2e126c52203f008aa29285da8dd4055c13802ee0e0d0bbe28ec2ef072b0e70170800d8114⟩,
⟨1008,0x34dc10107b83c81c20d70548264120041,33,0x48a06d811ec11888cf043424b46f70929146437d46f78ab40a3c32d05c90c931a3a384851d801b107a17203e4049309a617082ee07c5195c177870685df⟩,
⟨1069,0x3d81e80e105d0264110041,12,0x1ad016b46ec8808176a172051d85de0e561ce02e1001b⟩,
⟨825,0x3c81c20d705d0264120041,16,0xb5a28a86b40a5b07e010b445e083d067217782e4072b0e70170800d8114⟩,
⟨1008,0x4620e106c02e8152099,3,0x16b45150d68⟩,
⟨1238,0x1a6e07082a4142099040010406c030,12,0xa02127c51905c81a3a384870685df0e561ce02e1001b⟩,
⟨1217,0x3c81c20ba0548264120041,47,0x22823c046c04342ac828f8dee125a37d46f788d109822df84100d5e112622b426b055e0f7a27d42498cae195a1f2063e0bb41ba60fc0269842d117820f42ee05c80006384870685df1476177839587380b84006c08a0339⟩,
⟨1238,0x69b82020d60540264120041,14,0x6468e021bec1858161870e02d21c906f985dc0bbc0c9039c05c2⟩,
⟨1238,0x4041c20d60540264120041,10,0x30b849b148813582ef0e0d0bbe13802ee05c2⟩,
⟨825,0x1e40e105d0264120041,16,0x18ee27d46ea09dd1494296c26b04c1067228ec2ef072b0e70170800d8114⟩,
⟨1217,0x34de0e1050026410007f03e81d80a8041,15,0x1b543ad86a20e9004ac70106090f4637fc0018d4b1c2438342ef85c2⟩,
⟨1217,0x2020fa07b83841aa0c80540280132041,50,0x332855d0cac156c3cf879d13d818dc5cc84b007cc18a807a06161c041a882918dfe0dc0124c161870e09c837cc2608d5f1abc22d44fa86b10bb817200018d1a1a903848192072b0e7017083d587c80f8a32b82af07bd195a177870685df⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨276,0x1e40e105d02a0132041,27,0x173027509d3055c2e086af0b920fd231f0260899910ce10b441c85c8022832b06ef0bb413380ce451d872b0e70170800d85de⟩,
⟨276,0xf207082e8132041,10,0x4cd09b304a422f008a03390b901cac39c05c2⟩,
⟨276,0x7082e8132041,17,0x1690c1c20f841e8839108010b465b0cdd19b8332466081140b901cac39c05c2⟩,
⟨594,0x7082a0132041,19,0x14fc304870e14b6172c2ef05df0f2c1cac39c05c2003615405ee08390b9026644c68114⟩,
⟨276,0x384132041,28,0xc12129c28085230f8a124c6570cad0f90296c4920252133220e426b898d17b82f5808a05dc0bbc172070685df0e561ce02e1001b⟩,
⟨338,0x67441920a90500264122041,28,0x1704272c0a90bd91ac225f44d988ac11d822b445808a51248000c51d85de0e56006c39808390b901cb47008dfe1bf01ce02e10114⟩,
⟨594,0x67441520a104c8200082030,16,0xa020d8424f85dc0b9034747090e0d0bbe1cac00d873002281ce02e103ae⟩,
⟨338,0x33a20a904c8244090041,25,0x8bd0b9a296c3e4025209a8265c4ca81520e5a380430b0dfe1bf01778395801b0e60380839901140e70170841c85c8⟩,
⟨686,0xce803a01b00b80548264122087,7,0x2044494021d13342f701340839⟩,
⟨338,0xa90500264122041,56,0x8e6118c2480496065e12d429483340c5614e828e0b820f8a2f645358a86104033a84d984ea1abc1f205da88171158296c6ec88ad1248177068e8d451c2438346fe873010721cb409700030c6e1bc47008dfe1bf004500a902ae00361cac39c05c2147617782e405df⟩,
⟨338,0x548264122041,44,0x17e6175864a889f17b22f5835a8dd41bcc28d84d986c20f8a12805d98a5b0bb017103e402520da0135036e8997132a05483968e011bfc37e015705c81c1a177c51d85de0f2c1cac00d8ca80e60045039c05c2⟩,
⟨825,0xce88264122041,55,0x24e860f8b2511822fa45ec0ce80da037846e303680dba2ecc1d70bd9165c2f545358a860e5a18582e5899c1ac6380407a042a1774296c6ff04030e1c37e00018d1a1c2438342ef8a3b0bbc1e58395801b1950380839908390b9013900a905dc0e60045039c05c2⟩,
⟨1069,0x5b8264122041,23,0x2e3c43185c8147637646740bfc0b76054839801140f2c17706f60a5b13382f7019c872b0e70170800d85de⟩,
⟨338,0x264122041,55,0xa402770297092c0ca81b00529066814901f3042d0f5620202020ce801e82ff03e286160b761c9016187c814b637b04ce021d1bea2f7019c84e402a420e413405dc0bbc17200018d1a1a3834747090e0d0bbe0c903cb072b003632a03980e020e64045039c05c2⟩,
⟨825,0x33a010107a02640fe041,55,0x23b43a687700cac11d8045010308ae1400392061607440cdc532832a068e0d4c24505c8000628ec2ef0e020e6437d47080e041c0237f81f2057006d8177011505520e56006c1b007c8046208686f70def09a605483980d1d1c2438342ef86d00dc0045039c05c2⟩,
⟨825,0x19d008083d0132041,55,0x29704fa0a80123c284044f86b50d84205c45e8d7c1ad0358c6ec0dd910102ed441e8cea0b761f1419c85c8147617784c686d00dc01cb47008dfe07c815c01b605dc04541548395801b06c01f20118821a1bdc37bc26981520e6034747090e0d0bbe1ce02e10114⟩,
⟨825,0xce80404132041,40,0x118e185863e812e19100ce43788e011bfc0f902b8022a06d80d803e405dc0bbc17200018d1d1c2438342ef872b0036380839904d30e60154836806e002281ce02e10231043437b86f78152⟩,
⟨996,0xce803d4132041,48,0x107a0f9848f08f2113e127c63b85240854170c6ea0cb406d01ef42500a2e1910330867409fe16fa33702ee05c81a3a384870685df14761cac26987300da01b8008a07380b8408c410d0dee1bde05486b18d8714b60ce400d85de⟩,
⟨930,0x1a6dce8035c17c0a904c8200082036,57,0x65611da18580670b2d07440cbc29b8acc13e832d01b48922123c176051b0500107a17700018d0e1a3a384870685df14763808399098d09a61cc0118821a1bdc37bc0a90d6314b6375052503e40bbc1cac00d83391928227c2e406a31c0237f864206d00dc0045039c05c2⟩,
⟨582,0xd36e7401ae0be0540264082036,34,0x27d8b920b9422b830b024602d217206540e020e64134c39806d00dc0045010d0dee1bde05486b18d871ae6296c6ea0a4a07c8177839587380b84006c19c8c94⟩,
⟨582,0x69b73a00d705f0264082036,31,0x281052e07c513e8171048f03a2117a20f41230e0d0bbe28ec4c681521ac635a052d8dd514940f902ef072b0e70170800d83391908325044f85c8⟩,
⟨581,0x33a00d705f0264082036,32,0x48a202027d8b921174148812305c81950263426987300da01b8008a021a1bdc37bc0a90d631b0e35cc52d8a4a07c8177839587380b84006c19c8c94⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨581,0x19d006b8264082036,52,0x14b827d053f891e101006ec0af80530cb4318c44e0c9504aa1f143de85c40b860db02b802450a4617700018d011a3a384870685df147626342698730022808c410d0dee1bde05486b18d6814b6375052503e40bbc1cac39c05c200360ce444f85c8⟩,
⟨582,0x19d004c8224082037,29,0x68b0a6c05a030b0169107c20f40dd85c81a02346870107320a480d80118821a1bdc37bc26981520e60045039c05c21a3a384870685df⟩,
⟨581,0xce8035c132041,66,0x1ee01fe117a0d90081805f14080cdc32d025514b80cbc1208b8213e8172848f0808048c318c44e0c950f8a17101b403600a48091444f8c94190817702e400031a0234747090e0d0bbe28ec654098d09a637d43980114046208686f70def02a4358c6c38d681ae6296c6ea0dd514940f902ef072b0e70170800d8339⟩,
⟨582,0x33a00a804c82200a0041,42,0x65a093d0bba31f439688c11c0218586ff0dfc045a05a42e40d011c2438342ef8e020e64134c39806d00dc00450118821a1bdc37bc0a90bba1476358c52d8a4a07c8177839587380b84006c19c8245⟩,
⟨582,0x19d004c82200a0041,35,0x176c63b893704a8380435a86c2117a176012305c81a02384870685df0da01b8008a021a1bdc37bc0a90a5b177028ec6ea0a4a07c8177839587380b84006c19c8245⟩,
⟨596,0x19d005b8264110041,29,0xe010c14294c2e507960228358c6c38d731ba829281f208040b901cac39c098d1476296c19c801b0bbc0968123021a1bdc37bc0a905c2⟩,
⟨597,0x19d004c8220082038,21,0x25506d20da02ee0d1d1c2438342ef84d30e60045039c05c2046208686f70def02a409185c10254⟩,
⟨582,0xce80264110041,34,0x2ed861618ee14881f30cde0a4810a813282551704095012d02460e6038083990114043437b86f78152177028ec6ea0a4a07c8177839587380b84006c19c8245⟩,
⟨360,0x6740132041,30,0x345808606ba05a01f9061602d220f841e81bb048c0914118821a1bdc37bc2e400031a0234687090e0d0bbe1cc0701073202281ce02e10152⟩,
⟨561,0x264112041,14,0x30b0169107c20f42e407301c041cc808a07380b8405486fc0168⟩,
⟨527,0x6482a0132041,60,0x1d4195828f08260b9424406ea08c114941b401db06df00920868107818c010c36a04020d731b0e110c06e042a101c2ecc5dd0a5b08061c902ee05c8000634687090e0d0bbe28ec2ef07960e56006c6540732131a134c0a907301c201e68378872d1c0237f86fc01680e70170808a0231⟩,
⟨581,0x1af40800324132041,43,0x227064a87c50b88227c48802521ba831f46d408bd10082ef02ed8bb317742ee052d85c81c1a177c51d85de0f2c1cac00d898d09a605483980e100f341bc43968e011bfc37e00b407380b840450118820f⟩,
⟨582,0x648264100041,54,0x49683d815640f1023584ee1bf412582a18466092a147829d010310401eac32b0bb5106e357841188ec1bb222ac456892404a417702e400031a3834747090e0d0bbe28ec2ef072b00361cc84c684d302a41cc03968e011bfc37e00b407380b840450118820f⟩,
⟨527,0x324132041,45,0x89c192a227c34d0dd40d52244058286d00d8036a045e87c5048a176c5d98bba1770296c2e207c8048c083c2e40e0d0bbe28ec2ef07960e56006c39981521c201e68378872d1c0237f86fc01680e70170808a0231⟩,
⟨470,0x9904081f80b6041,50,0x33c01d60c96017c0e2836e04121b7c19f8358000634046540362075c20104c68a3b046214e82ee04d31a3a38483160b821174296c3e405de0b9005a439801520e56006c3de85c30c2c083c6fc01681c041cc808a07380f8a38342ef85c2⟩,
⟨470,0x4c82040fc041,48,0x13e8297048f0a04113e1ac435a86970da007586ea86c2117a35a06b18a4a0bb0296c3e405c814761e58395801b131a1cb411881690e6005480970616041e380839900030de238046ff0df802d01ce008a05c20bbc1f1470685df⟩,
⟨470,0x2640fc041,33,0xcea14b62020492025203ac1f142e40e0d0e56006c4c684d3046205a43980152025c18581078e020e64177c00186f11c0237f86fc01680e7004502e105de⟩,
⟨27,0x132041,55,0x24b455903d808d60f1023984ee1bf412582a18529092a147829d08200f56357840408ab115a09482e201d6025c05a430b020f04621bc43968e011bfc37e00b404d3131a054870107320e60045000d872b0e70170851d85dc0bbc17200018d1c1a3a384870685df⟩,
⟨276,0xce883dc1c008003f8180082030,37,0x28e07a20a5c1a502a60a520cd01b8851e0eb02e4864981531c201b403cd02c10de20be839805de0006343068e0d1d1a96384870685df1c0237f850e001b0bb833743d58ca8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨338,0x34dd9d1cdd03c81d00ba054828011008003f8184082030,29,0x2a606860bd43f583651aa211f423e0d780a8612281a98815102e0de41b689b3075217702e40d1d1c2438342ef8af00bbc37dc39d001b⟩,
⟨360,0x34df9d107903a01b00ba0548184082019,13,0x8eb0c2e1e3006403230b90000c6860e121c1a177c57805de⟩,
⟨448,0x35939d1cdd02e816c07f030810407e018,18,0x22c005803800cdc04d82a60a8812281a985290a8e000c6870e121c1a177c155001b⟩,
⟨470,0x19d107b83a01c00d805d02a414008804001fc082030,21,0x36c03802e4864686d205540b040b40e021bfe054808a0ca80bb8177868e8e121c1a177c00d8cdd⟩,
⟨527,0x1a6f07903a01c20d805d02a41220880400168082030,26,0x30b849b11de2eb03c409b2136a12fc2e805c81c1838342ef8e011bfc287000d85dc15e0177864686d20d621a887010dff⟩,
⟨527,0xd37e7f73740f707403841b00ba054828011008003f8104060018,36,0x1ade053444c0856119e11e81a3048a06a614a42b8036c0742083c5c90c91184e285864686d20a880b0416902b40bb817782e400031a3a384870685df003633747010dff⟩,
⟨561,0x1e80f207883a01c20d805d02a4110041,7,0x37505718bb60ba432a857805de⟩,
⟨581,0x1ac9cdd84001e80f207403841b00ba05882a411008003f81d8082030,28,0x125a2ac81ec046a078837ec23984ee0a88125824a85290a4814742e48d87176c2eb05e285dc0b90347068e8e121c1a177c57805de⟩,
⟨582,0x69bf37610107b83a01c20d805481c4082030,14,0x65a0aec173412f828e86170926126c2ee05de0b9038342ef8cdd⟩,
⟨527,0x69bf3fa0f707a03a01c20d805d02a414008804001fc082030,18,0x12285d2048c083c1918e021bfe1eac3c4023119ba38302ef8e011bfc287000d85dc⟩,
⟨581,0x1a6ece883dc1d00e1054824011008003f81c4082030,34,0x28821a03920a9816887bd05ea2f1006e8365103e118023e0cb409140d4c5cd037906da0dc41d085dc0b90000c68e8e121c1a177c00d8af00bbc33746f80df3⟩,
⟨470,0x19d107b83d01d00d805d02a414008804001fc082030,31,0x1f044e705230f7a318c3fe0493195a1fdc40a8817103826cc122820f0f1008c40eb0cdd0b90383070685df1c0237f850e001b0bb82bc02ef0df7⟩,
⟨527,0xd37674443a1a807402c41520900440200082030,13,0x4f906e20d841d08df30bb817782e40d1d1c2438342ef801b⟩,
⟨594,0x69bf3a21a807402e816c0a9048022010007f02080d8060018,31,0x24b4467806808f40270358852009140868351054406d80b4416082b4074237c028e85dc0b90000c68e8e121c1a177c00d8af00bbc37dc7010dff⟩,
⟨596,0xce887e41e80e806c02e815208804001fc082030,51,0x27e04f90b2b16581cc04f00ab208d437ec23985610742151024b036c092a1250294852404a42de02e48e02064637fc10787880e742b8c4d908121bc035f06c38dd51ba837642e40e0c1a3a384870685df1c0237f850e001b0bb81f1857805de⟩,
⟨594,0x34df9d10d403d01d00d805d02a412008804001fc082030,36,0x97c13e830b8252094e1e201718cad0462045039d05c81c1838046ff0a1c00362c005db049f0a4614a41b603ae03ac2ed412a0af00bbc177068e8e121c1a177c7010dff⟩,
⟨594,0x34df9d10d403d01d00d805d02c415208804001fc082030,27,0x32c040f8b9a163011e84d789b104a417206fb8b000a5212282a2054706d80eb80eb0bb504a82bc02ef05dc1a3a384870685df⟩,
⟨597,0x21d05d02c4152091,3,0x2c584d789b1⟩,
⟨594,0x1a6fce883d01d00d805d02c415208804001fc082030,27,0x185c24d84be130e09543c40d7215c635f06bd8d7704a417207060e0d0bbe38046ff0a1c003617705db01d6176a095057805de⟩,
⟨594,0xce883d01d00d805d02c415208804001fc082030,18,0x12281140f101ce857289b304a438302ef8e011bfc287000d85dc176a095057805de⟩,
⟨581,0xce883d01d00d805d02a412008804001fc082030,28,0xc2e126c12288de0f102a7c11889871c1838347008dfe1438006c2ee0bb603ac2ed46b90d7b102e09485780b0004a817782e405df⟩,
⟨825,0x1a6fce8e6e81ee0f207403601740a903f818408203f,10,0x6468b920da407001608e0202d037fc2ef001b⟩,
⟨470,0x67441e80e806c02e815208804001fc082030,51,0x2aa060c87700cac035006a86a2054c0b0435882f5156831dc1b28b991724118023e03710672045065409a8048a35906bc0d77102e094824503530a8e0db01d701d6176a2c0012a05c80006343868e8e121c1a177c6ff0a1c0036177057805de⟩,
⟨581,0x69bb3a210107b83a01c00d805d02a411008003f8184082031,63,0x20044b8047d06be0bd41530a7f14260d6c0e10a17013a25800f4090510a41fd05cc8b9a172423403df855e0a3c148c3de837419b023ac3c60543098e0de41d4873a0bb8000c6870d1d1c2438342ef801b0f8c37dc40a0d791b2e37206bb8d5c1ae435ec5800dd71af4204c27505c815e017786f80df3⟩,
⟨581,0x34dd9d108083dc1d00e006c02e815208804001fc082031,38,0x3fa03ae0f7e0dd03de851e17042ea45c9078c02a60abc26386d005680b0417d02450006343068e8e121c1a177c7008dfe1438006c2ee0d791bae35e840984ea0b902bc02ef0df3⟩,
⟨581,0x69bb3a20f407403601740a904402000fe041,32,0xc2c19d818303090568139c3fd84c709a41e20118873d048a37cc70605df1c0237f850e001b0bb820705800bb51bae35e840984ea03ac172057805de⟩,
⟨594,0x67441e80e807083601740a904402000fe041,46,0x10d05d005a21ac46468df00d441b4826306d50a981d6c3a3875504a20c8c3c98788195a08c47060d4b1c2438342ef8e011bfc287000d85dc103835e058007ab176a375c6bd081309d407582e40af00bbc38086ff8245⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨360,0x33a20f407403601740a904402000fe041,58,0x342856904fc0aa408b87730d92185c337888f10a819d82b107581922324c613809c191a1a88369037b05820aa80b403390e741cc065402521c2038087000dff048a1eac5da8b001bae36746bd0d7b1aee204c27501d60bb817200018d1d1a7a352c7090e0d0bbe006c57805de⟩,
⟨470,0x1a6fce804041d00d805802a4110041,27,0x224430b8d7c0226206410d078c19c8380811203231c0037fc2e400031a18384870685df15e0177837003a41bdc0b486f7801b⟩,
⟨548,0x35939d008083c81d00d805d02a412208804001fc0ec041,38,0x3c60cd809b21ef42b4838404dc0a6014c832a00920a28053819a0e6417403588c8d0d4417786860d3d1a961b806fb03a409d4127868e8e121c1a177c04d000305ea0b486f7801b⟩,
⟨581,0x1a9c11804041e40f106c0244082019,15,0x32030b02fa112232a82ef05c8000634307090e0d0bbe287000d85dc⟩,
⟨594,0xd6467404602000e404041e40e807003601600a904881fc0ec041,34,0x195035301aa158c32b067511be223c30b00c817f80be82e400031a1834386a58e121c1a1f1857805de0f10091470102d21bde38302ef8e011bfc287000d85dc⟩,
⟨202,0x3d01e40e806c02e815209104402000fe041,40,0x1940c2430b07fb110809483c402451c0408903d58bb51bd6375c6ce8d7c1af435ec40b80031c1838046ff0a1c0bb82bc037002d21bde2070275049e02d034747090e0d0bbe006c2ef05c8⟩,
⟨548,0xfc83a01740b805802a4110087,4,0x102435f06ea8dd9⟩,
⟨202,0xf407403601740a904402000fe041,23,0x32a817d078c0e74134c0650b000448075840e04ea05a412786f781680b9034747090e0d0bbe006c57805de⟩,
⟨360,0x2020f105d8200082038,13,0x3a306d632a066c0caa0bb8177870685df00362a1853584d7⟩,
⟨360,0x2020bb0548200082019,21,0x3a305c437cc191878802d00bd47060d1d1c2438342ef8e011bfc287000d85dc150c29ac5ee04d7⟩,
⟨360,0xd483d01d00d805d82a4100041,16,0xf1832a81230ca81be60b400b40bb51bae2ee06bd05df00362bc02ef04d7⟩,
⟨470,0xce886a01d00b005482781380910440200082030,18,0x1b883a311a032d86fa0930110a239040d05dc0b9034747090e0d0bbe006c57805de⟩,
⟨581,0x33740bb05482000e2041,13,0x377064614dc1d182d00aa634747090e0d0bbe006c5430a6b⟩,
⟨582,0x66ec3500f407403601ae0b10548220082036,6,0x6ea04f9171e14742ef05c8⟩,
⟨202,0x7a03a01b00a904402000fe041,60,0xee00ee831c811717d21d342af83c00c2e378450d849615ec2ecc5d604940a52124c2920246191a1ac436906a20580380867084bf064637fc6540df41be609143c409b503ac05a026b898d17b82f645ea8a6b150c03280018e0c1a3a384870685df1c0237f850e001b0bb81f1857805de⟩,
⟨360,0x36c0fe07e039c1ae0bb05c02c8100041,15,0x147424a08f20aa6135c5eb05dc0b903474709001b0abc1ef470685df⟩,
⟨470,0x19bb08083d4190041,5,0xcaa02a832a02ef0003⟩,
⟨594,0x19ba13f06d83340fc07b03801740b805902b414c08d04001fc082030,22,0x28688a006e21cc052e03a10e7425884ae87c10a46125024f05dc0b903474709001b0f8c1ef470685df⟩,
⟨596,0x33740e00480200082031,12,0x55e0de417d073007421ce82ee0d1d1c2438342ef801b⟩,
⟨594,0x19ba08083f01ec0f107783a01ce0d705e02c81520a404402000fe041,34,0x3f28a1312b0285c4ad891504a809484a90b1618c6334c63a8b49119c2b8c65505dc003635e06be0d641ab835c86bd81681b0435dc49688d10b902bc02ef07c6⟩,
⟨738,0x19a407903a01c20d806b83501740a904401c4082031,8,0x6460b44269821a0ba00944275001b⟩,
⟨739,0x19ba080838410007f02080c004001c,11,0xa981a982e306d817702ef0d1d1c2438342ef801b⟩,
⟨202,0x3a01b00a904402000fe041,48,0x4aa17401d082e305c40d0c52e08c917f81e201290df003ac05a056388ff19ce37ac63b8d641b0420cc5dc0d7c1af435dc49688d1196832206610ce815822fb45be8cdc01942bc02ef05c81c18177c7008dfe1438006c2ee07c6⟩,
⟨360,0x4cc21d07d03d81e40e8073839018c0ba04e824411a087,8,0x168c2b1c63188d318a02c584ae095b⟩,
⟨470,0x27f08083d41c20d004e824411808804001c4082030,27,0x19582ab8a700dd4240442a04ab18c619e02e40dfe1438006c2ee0bed13fc15783de8ce81c1a1d7865a0cc20bbc177c66e09a0⟩,
⟨360,0x8742020f5074038418c0ba04e824411008003f81c4082030,40,0x10a819d4480866214e016c425587c10c8e07580b409d319e837682e40dfe1438006c5f689fe1968330866e05550abc1ef43d50d481c24339c39e8523092817703e30ce80bbc38342ef89a0⟩,
⟨360,0x4041ea0e807083601ae0ba04e824411008003f81c4082030,30,0x390096418cc1f844e80c630f8226506dc8d691ab005a04d00bed13fc1ef439e8523092817703e30ce81c1a23fc2e40cb4198417782ef8cdc⟩,
⟨470,0x6b2734810107a832015009c04001c40c0041,24,0x6380a9c30b833e025c155c35107a60006006c2aa855e0f7a33a03d50d481c2438343af0cb4198417782ef8cdc⟩,
⟨470,0x674734810107a832015009c04001c40c0041,14,0x7a04030c2c37fc70101d6000634687090e0d0bbe287000d85dc⟩,
⟨360,0x337410107a83a01c20d806b824411008003f81c4082030,31,0x283454588a114b836646b4091b106227240eb016811fe17200650cb4198433706f805530abc1ef46740ce70bbc1cf424f0d1d1c2438342ef801b⟩,
⟨470,0xd7b04041ea0d605401c40c0041,16,0xe4818586ff812e1c041e8063f80030bbe38046ff0a1c0036177064405de⟩,
⟨360,0xcdd04041ea0e8070836011008003f81c4082030,31,0xcd83a90e020e8e37fc1718396074205a024f05dc1a3a006c3af0cb4198433700eb073d0da415542af07bd19d017783d50d481c2438342ef80ca⟩,
⟨470,0x1ea0a804001c4082031,24,0xab815343a900ff0e8e11bc24184e40bb8000c6a40e1200361ea82af07bd19d038343af0cb4198417782ef8cdc⟩,
⟨594,0xd3785f01c008003e81c40cc03c,6,0x37385561c041cc03a38dff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨360,0x337410107a83c01d00d804402000fe041,41,0x50d11a8228c261025218ee361c6f48dec17f805a067385c81a902df45e88c880abc1ef43af0cb41984337024f0d1d1c2412500eb07881c1838046ff0a1c003603282ee07c619d0177870685df⟩,
⟨597,0xdb03d41c00a804001fc0e2041,31,0x125c2b8042a0a0a045020184c20e7809482e40d4816fa2f442af07bd0ebc32d06610cdc093c3474709001b092807582ee07c619d0177870685df⟩,
⟨738,0xd37674436c0fe07a82a0082030,19,0x125c2b8042a0a0a2e6820184c20b902df45e88cb41984337024a05dc19d0177870685df⟩,
⟨360,0x19ba07a83c01d00d804402000fe041,37,0xc32105a185c70104a71bfe0b8812a8cf41bb6361c5d98bb4177405a02918494093c07583c405c81c1834747090e0d0bbe38046ff0a1c003617703e300ca19b82f4467405de⟩,
⟨470,0x1b607b039c1ae0b805b82c810e036,3,0x143045188d4⟩,
⟨597,0x34df9ba11883d41e20a804001fc082030,44,0x137811e83df03a1075c1510077048006d612541f2853803ac361c6ae85c8000634685be8bd10aa615783de8df7093c3474709001b0a4612502ee07c619d038346498c7f1c0437fc6440cb4198417782ef8cdc⟩,
⟨739,0x34df9ba07a83a01b008804001fc082030,28,0x2501cc030b8caa10682ed012a8c7f1c0437fc2e40003019433705e88cc2191015542af07bd19d017783d50d481c2438342ef8168⟩,
⟨738,0x19ba07a83a01b008804001fc082030,27,0x27003fa07bf1b080e841d702e2072c0b8c2918494093c17702e407c60194154c00d8d1d1c2415783de8ce80bbc38342ef8168⟩,
⟨739,0x34dd9d105401d0082031,13,0x27501b813342018e121c1a177c04d000305ea0ac800d85dc⟩,
⟨825,0xf502080e807003601880b8052014,13,0x45604e2103006e00031c241ea82af07bd19d0177870685df⟩,
⟨825,0xd3703d41e20a804001fc082031,43,0x36144b788d40a0a2e6823e83e608080ce4428034706a615c01af837606e413206fa83a40aa40b8c17a809a056417702e400031a3a384800d8b7d17a21ea865a0cc219b815783de8ce80bbc38342ef84ea⟩,
⟨861,0x34df9d007b03c41d00e406c035c18c08803e8168088041,20,0x18781cc0412826e0c2e0b480898def0bbc17206860e121c1a177c00d809c0d4438086ff8003⟩,
⟨864,0x69bf3740f1074039c1c80d806b82e016008803e8168082019,34,0x42489d2075c07a00128024001c0bfc0db0617104a35686490bbf19541cc013705de1a18384870685df0036038004e011c0d4438086ff80030e8e1d7847f85c8⟩,
⟨873,0x66e81e20e106c02e81700b00440104030010,11,0x1fd05df89d2041032a82ef05c804340b446f8001b⟩,
⟨360,0xcdd03d41d00d804402000fe041,64,0x10a22c586cc890512aa24f84120770014a208c4e786170b6616f0373812905541cc01b4821a04960b4415a036006ba23fc649811c18fe1a8870107471bfe0ce427502e202d0154c6f805c80006343868e801b01942f445f68ac119101d7865a0cc219b81b482aa855e0f7a33a02ef07aa1a90384870685df⟩,
⟨360,0x3d41d00d804402000fe041,40,0x1b0e075841a051d020c125026482751926027063f86a21c0403702150dff080237cc0b405550abc32d03de8c88198433a03d50bd116fa33702ee05de0b90000c6a40e121c1a177c3e300ca⟩,
⟨738,0x6b241d00e707083601920b8044010405a029,10,0x49e0bba186232a820708fc0ebc17782e4042a⟩,
⟨825,0x1ac907883a01c20d806482e0110041,6,0x4168bba186232a82ef05c8⟩,
⟨738,0x19bb074036011008003f810407e030,51,0x32b447a868e0f7a195c25a875b08f0040c22187880672071c01f018b0eb032d01710b8508be147424505290bbc17207060d1a1a8a32a008307a319c237d07008dfe1438006c06e00031c0437fc6f984950854100406505dc1a3a384870685df⟩,
⟨861,0x19bb074036017008804001fc082030,39,0x1a3825a84901056110c3c40bba067217207060d451c0237f850e001b020c000c3d18e021bfe37cc65684970f8c1778654045f08e6125817104950854100406505dc1a3a384870685df⟩,
⟨162,0xcdd83a01b008804001fc082030,38,0x6878d020408028814b828c079008d005c851d170a0d7422f833708e613b824b036c05c41b1024a8e0201b810a86ff84010e7c37cc2ee05de0006346868e0d1d1c2438342ef80ca⟩,
⟨516,0x66e817204101f00dc06403001780a404201c,15,0xa5c14602a6079002e40018d1a1a38384870685df003614ec5c285de⟩,
⟨738,0x6b274df9ba07e83a01b00c902080a4042018,10,0x2160cad191a1cc036902aa058217781d0801b⟩,
⟨861,0x1ac9d37e6e81fa0e806c02b811004101800a404201c,25,0x7ed13762c686b40d5d0650272837782e905b40bbc05f02e201dc17200018d1a1c2438342ef8ce20f4c0eb81d0801b⟩,
⟨864,0x6b241d00d805c822010007f02080c005e029,22,0x28f035d04080cdc277049606d8122824004910bb81f1824f0d1d1c2438342ef801b014414ec5c285de⟩,
⟨930,0x1ac9ce8e6e81fc0e806c020008203e01c00c005c029,21,0x4303160b883a380ee01fe11f02398497092c0db068d001b092a177068e8e121c1a177c06e0003⟩,
⟨738,0x1ac9d37e6e81fa0f4074036015e04101800b4052021,21,0x8890b741cc03ab09bc19b00ba405c02ef05c417782e400ee000634687090e0d0bbe0eb81d0801b⟩,
⟨738,0x6b241d00d805c822010007f02080c0052021,53,0x1c90f1007a04df89040f7c366449f0828138e195c08107bd05c4214422c047a0a88154c1ce03a1075c17207060e011bfc28700b40df7092a17705c10ce201b837fc077051e0a520e881b0053b01441f1824f0d1d00362e142ef00031a34384870685df⟩,
⟨738,0x35920e806c02e411008003f8104060029,21,0x2a6012e0cdc142836505c40d4c1d1036001b8177000187c6093c34747090e0d0bbe006c051053b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨864,0x6b273a39ba07e83a01720a8044020008203e01800a0038018,45,0xca916581be03d58a77097e32b41478c8d0e600a5c36903fe05540a9c15302c105a017207060d1c1c0237f850e0df008060f945c285de075c0e841b6001b09dc12441ec8473092c125429d85dc1a3a384870685df⟩,
⟨950,0xd37e6e81fa0f207603a01ae08c04402000fe0710300104060021,29,0x3a30e0a1c0c63308540cec128c31c86170b7432102e40d451c2438346ff83ae195a177825f87301c0237f850e05dc0742006c70605df⟩,
⟨950,0x3593a6f07e83a01b00b1056822010007f0300104060021,26,0x6de87211bc632185958c7f076c1e204b28b2d137633881d70cad0bbc12fc3980e011bfc28702ee03a10144006c70605df⟩,
⟨738,0x1ac9074036017208804001fc082030,48,0x18fe321838f87211bac1fcc3fa03b6097e32b41ff073006500ba416d036009220f6423983a1075c12581b604940a520cd01f2840305c417207060e011bfc28703e300ca093c006c0510b850bbc125429d85dc1a3a384870685df⟩,
⟨516,0x74036017208804001fc082030,24,0x40811f027704960a520cd028f0403072c37fc70102e2170a14ec2ee05de0194127868e8e121c1a177c00d80a2⟩,
⟨494,0xd4e66e81d00d805401fc0c004101f00dc06403001780a404201c,34,0x4df886b1ba81e305cb072403dc0a3030b01f8052e011c15382a605a00f200c300b90bbc172068d0d1c1c2438342ef8a1c0bb837c021500dc00060e8400d8dff⟩,
⟨685,0x1ac807803a01b008804001fc08203e01800a4042018,50,0x482085a1aba24f024d0ba5177410f0392056c0c2c124015687880bbc17207060d1a1a8a352c7008dfe1438081024a83ae0e781f18065095b054e0cdc6f80b1b05a0124423e04960bb810a86ff8e02093c34747090e0d0bbe0e84051001b⟩,
⟨276,0xd6403a01b008804001fc08203e01800a4042018,48,0x14f4141455c81141b18361c4aa8369172e2ce04dd8cd8055a256c1ad8b1b054e0a9816805de0b9037c010202680742125c2b084910a3c07b823e033709dc1258215073c0f8c177005100ca093c34747090e0d0bbe006c6ff8e02⟩,
⟨276,0x6b201d00d804402000fe04101f00c0052021,49,0x87a137e110c6ae8dd40ad82c6c5e30b97176c061c19402fa063802e802182da022814780f7049108f80cdc27704960bbc172068d0d4b02d0081021500dc00060eb81d080a20e7837fc70107c60bb8127868e8e120036032870685df⟩,
⟨494,0x6a701e80e806c02e015e0a805002440c004101e00c0052019,24,0x134c18584de0433176c1e3013c82fa063802f405d809a0bbc34687090e0d0bbe287000d85dc085403700018dff⟩,
⟨212,0x35900e806c022010007f02080c0052021,64,0x155030585038b99157223ec287050b1baa37500a78d87176c2e94392061605781dc045000d101a80d1815302d203dc23484288b1b08f2154c230051e073812281a985290ae0045039e0dff1c0417782e40e011bfc28703e300ca02d0127810200dc0006125421505dc1a3a384870685df075c0e84051001b⟩,
⟨276,0xd64e6e81e80e806c02f816e0a602080d803c018,14,0x6c38dd90a1c2e3c5c90c8d11401b481a302c105a417782e4001b⟩,
⟨184,0x1ac9d3767473740f4074036017c0ba02080f007403601800b805201e,26,0x728271030802fc05c004301340450469047d0a86118028f05c81a34384870685df1bee10a806e00031c201e6867107a6⟩,
⟨229,0x6b274de0e806c02e011004101800a4042019,10,0x19c82fa05d20bbc07700031a34384870685df⟩,
⟨184,0x1d00d804402000fe04101f80c0052021,47,0x35c04b708311516228425f8c8d10a01cc0369034605540b0416900e501dc02e02a9839c09140d4c29485700bbc17200018e0c1a3438046ff0a1c02d0127810204950854177068e8e121c1a177c1d703a10144006c67100d4⟩,
⟨229,0x3593a6ece8e6e83f819007e83d01c20bc048820008203001780a4038018,24,0x7601dc03c40be510d429dc58d82a705a0172070605df1c0237f850e001b0bb837c021500dc0006124465685de⟩,
⟨184,0xe806c022010007f02080c0052021,45,0x87a13762c6c221832801740b680728de11ab42f185d98cad0e641cf01ae8491066e15841d10497092c02e03d30ce201a80e841d705dc0bbc17200018d1a0f8c03280b4049e1a3a384870685df00360288102042a⟩,
⟨184,0x74036011008003f8104060029,18,0x4b82a6066e0a141a9836506d802e006e042a0bb8000c68e8e121c1a177c00d80a2⟩,
⟨212,0x66e81e80e806c02a010007f02080c0050020,27,0x234808a03fe05f0154c1b2847308f20f641f2848a06a614a42b8037906d817702e40e021bfe100c24f0d1d1c2438342ef801b⟩,
⟨229,0x67473740f4074036015007f02080fc050018,17,0x8d2022811f81f2848a06a614a42b805c8080438086ff84030a880b4015a001b⟩,
⟨276,0xe806c02dc11008003f8104060018,47,0x19d825188f40c72126c30b878810560aac6ce09151aba375c6ea0dd9171e17782e40d45075c0b4064686d2058238086ff84bf0e600aa87008dfe14381770201849e1a3a384870683a101a802e00b400ca0144006c70605df⟩,
⟨229,0x74036011008003f8104060018,46,0x53b871e17760a9c2498334092e148029c011401ca12fc64687300da4151015502b405820b402ef0e0c1c0237f850e05dc0f8c37c010204021c0437fc201849e1a3a384870685df075c0e8406a00b802d00328051001b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨276,0x74036011008003f810406e030,47,0xed81ef07f408e62ecc24b0493092814a42ef05c80f8c08107010dff19c838001d704bf05f40ba47008dfe1438100c24f03a1003638306fd854406500b6016d00d4017005a006500a2092a0bd407285dc1a3a384870685df⟩,
⟨276,0x8003a01b008804001fc082030,52,0x14b81c5c53b8c86094e1e204df86170fe835986ea082b0e422ecc5db0bba177617782e402041c0437fc6720e00075c0ca016c02da097e0be817480e51c0237f850e05dc0806127868e8e121c1a0e8406a00b802d00328051001b1c18177c2918114⟩,
⟨162,0x3a01b008804001fc082030,52,0x120807a042881c9127c11f81ec80de0c2e1e2024007bd0a7e32a865681140a8812fc194049505f40ba416d02d805ea03941d083ae01a833907000402080602e0051049e0bbc17200018e0c1a3a384870685df1c0237f850e001b0bb81f180650168⟩,
⟨184,0xd37e6e82020e105401fc092041,28,0xc52148c17f0526056815342a4853f0226000c6860e120f4638086ff87bd195a38343c40caa0bbc38302ef8e011bfc287000d85dc⟩,
⟨229,0x34de0e807083601920ba0580244110041,14,0x4d407f41ad0366c4168831139217782e40e021bfe339070005df⟩,
⟨276,0x1a6f080838415008003f8124082020,7,0xe5c05c0cad0bb8177870685df⟩,
⟨276,0x1a6f07a03a01c20d8054028412208003f8124082031,26,0x1206a2036c084410404c906ea14ec5db01141bac35984d403ae0bb817780018d0c1a3a384870685df09ae38086ff8268⟩,
⟨494,0x1ac9cdd04001e20e807083601740b00500244110041,19,0x1b646e806d216d032345bf871f19302e586eb0dd20e441fd03f989d20bbc17202ef873d⟩,
⟨516,0x69bf37410007403841b009104402000fe041,39,0x153015184d90c52027c1cc82fe0d440ad01bc854d0a92132c3c401ee1c1834746a58e011bfc28702ee0113000638086ff8d0c1c2438342ef801b0228185c07284d709d402880b400ca⟩,
⟨276,0x34de10007403841b009104402000fe041,35,0x375838f8c8d0fe81fcc36909d20a9210ac2660401040817782e40e0c1c0237f850e001b0bb81e8c7010dff19c838002ef873d0228185c07284d709d402880b400ca⟩,
⟨276,0x1a6f07403841b009104402000fe041,22,0x200842b017032a808a061701ca17787060e011bfc287000d85dc019413a826b80a20f46339070005df⟩,
⟨516,0x69bf3760a80480124082031,26,0x21487470192042c15986a2043413b42a30549088e08f021504cc080217700018d1a1a4e384870685df003638086ff863e⟩,
⟨685,0x69bc1500900400124082031,24,0x4a0bfc35102d10dbe08681278379074237c010201b9022617702e400031a1834747090e0d0bbe006c7010dff⟩,
⟨276,0xd3783a01c20d804402000fe041,46,0x5318c840e541c4c6600b7e16fe32ec6640b4d16d02d9c64c0dbc1b9e37606d88dd11b3836746cd0d99105a2e1461883390c2e0ab4655078c09c0045039e85dc0bbc17203e300ca09d4135c0510e021bfe339070005df⟩,
⟨738,0x359210007f03c81e20e806c03241740b00540244110041,18,0x2e788fb16fc33205b40c98170a373c6ec0dd1177436746cc882d112227282ef05c8⟩,
⟨820,0xd6482d81500710308104074031,15,0xf7c593052008f404382a204cb0bb8000c00d84d7090611bc202041e⟩,
⟨825,0x33740a804c01c40c203b,3,0xc7415a0552⟩,
⟨650,0x6a742000fe07903a01c00d806482a01100800390184082031,41,0x38401481a2014502f517740b485c286951a0604381d206e01bde0cd022f045b09960ce423784830f100b882ef00031c1834f47090e0d0bbe38046ff0a1c0036177027504d70d88380812a0ca8⟩,
⟨738,0x1a9d07903c01d00e006c03241500880400184082031,25,0x657138e0e082e98312191a0b481d20df60dc037bc19a04cb06721e2070605df1c0237f850e001b0bb8380812a0ca8⟩,
⟨861,0x35921f807a03a01b00b704001fc0dc041,12,0xdaa1b483d58c8d176a2e3c5c285de1a96384870685df⟩,
⟨864,0x1a420bf02d810007f02d80d806202c,5,0x458090a1b8036c06d4⟩,
⟨873,0xd21674416c0a802080d806202c,4,0x81e11602010520⟩,
⟨650,0xd3783a01b00c904402000fe041,59,0x124137018205a437bc1b4809c0d440d801ae87730a882d941ba037908e01dc01d7055a1b9e376048a86e70abc36746cc87bd105a24f866c09ca05c40a282ee05de0b90000c6860d1d1a963848706801b0f8c03280b404ea09ae1e8c7010dff19c838002ef873004a802886540114⟩,
⟨276,0x69bc1d00d804402000fe041,52,0x6fa28586488b9216c42d6c47e885418c019d866c068a0c3e1a383c607bd0d62323415484cb02501a8836902aa05680b0406401130d92185c14502540e6032a008a0ce41c0438006ff85dc0bbc17200018d0c1a7a384870685df0036032827500a2⟩,
⟨650,0x1ac9d37674016c0a80308154082019,10,0x1f302f0021c000c6860e121c1a177c00d82f5⟩,
⟨861,0x3593a6e074036016c0a80440104074031,20,0x3dc0c7011007320514094026404cd0bbc13a826b8df30564006c3c604e40bb8177c35104d0⟩,
⟨864,0x3593a6e07f03c41d00d805d02c01500880400104076019,16,0x3dc0c7039903a1075c1cf01bc85520bb8177868e8e121c1a177c00d8df3⟩,
⟨884,0x19d011883c41c20b0048822010e010,3,0x1fe411009d2⟩,
⟨360,0x6b241d00d804402000fe041,53,0x39419b01ef430b026e10d60d64024832f0654066c05383120e640dd06e70dd71bb22e3c08983a41bde0d7412804c8099a0d8064686a20bbc17206860e121c1a28703e3016809d4135c36904d00f1813902ef809a00060bd415901140036032805105dc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨864,0x4621f907403801b008804001fc08203a,54,0x3da8b670cb219244b48523120a19581b90c6310a0035419b893b111e29701978dce1b3821ac6eb85de0b90343868e8dfe09d4135c6f783a4099a272830b00c805f40ac80018d0c1c24383450e001b1c0405a03c604e40bb8177c2640114019402886ae8d68⟩,
⟨893,0x19d00c8034016009104402000fe07d0308104070014,18,0xf4090503842140195034706a60dd82af05dc0b90343868e8e121c1a177c1d2001b⟩,
⟨919,0x1a6e05b02a010007f02080f0074031,17,0x40c08ae0f981af83721a3a384870685df05ea0ac82a184d7074813342ee001b⟩,
⟨864,0x23107403801b008804001fc08203a,45,0x851163424144ab096014ce0cbc19b8397172c33603de837d06c01fe46ae85de0b9013a826b809a05ea37bc26689ca0c2c032017d02b2000634307090e0d1438006c70101680f1813902ee05df0990045006500a2⟩,
⟨360,0x7403801b008804001fc08203a,42,0x32c83800a460c6033a8c630188337864a0c87111e22446cf03600c2c032017d05c80006343069e8e121c1a38046ff0a1c05641b48268078c09c8177c701016809900e9026680ca0144177008a001b⟩,
⟨360,0x3a01b008804001fc08203a,29,0xb7f19302da06ec8dd31ba01c883f98b9706e8088065509d20e7a05a012804c8099a17782e404ea09ae1e3027201140bb8028806505df⟩,
⟨162,0x1d00d804402000fe041,38,0x3d5856b19301bb46eb07220fe81fcc4e902fa06380e841d7073c06f215482a3854d02d01e3015904e41be6045026b84ea014403282ee05de0b9034746a58e121c1a177c00d87c6⟩,
⟨202,0x7883841b008804001fc08203b,56,0x53813cc2b58b850dda2efc39107f30140065c4e009d2060600bc021842a07420eb815a061608060e586fe8df41c0438006708ce2161833386680ccd188217782e400031a1834686a58e121c1a177c7008dfe1438006c2ee076c014415402a685470aa41b482a4873d⟩,
⟨276,0x34dc0a803881a008203b,13,0xbd0568100c2720df30bb8000c68d0e121c1a177c00d8552⟩,
⟨360,0x3c01d20a804001fc08203b,37,0x54c05461364314849505fc027c17a82b4080210ac30b86a2189433907010e000f4637fc08a00031a1834746a58e121c1a1db02a4854d0f1038302ef8e011bfc287000d85dc⟩,
⟨160,0x1e00e904001fc08203b,36,0xa980a8c26c8629003e028024a8303036c0bd415a0df40c262c5058881680f1017780018e0c1a1834746938d4b1c2438342ef8e011bfc287000d85dc0ed815343690549⟩,
⟨160,0x1b008804001fc08203b,19,0x1cf0700072d01942c306680ccd014015482ef0e0d0bbe38046ff0a1c003617703e300a2⟩,
⟨202,0x7883a408203a,27,0xc0c2d70df60578044430b0e021c0033883d10b0c1880334066685de0006343068d0e121c1a177c7008dfe1438006c2ee076c⟩,
⟨360,0x69bb3a20fe03e81c408203a01c00c004800c,8,0x8c012000e487c20bb8384870685df⟩,
⟨407,0xcff04001e60d8068028010007f03e01c40d006002080e806002c,24,0xcac1bd42570b31092011ac2300d4519c432d86648cc1093c3474709072d1c0237f850e001b0bb81ef470685df⟩,
⟨407,0x33740f306c02a010007f03881a008203a,52,0x1bc036e864f072118b81dc032b040b0206065c3de81681bf4150c01f02d013921c9001800be01b810a81d083ae0c2c100c1cb01110e5a12782df04e41c0432d86710cde199233043d105de0006346868e8e121c1a177c7008dfe1438006c2ee07c6⟩,
⟨668,0x6a774819fdcdd668c2000d806b83501a00a00488220100071030010405a029,20,0x12221c5c54588a10cae0d1823e8103069611b42ee05c8000634747090e0d0bbe10a83990e02⟩,
⟨360,0x69b81b00a804402000fe041,63,0x14105c807560a360f281e4049108c00a706568ce80f7a12f035881680a861cc864686a2007c0b4816806d20786380801800bd01fc037021503a1075c18582018396022237dc24f05be09c817200018d1a1a3a384870687c6188c065c3c400ca1c1838046ff0a1c003615142ee00a00ed8177c2ef00a2⟩,
⟨668,0xd37836015008003f81c40d004902080e807002f,36,0x1bc036e85f087210a7e317039806570ee018943470561075c12b825d84a6092c0db0248048a0900177868e8d450f8c132c08980031c0437fc6860e121c1a177c00d85dc⟩,
⟨675,0x36015008804001fc082038,66,0x86814d0e60228c5c908fd0c4a323425306d20ade1b60469064a08e2148c42889cd0a520e841d703fe0cae12581b28553020611cc23c83d90538172068e840208561e8c33c06760946132c08980031c04343030b8c46032e15142ef076c1a8a38487068788019402800510e0c0bbe38046ff0a1c003617706ff8168⟩,
⟨843,0x34dfa42cff83601ae0cf05b822010007102080d806002d,30,0x39d090d0e602d0424f8c660a1c35605078d850296053446908590cae11f8081846d000634747090e0d0bbe006c6ff88fd1724177845185c8⟩,
⟨360,0x1b00a804402000fe041,64,0xe14319862e07300cae1a3815503ae095c12981b6049009140f641a588a3172423f464684a70da4151029182c10aa614e029202f80a6e0a8c33b04a30804132c21581131c04185c3d18dff02d031180cb85c80006343068e8d451c2438343b605450bbc1e2006500a0014438302ef8e011bfc287000d85dc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨407,0x1a6ece882000fe071034013408203a,10,0x2480460095c040c0018d451c2438342ef84c7⟩,
⟨407,0xd3767473740f306c02000fe071034012408203a,36,0xdea32b42b0872d139a12581d483a1075c1250294849206c2149029186590cac065c33a86780946131c2ef0d1d1a8a384870685df1c0237f850e001b0bb81f1866f0ce2⟩,
⟨160,0xd804402000fe041,28,0x6060b482d70df61bde065c700061316262c440b4078801941514050076c014417787060d0c1c2438342ef8e011bfc287000d85dc⟩,
⟨162,0xce804581e60d904001c4082020,21,0x3890d12029029180c419bc34f439e872b04d234307090e0d0bbe026800182f505a437bc00d86cd⟩,
⟨162,0xd3767401b208804001c4082031,59,0x214426a814b1360234032b87bd184a115c1c1026e191a04387010616186e35e06bb88170144340c22d861315e011bc24185be0b90287039d03791a3a1cf82ef06d207221cf469e8df50b5c13a80248023054809a46860e121c1a177c04d000305ea0b486f786cd07521cac2ee001b⟩,
⟨360,0x33a00f207882a411008003f8178082020,41,0x39419b018583de8c3706fa35dc40d881710282bc02e40a1c0e742f702d70d0c09d4127804d000305ea0b486f780ca06f234742ee001b0e7c177834703891a7a384870685df0d9a1cf439580a0⟩,
⟨407,0xd7b6a741fa0f907883a01b20b805802000bc020,10,0x6eb0ba91b9a32341ca0e020d9a1cf43958cd8⟩,
⟨407,0x3f41e40f106c82e016008002f0120082020,28,0x137a19586e58c3b186e18580cb8cd81bfc287039d06d2072203281bc8d1d0bb8006c39f05de070234f47090e0d0bbe1cf439586cd⟩,
⟨675,0x67401f80d904001fc082020,17,0x35306ec0ca82af02d90f7a177068e8e121c1a177c366872b05ea0b486f7801b⟩,
⟨167,0x19d003f81840be05a02080d8048017,20,0xd2603440538d030654029035c83590006384870685df1c0237f850e05dc05ea0b486f7801b⟩,
⟨360,0xd3767401e408804001fc082036,34,0x5c283e6032e05a005385de07221cf469e85ae01ea13a8134809a00060bd416f02d21bde1b34686078c0144127868e8e121c1a177c15183a90e56177000d80a0⟩,
⟨407,0x674010007f02c010406e020,16,0x6540cdc13583720bb8343068e8e121c1a177c04d000305ea0b486f7801b⟩,
⟨167,0x34dd9d004402000fe041,47,0x37386f109bd18b61ba832b0ce219bc0e481c08168014e065c66c02a301941e3005102de04d20bd404d04ea05a412786f780031a1837f850e073a06f2347439f05de07220ea42ee001b0e7a1cac36680a01a7a384870685df⟩,
⟨360,0x33a226607982e816e0b005482200c205802080e0040019,21,0xd771132204c152061304d2032004d05c8000634307090e0d0bbe287000d85dc15e017786608cc9⟩,
⟨360,0x69bb3a20f3054822010006102c0104070036,34,0x2af07bd06ec2f1c2b8022409f01e043c604c7055005a04d983770b9038046ff0a1c0e740de41d48d1d1c2438342ef85dc00361cf857805de19ba2df0291851e⟩,
⟨407,0x4cc1a907983641740b705802a4110041,23,0x258048288711396297050f88a010aa36b86ae08991ac835e46bd8d770b901cf439d072b003633046648cde⟩,
⟨360,0x69b81e608804001fc082036,50,0x59184b61b58131c3128abb143e1dfc30980ca19361db043f08cc1102204c0cb82c90aa60bd429b816811a0147829185c81c0a38046ff0a1c0d9a1cf439d037907523474709073e15e01cf0053801b0f8c177039580a01c1a177c2ef07a2⟩,
⟨360,0x34dc0f304402000fe041,33,0x224178e1e043c607bd098e13a81bb837306c214900b40cdd0b9038046ff0a1c06f20ea468e8e120e7c2bc039e00a700361f182ee072b014038342ef85de⟩,
⟨407,0x34dc08804001fc082037,43,0x2f946428b3818f0378058d8cd8175235e02488ce80f18089040b847c0ac21ef426384ea06ee0dc81b983610a4817201bc83a91a3a384839f0af0162205a02ef073c014e006c3e305dc0e56028070685df⟩,
⟨675,0x1a907e83e41e40f1074036416e0a9,15,0x306c5540cc0156831f05cc8ba9178e2bc06bb8d781af8375c6bd0ce8⟩,
⟨680,0xd37674410007f02080e0060020,9,0x47c09140d941b605dc1a3a384870685df⟩,
⟨843,0xd3769033a22660d483c81b20b704001fc082038,49,0x3810cf8196433a8c630d442d1c2d9888008e011f42b8035e06be0dd82af0cf40f7a0a8c3c604c7055035206ff0a1c0e740de468e873e07220ea439e86cd1a7a38486fb8b110bbc234039e001b0f8c17703958e0d0bbe17206ed0d77⟩,
⟨862,0x19a313303e81b208f04001fc082020,19,0xe0432c835918c60d1842a08500b9034f47090e0d0bbe1b3439e873e0bbc1ce8395801b⟩,
⟨862,0xd3703c41740b004402000fe041,46,0x15381c212c007a0482835e10e21efc67a07bd0546343839d0df0102a35e46ed0d7705080b4817a834b0a860de41d48d1d1c241cf840b8af0162217782e4073c0f8c17703958e0d0bbe1478291819702d0029c050001b⟩,
⟨338,0x69b81740b004402000fe041,72,0x17bc2de837507bd0cac2e6464e050b0382072435105021426016006b00d508c00d18153048a06a6127c0a9036c098e1e201af02d205ea14e41df82840696150c0018e0c1a1c38046ff0a1c06f2347439f039107521cf43668d3d1c24148c468051e032e36086bb8de01af0205c5780b1102d017782e4073c014e006c3e305dc0e56028070685df⟩,
⟨360,0x69bb3a39ba05d8200082020,10,0x29b836a0aa6135c2ee0d1d1c2438342ef801b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨167,0x1a6e04402000fe041,16,0x2a426cc0b4073c014e0ea42ee0e0d0bbe1f1839f05de0e741cac050001b⟩,
⟨338,0x4001e80f207883b01d00de06b834019e0cd06302e8160096048822009c041,18,0x6348acb170a1fe83378baa1aba372c0a60dd61aea2d6c5b38b4e0bbc000c42a05c8⟩,
⟨160,0x4402000fe041,48,0x1dc0aac275015219b031803c3078c0cec1a28312861f0d1c28546128c8e05521ef40938c8d0d4404a036902aa05820b40064063e19c8380830d0e001bfe029c39d073e0e561b3405005de0006343068d0d3d1c2438342ef801b⟩,
⟨167,0xd37e6e81e20c80588244082018,9,0xee055613a80018d1a1c2438342ef801b⟩,
⟨407,0x1a6f04001fc0c2041,56,0x2420dec37501c017ca2e145e60de0175437306eb0b67169c029c63006760d14187c3470cd805521ef40938c8d0d4404a036907860f180aa816082d0035803202d706c90c2e20ec39d073e0bb817782e400031a18347469e8e121c1a177c00d81bb014038007010dff⟩,
⟨448,0x2000fd07883a01c20d006682c0140060,6,0x6de87211b9e31705ae872b⟩,
⟨681,0x1f108003e41d00e106b8340140060,5,0x71f1b7a37586e78dcd⟩,
⟨843,0x4001fa0f207883bc1da0e8070835c174041,9,0xdd6163032485a48cb419802ce02ef05df⟩,
⟨822,0x69bf348100078835c1740b0050024410007f02a8104074018,41,0xd5d1b7c21a03908657054e1ba813d83360ab41550358055e0f7a0d2c3b80b6716d00aa44e900ca0bbc35207090e0d003638086ff8ce41c00177c3958730032e027008b80030c2e20ec05005c8⟩,
⟨822,0xd37e6e816009104001fc082018,60,0x1bc004424881e81680212033785d71b9035746dc8dbe0e44319833b04bf0946132c31c8788066c1ac464686a20da4082015a02c105a038306a28e011bfc28702ee07c6037620f042108380e5637c01340113000638086ff8d0c1c2438342ef801b0170185c41d883a014017203980197⟩,
⟨668,0x1a6f07802a010007f0248104074038,44,0x3c4004425d86a20ade1b6032505230a52125808184730cf00f6406f04a30538132c68e8d450376028039581970226000c7010dff1a183848706842b19c838003d186390f1038302ef8e011bfc287000d85dc⟩,
⟨862,0xd3783c015008003f8124082019,31,0x15302fc874709b2032408582fe0d44125427685460a920a7031c87880006383068e8d271a96384870685df1c0237f850e001b0bb838086ff82f5⟩,
⟨864,0xd37e6e816009104001fc0b4041,51,0x36e45a7872119681ba862f855a0cae157813d87bd06961dc05b38b6806500aa416d03ae05fe02a00120117191a1a883690d0c1c2438340dd8e021bfe1cac05c009a000627483980197199a0d7819b0617107620e805005c80bbc339070005df⟩,
⟨874,0x34de10007e03c41a00b005002000fe05b02080f0070014,33,0xb7e170a37443af02a9178c372c04c0b6716c41ea81e084f00ee015542ad07bd000635207090e0d0f8c38086ff872b0e60065c66685de19c838002ef86d3⟩,
⟨883,0x8003f81fa0f907403841b80d005d02800f4060,6,0x3d78dda192c36e4390872b⟩,
⟨887,0xd64e6e82000fe07e83e41e40f107403841a00b005002580c005b,17,0xcc016ce32c06dd82a9140a1c5c63f86dd190c29dc1b9872b0db00ca01ac033f⟩,
⟨822,0x69bf3740b004882000fe041,30,0x2af036a0f7a0ddc36d0360199a27481af02f501340cd805c0617107620e82ef00031c1a1f1841e00a00b9038086ff8ce41c00177c3980197⟩,
⟨862,0x353a0f1074038416004902080f4028011,19,0x37805f28dcc18c031705ae8ce80cae1ef4033055e0ac20f000018e121c1a177c65505de⟩,
⟨864,0x1a6fcdd03c416008003f816c092041,37,0xd0408b8090c051835f06ca0dc81af016b05ea026810d02c10dbe0d600018d0c037602803620e021bfe1cc00cb837907420cd868e8e121c1a177000d8ccd0bbc339070005df⟩,
⟨874,0x1a6fd2103a01b00d7058029812c090040012408203c01c00d8040011,18,0x284845804860ab41af83650bb8177868e8113000638086ff8d0c1c2438342ef801b⟩,
⟨862,0xd37e6e81e20b004001fc092041,54,0x32c8c6319e82d745a70ddb1b9a195c5df80660a760efc1b5052306e40d7810d02d10048027064686a20da40d800018d0c0f8c06ec41e0840014017207010dff0e5637c02a20379074234747090e0d0bb8006c4c6833619541cc00cb8ccd0bbc339070005df⟩,
⟨864,0x34df9ba07882a010007f02080e4040011,27,0x95406a024f1bde0b485d682f5085414ec2e40e021bfe1cac1bc8d1d1c2438342ee001b19541cc00cb8ccd0bbc339070005df⟩,
⟨864,0x34df9ba07882a010007f02080f0040011,21,0x700654022c1a9824f06ec0d941b005c8000634306870e021bfe0de468e8e121c1a177c2ee001b⟩,
⟨627,0x3a015808203f01e00d804802000f0064028008,10,0x68180a304e605ac0018d0c1c2438342ef82f5⟩,
⟨222,0x1a6fcdd03c419209004001fc08203c,39,0x268139835301bc1aa01bb035f0d4437bc01282f50dbe37b8103021a06c00dc82e400031a1806ec05006c41be00de41d08d1d1c2438342ef85dc00362bf47010dff19541cc00cb85de⟩,
⟨864,0xd37e6e81e20b004001fc082010,66,0x58d049112ac03fc5cb81e80e9a0da40070b5306d80a4c2f38a7706a61a886f7816b004a0cb819486df1bdc081810d05c8000634300dd80a01c201cac6f8054406f20e8468e8e120bb8006c4c68ccd19c8380057e8e021bfe32a82ef0c310e60065c14285370780158423983370f7a157806f061706bc0cd870685df⟩,
⟨874,0x66e81e80e806c02a010007f02080c0040011,11,0x14a4115036c01a80de468e8e121c1a177c2ee001b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨580,0x69bf3740f105802000fe041,43,0x2d4c53b874d065e04006f78244049e0da81b00ce80f7a157819b84730ac203786188afd0c2e0d786668caa0bbc17200018e021bfe38406720e000e561cc00cb837907420cd868e8e121c1a177c2ee001b⟩,
⟨862,0x34df9d1070836015007102080e806c02e0140080022008,30,0x62508f5195a1a3830b874d0f7a05700ae847608f0195c5c280520112040c1f283d90bbc17200018d011c2438342ef8e021bfe38407000251⟩,
⟨349,0xd37e6e810007f0388104040011,29,0x5102ba0a9830b832310820d78115048a06a614a41b6049e04a217200018d01037602803958730032e0de468e8e121c1a177c2ee001b⟩,
⟨554,0x34df9ba05802000fe041,24,0x6520d4c16c036c09c00c8c168821a02ba1e2012203a1066c37c07060d1d1c2438342ef8e011bfc287000d85dc⟩,
⟨580,0x33760a804001fc082020,13,0x48a06d8117c264837506b810a820085dc1a3a384870685df⟩,
⟨822,0x69bc16008003f8104060020,33,0x788093632a857704fd0a3a14a41b60e0c1a3a38487068e011bfc287000d85dc107833903958730032e2bc05898e000bbe177830b8841048808a82e400a0⟩,
⟨862,0xcdd83c81d00e106c02c015209603f810407e031,12,0x15dc32a827e878c0a3a131829485470b90177c57805de⟩,
⟨628,0x66ec1e40f107403841b00ba05802a411208002080f8040010,26,0x106049104e8149058d0288078414745618aa415d62ee05770caa0f2c21002e4045115e017781bd8d1d1c2438342ef85dc⟩,
⟨628,0x1a6fcbb82e816008003f8104040010,26,0x15984c606461e2013a035e066c2c4c12205de1c1838046ff0a1c0036177041e00a00b90339070005df0e561cc00cb822a⟩,
⟨822,0x69bf37797705481c4082031,4,0x5661318191801b⟩,
⟨862,0x6b241e40f107403841b00ba05802a4112041,22,0x64888ee18fe175c5a485dd163432d056188e41ba82ee05770b071954177c41e08401084172057805de⟩,
⟨822,0xd37e5dc1740b005482000fe041,44,0x8d4040c5590657154818d86fd8aee0cec151024d84a305660cd831c83230f100d7830b8b1310822bc02ef05c8000638306a28e121c1a38046ff0a1c003617700500e021bfe339070005df0e561cc00cb822a⟩,
⟨431,0x66ef2ee0f005401c8082008,11,0x6bc22187881c18177c7008dfe1438006c2ee0401⟩,
⟨685,0x1a6fcdde5dc1e20e106c02c01500900400104062021,34,0x6600b620e9a11403de810b191a036c61886a20da413b430b84dd09980e6815685dc1c24383400d8e021bfe384021500dc0802000c6550ccd0bbc339070005df⟩,
⟨864,0xd2167fc1fc0f2078839c1c20d706802e81600a00300104060029,17,0x47e09002d241a58b6816c40aa422805dc1c1a006c395842a195433342ef85de⟩,
⟨431,0x69bc16009004001fc082010,46,0x1d90c3c0db01b502ee86d218fe32341b005440eac30c424a818b020c0ab40d780dc0854100419b03ae04e808682ee05de0006346868e8e121c1a1f180dd80a00f4638086ff8ce41c00177c3958730032e37c8115098d⟩,
⟨150,0x69bc1600a804802000fe041,48,0x170a1474380018618fe117c1b0007d0a8832a861887470eac125422184470ed80eb8040823c01b810a804b0244080217702ef05c80006346868e8e121c1a1f180dd80a00f4638086ff8ce41c00177c39801971be408a84c681af⟩,
⟨150,0x34de0b004802000fe041,42,0x32b86360ccc1d1c33b04a50eb6126c251825a048e094431c878806bc185c5898841012c06bc4c685de0b9038306a28e121c1a38046ff0a1c0036177005007a31c0437fc6720e000bbe1cac3980197⟩,
⟨150,0x1a6f05802000fe041,34,0x2148747033c042c08b83b40d4413b42a484cc07340370215044701dc185c1220401107620e804b022a0bb817200018d1a1a4e384870685df037602807010dff⟩,
⟨431,0x19ba0400104076030,9,0x2f5092a0ad02ee0d1d1c2438342ef801b⟩,
⟨554,0x1a6f07a02a012208003f81a0082039,42,0x5050c661ba819d85c804a3191a1e2036900a7058214e017a85de1c1835147008dfe1438177041e08421c0437fc395849e1a3a384870685df003602e030b8730032e041841d80a00b90000c2750096⟩,
⟨212,0xd3783d01e20a804882000fe041,30,0x19403fe05b40b6006a09bb1378029c66685dc0bbc3390700072b032e127868e801b01dc34687090e0d0bbe041841d80a00b90000c2750096⟩,
⟨212,0x69bc1e80a804882000fe041,21,0x22a0c720a703c400d41c18177c7008dfe1438006c2ee0617035e041841d80a00b90000c2750096⟩,
⟨212,0x34de0a804882000fe041,27,0x9545d407860f1831fc0970c8817a2035005c01060c2e20ec2ef05c80006177c05007a31c0038086ff872b0e60065c2750096⟩,
⟨184,0x34de0a804001fc092041,34,0x5cb83e5199a14a44c5836c1b0002e01d08d501a9e041849f80ee0c7c17702ef00031a3402806720e000e561cc00cb849e09d4025868e8e121c1a177c00d80d4⟩,
⟨222,0x69bf3740f105402000fe041,26,0x4b83d9054c12281a9833708e60f00142836c01bc0e840d785dc0006127827500961a3a384870685df0036035030b80b8⟩,
⟨554,0x19bb080039c1b00c904481fc08203f,11,0x361c2870b8c1734147429485700bbc20f042005c8⟩,
⟨222,0x34de0f105402000fe041,50,0x6e588f30a3a2cd41e4818608d4117c2398496045437ec2a2075607a612540c5818400600370215040101bc30c465507960bb817782e400031a3434747090e0d0bbe06ec05007a30e561cc00cb84ea012c263406a0c4a0c2e02e07010dff⟩,
⟨554,0x1e007202080c0052008,7,0x110c01800031a34384870685df⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨184,0x1a6f05402000fe041,32,0x5b00ca4103021a06a605741b603a11be01004115078801bc185c05c00d40b90383068e8e121c1a177c7008dfe1438006c2ee01bb01401e8c2750096⟩,
⟨212,0x1a6f04001fc0e2041,30,0xce84a10c3c045832b86360cec128c24d86390bb817780018d271a8a384870685df003606ec6ff8730032e13a804b0617108202e02e400a0⟩,
⟨150,0xd3782000fe041,19,0x2c605df8ad915b432a83c600d4131a20e857800b8012c1cc039581970bbc17202ef80a0⟩,
⟨184,0x16c08003f8104060020,9,0x371093c177068e8e121c1a177c00d8096⟩,
⟨212,0xce882d815208003f81c008202e,21,0x52904181478118045105ea0abc05c0379074220e805005c81a3a384870685df0bb8006c6f98096⟩,
⟨212,0x1e20e105482000fe041,46,0x19b832a06e405dc22b8243043437b86f780d40170124458c028815862a905758ae7177e2ee05d60caa1a1806ec4200af00bbc1cac39d0543131a1e580650379074220e805005c81a3a384870685df0bb8006c6f98096⟩,
⟨184,0xf105482000fe041,36,0x2a6142457286d001700d8424f02c104a80be806a00ca0bbc000c6860e011bfc287041e0840131a1cac39d0379074220e805005c81a3a384870685df0bb8006c6f98096⟩,
⟨184,0x5482000fe041,43,0x17a035100131c0401bc028861604340a9805302d105820d4c17a853706d80aa024f04d30f1002e01d0883a108217200018e0c1a02343868e8e121c1a177c7008dfe1438006c2ee01bb014037c06f98096⟩,
⟨212,0x4001fc0e2041,26,0x30b0e02107611001d080f400600e58201849e09c817200018d1a1a3a384870685df1438006c2ee01bb014037cc04b00b8⟩,
⟨222,0x1ac9d3703c41d00e704b0104042018,28,0x10d42c5c6ae8b49059a37546ec8b68140a32481548c8d0da4270016082d00b900eb81d20caa0bbc274839903a90bb80e846f9801b⟩,
⟨222,0xd64e9b81e209604001a40cc0410180090042008,41,0xcbb16d032606e78dd61ab835686ac084a138007a0194000e05b40b6004d00de0bd61d544e90caa0eac1d2039905de0b90000c68e8e121c1a177c1d703a107481cac1d485dc003603280d78df3⟩,
⟨349,0x10007f039810407a021,19,0x61c2b6047c073834686a58e121c1a177c0dd80a00854037020183a40036025805c0003⟩,
⟨222,0x8003f8104060021,41,0x2a601340d4c138849602ba0344277879d0866185870100de031600c068d0d1d1c2438347008dfe143817700dd883c0f1803502ef883b074237cc05005c80854037020183a40036025805c0003⟩,
⟨349,0x364608003f81d40d203b,9,0x54c0eb41d643a087511a963848706879d⟩,
⟨407,0x2fc08003f819c076027,3,0x15301eb03d5⟩,
⟨222,0x4001fc082021,77,0xc50d3413cc5ef8b851798114c3d78bbf1bac37806ed0d5d1ab435646ac084a0c2c07a0701000e0d4417b435707bd0e8202600cb802f02ba1e74276854d0da40c7017d009a07340b8c26684d00564135c27500de01b810a8395840310760ea41d203a1075c17782e400031a1834686a58e121c1a38046ff0a1c003617703e301bb014037f46f9809601701e3006a05df⟩,
⟨349,0x33a0080034019808203a01880a4040008,26,0x19500d104d41d0407200ff005e103c1ae00dc1a18346868e8e121c1a177c7008dfe1438177004d000305ea0b486f7801b⟩,
⟨407,0x10007f033010405c028,36,0xbd409cc00703530a5211cc0f000dd04180f6806a06e004a012781bc8d1d1be62f700b9809a000606ec05002f505a437bc1cb00de0170177004b001b1a18384870685df⟩,
⟨349,0x8003f81a00cc041,51,0x25584ad8a770f7a0cbc2af033707be0d7c236819702ba03282750dfa1bea0c702ef09d205f40c3c01180030376343017a86e0143808601280bdc1bdc02801690def099012781cb037901bc34747090e0d0bb8006c6f980b8012c1e3006a05df⟩,
⟨579,0x33fd9a208003c41d00e105802a012208002080bc050020,19,0x25584ad8a770f7a0cbc2af033707be0d7c23685dc1a3a384870685df05ea0b4800d89d2⟩,
⟨524,0x8003f81c8082028,55,0x1a4c68185e9014609cc00703530a5211cc0f000dd04180f6812180ca0f18035027504c81bf437d40b5817301340be818e030f0046000c0dd8d0c05ea1b8050e021804a012781bc8d1d1be62f706f700a005a437bc1cb00de0bb8384870685df003602582ef00b8⟩,
⟨164,0x4001fc0d0041,37,0x3d106a602900518d04031c00bc20d00dc04181d740ae8d1a1a960de46f9849e1a3a05ac0b9809a000606ec05002f505a437bc1cb00de0170177004b001b1a18384870685df⟩,
⟨349,0x41a10007883a01c20c8058028012206903381680b205602080a4028008,26,0x6ae8dd9109432600f40450001c31fc70105e70d62185834a04300eba17782e40e121c1a177c50e001b0bb81b3406e0003⟩,
⟨164,0x4001fc082029,59,0x15ac14c84ce065409e0068879f0f3c1d040ae80ff0834103c1ae00dc1a9638046ff00ca0f18035027504c802d605cc04d031c0bbc088017d030f0046000c0dd8d0c05ea1b8050e02181bdc02801690def04a012781bc8d1d1be62f701cb00de017017707090e0d0bbe025800d80a4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨150,0x2000fe041,43,0x1d740cb820c0486029018e02fa061e086001182f51bf4132012804ea05a437b86fa849e0dc02f706f780ca072c0de406f078c01a802e06f98096037602802ef00031a1834747090e0d0bbe287000d85dc⟩,
⟨160,0x6601c80c005a02c815808a041,10,0x8b06560bfc1a882f380031bfc287000d85dc⟩,
⟨164,0x1c007403101700b0050010,3,0x346c22d820d⟩,
⟨184,0x8804101880b4028008,7,0x380f000dd0006384870685df⟩,
⟨212,0x74038415c0a004881fc0ce05a02b015008804101880b005000c,42,0x5a98b310dd40ffc0e984691bfe34a869f88721968195870106940d241a7035105c81a5e38487008dfe1438006c2ee04d70eba1d3c3af06d2038027483c605c40f7a171870685df0f9013a82e00096⟩,
⟨212,0x66881d00e106402b814009103f819c0b404101880a0018008,41,0xb53196829dc5370ce2065e38080e086160d4e009006a0d0e143817703af00b8014007004e9078c0b881ef42e307c809d400b001684c5073634307090e0d0bbe1d742e0009601340b4800d8003⟩,
⟨222,0x19108003f41e20e806802e81600ae,6,0x5b38b381b9e2c586ae0d58⟩,
⟨212,0x67401c209103f819c0b404101d00c4050008,42,0x64c09a609ce03500f4084a01bc124405200b8014002680e0002c005a0b481100def0bbc17200018d0c1c24006c3e4072b0b801ef42e30e0d09d4135c1cd84c501941d7413409d20f18171004b05df⟩,
⟨407,0x7403841920a004881fc082031,10,0x64c09a609ce17782e407c80e56170004b04ea⟩,
⟨467,0x19d10fc03a00fe04101c00c8050026,20,0x7880f943d58af0172c32605db0d1c1c241f202b6872b0b8033a03de85c6012c38342ef85de⟩,
⟨524,0xfc86402000f107403841740b00570280122087,5,0x87a1b9c2c686eb8dd9⟩,
⟨467,0x67441c20a004881fc08203a01880bc050008,40,0x22c195c30b8dff001c13341df028315e0074c5db020c032e07a042501c00bb817200018e120e56170067405de098a0f3006f049113a4032826b84ea0f7a1718706878c0b88177c3e40096⟩,
⟨467,0x33a20e104881fc08203a01880bc050008,20,0x16702d9c58c8dce1ace26a00e984910f901ef42e30e0d09d4135c06509d20f18171004b05df⟩,
⟨525,0xcd83a01cc0e106801fc082031,27,0xd2c5bf0cdd16ce2da064c0b971b9c37586e90d681ace35982ef07c60f901e302e2072b0b801ef42e300961c1a177c27504d7⟩,
⟨579,0xd3767441fa0f107403841740b0050024410e028,3,0x100c43809d2⟩,
⟨212,0x1c209103f819c0b404101d00c4050008,30,0x35100111c04185c6ff824303c0037405201d301a817200018e120f7a171870684ea04d0065c4d4020d13a41d7826b80ca0f18171004b05df⟩,
⟨212,0xe104881fc0ce04101d00c4050008,37,0x1cf022c195c23801e00c2e37fc052024303a61b8032086d301a8065c0e009a8041a27482e400031a5e38483e405c00f7a171870684ea09ae03283c605c4012c177c3af0268⟩,
⟨212,0x4881fc0ce04101d00c4050008,24,0x1074207015902fa0e6003502ee05c800361f2039585c019d01ef42e30e0d0bbc13a826b80ca0f18171004b05df⟩,
⟨580,0x1c00900300104074031,4,0x55e0be8398001b⟩,
⟨583,0xd37039812007f02080e8062008,48,0x4340cb803300280cac1ee83070ce207842d744740aa4108221005e30bb81758026857f881c15e037c015784c81be617200018e121bfc287000d85dc0f901cac67407bd0b8c38342ef04ea09ae03283c605c40bbe09102e00096⟩,
⟨597,0xd6483c81d00e105481fc082031,17,0x35e103817203e4078c0b881cac2e00ce80f7a171804b0e0d0bbe177827504d7⟩,
⟨627,0x1a6f064024011207f02080e8062028,33,0xda04340f941278b970226354030b893f0bb817782e400031a183848706801b0f901cac1cd84c904aa33907000e021bfe09102e000ca0f18171004b05df⟩,
⟨627,0x1cc09004481fc08203a01880a0028008,74,0x19500ce07bc1a884a9035b0db0256805c09850f5e29dc2f7065705522fa45a988f918402df85c28aba179837806cd8dda1ba22e846e60dcd1b9635cc6a98b6216ce23c46188273108417702e400031a1c384800d87c60f901cac67407bd0b8c38342ef04ea0736133c6fd854409ae171c65b025519c838007010dff048e09102e000ca0f18171004b05df⟩,
⟨628,0x69bc2000f107603a01c20d806482c0110087,5,0xdcf1b3a2d9c4158c31⟩,
⟨668,0xe604801fc08203a01880a0032008,37,0x6df04341a8812780240226185c13a0273013417702e400031a183848706801b0f901cac275039b0b8e32d8264825519c838007010dff048e09102e000ca0f18171004b05df⟩,
⟨212,0x1fc0ce04101d00c4050008,26,0x127821a1bde0b44169029c1be0132412a8ce41c0438006ff8247048803502ee05c800361700065078c0b8802582ef875e⟩,
⟨583,0x39812007f02080e8062009,29,0x2740b8e185c65b0e00048806e40de001b1be0132440e01bb0e56170027504d70b9003283c605c40f9033a03de85c6012c38342ef85de⟩,
⟨668,0x1a6fcdd03a01cc09104401fc082031,16,0x135008340f709d21c041cc06ff87c80f1817102ef872b0b80025827504d7⟩,
⟨212,0xfe06702080e8062028,37,0xe020c2c07b80cb822000880be815904cd053809a012384c9103806ec06a075e0b90000c50e001b0bb81f2039585c019d01ef42e30e0d0bbc13a826b80ca0f18171004b05df⟩,
⟨583,0x69b812207f02080e8062009,33,0xe020c2c07b80cb822000880be815904cd0006287000d85dc04d0132440e01bb0e56170027504d70b9003283c605c40f9033a03de85c6012c38342ef85de⟩,
⟨583,0x12207f02080e8062009,29,0x1b60410185c0f700e51c041cc06ff8247099220700dd85c80f901cac2e00ce80f7a171870685de09d4135c065078c0b8802582ef8268⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨668,0x1a6fcdd03a012208803f8104062008,25,0x6a20048082036d061703dc03940018d0c1c2438343e4078c0b88177c39584ea09ae0e6c13407300b8002587010dff⟩,
⟨467,0x69bc12207f02080e8062028,36,0x5821a8804d0011017007801ec81d30230044c30b883b0538132412a80e019c838083a387301c0037fc2e400031a183848706801b0b8003283c605c4012c177c06a0247⟩,
⟨160,0xd64e7f81d00d006602a00fe06602d01640ac04101880a0028008,22,0x59c03df16c402e064980a0191a1d583d305de0f901e302e2072b0b801ef42e300961c1a177c27506d2⟩,
⟨160,0x7082a012207f02080e8062028,58,0x6430be118f637801548dcf1b982d9c59c0b3107be02e018181160c2c195870100a0032e07000b980230134088036902b2099a13402ef00031a1838487008dfe1438006c2ee07c80b801ef42e30e0d09d40e6c26280ca01a809a01238dfa0a86074c26b89d20f18171004b05df⟩,
⟨184,0x1d00a904881fc082031,15,0x20e840e05c80f901cac2e00ce80f7a171804b0e0d0bbe177827504d7⟩,
⟨160,0x12207f02080e8062028,13,0x2fa01400ac805c01d30bb8006c2e000ca0f18171004b05df⟩,
⟨467,0x35ee0a80480104074031,11,0x86812786df1bec1b482ee05c8099238086ff84c8⟩,
⟨597,0xf207683a01ce0e106b82e80fe041,20,0x11a62b2058d034b16701e302e207bd0b8c38342ef8c9311fe17206ec8dd419241f2004b05de⟩,
⟨212,0x15007f02080e8062028,50,0x168821a004801980dd061718622d9c04e02550cae2d746e70dd719241a8864686e103a61d580700ce41c041d1c7000dff1be0132026485de00063430709001b0f901ef42e30e0d09d4135c1cd80ca0f1817102ef80d4048802802e00096⟩,
⟨160,0x7f02080e8062028,38,0x63c02550bba332456b8273051037546ea0ac3108006ec4650bb6178c2efc5dc081c15e0035012200a00b901f2039585c019d01ef42e30e0d0bbc13a826b80ca0f18171004b05df⟩,
⟨212,0x9003f8104074031,44,0x16c430c42e384500c2e1d3464680240d44384070102d10dbe38006ff821a03a6091002404190bbc34307090e0d0f901cac2e004ea073603283c605c4012c177c11e00ff0818000c00d840f1be0132422880a0⟩,
⟨627,0x1c20d703f8104074031,26,0x1a58b6816c427483de85c61c1a13a826b80d4192837386eb8c9808a0006c050072b0b801f202ef00ca0f18171004b05df⟩,
⟨648,0xe00540180082031,5,0x2b205f41cc02ee001b⟩,
⟨371,0x1a6e03f8104074031,39,0x18580120e020d2809e40cb8c8d02e6026811006d2056413342680d0c1c24383450e001b0bb80e6c26784c501941e302e205df01b8000c11e041a048e0350139828808a202802e00096⟩,
⟨160,0x3f8104074031,42,0x1bb89a80da40834646883c0ebc3390701029c0e8e38006ff817304e62748144024701a803fc264840c081e114405000ca0bbc1720001801b0f8c1f202e0078c0b881ef42e300961c1a177c27504d7⟩,
⟨212,0xd605401fc082031,46,0x1b98c86199a1a6834e09d20a9c1aa005780b0083e0b8c20185de0f8c1f203c605c40f7a171826b839b0a9a15483680153000638046ff0a1c0bb834307090e0d0bbe170004b02b41be637fc7010c8d0da4152400d80a0⟩,
⟨184,0x6b01fc082031,50,0x3681160c2c195842083c216ba086840e08ca178c2ee005c078115e0035015a05511be637fc70106d0191a054c2e400031a1838487008dfe1438006c2ee07c80f18171039585c019d01ef42e300961c1a177c2ef04ea09ae1b482a480a0⟩,
⟨212,0x4621fc0f804001fa0fa07a03c41d80e807082e8160087,17,0x84e168a26085c10a5c163431b854f0c7214dc2cc464f0b6717d22db46b80d68⟩,
⟨371,0xed07081fc082031,15,0x32d012a8cc00f7a171870684d7199a325005c05de0f18171004b05df⟩,
⟨407,0x1f007081fc082031,33,0x7af01a8376c5de8bbf17581eb463b0b6716da2d742e407c60f901cac2e00ce80f7a171870684ea09ae15340500ccd192802e02ef078c0b8802582ef8173⟩,
⟨184,0x7081fc082031,27,0x2fa43d78bcc1bc037685e30dcc1b96065c0b987c60f9033a03de85c61c1a135c2a680a0199a325005c05de0f18171004b05df⟩,
⟨160,0x1fc082031,8,0x5680be865400b80140006c2e00096⟩,
⟨184,0x7c03500ec07002c00fe041,48,0x2ce08680de03a11394185834702bc16ce0a042ef05c81c2438343e4078c0bbe0280701073205a237c037705c41bde0b48708079a0de21cb404e0134058238046ff0a1c0bb8000c6fd054305680b4017d001b19501cc02e00096⟩,
⟨184,0x3e00ec07002e00fe041,73,0xbf518d2143850688f311f60f603ac08a30c2c0384228042a0104020404202bc0806086857409c0017037506db8d87176c2efc5dc0bb40b9034683e307c80f181cac67407bd0b8c17780500e020e640b446f806ee0b8837bc169054305680b403980e100f341bc439681530da00b0417d0ca80b8002580018e011bfc287000d85dc1a18384870685df⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨371,0x7002e40fe041,51,0x173c4e50890138023ec44882060434185804202bc08062e1457805de0b901f203c6072b0e60380839902d005680b446f806ee0b8837bc1690e100f341bc439681530da00b0417d0ca80b8002580018e011bfc287000d85dc1a18384870685df⟩,
⟨184,0x3800fe041,47,0x16c0e380e00cac11ac3a68c60167033003b800b81b9a2efc0b98dfa1c20150c6f7879a05680b48168072d0de20be83990730195017780018e121c0237f850e001b0bb81f203c605c40e5617003de85c6012c38342ef80a0⟩,
⟨371,0x69bb3a21f007681fc082018,42,0x1a58b68191a33884e009d20cac086802d8089038e0374230049101941b4858d82d105680b0416800031c2437f850e001b0bb81f2005000b80ee02ce0630078c0b881ef42e300961c1a177c6f80df3⟩,
⟨407,0xf803c81c80d005802bc0fe041,10,0x5a48b68196833342ef07c80f18171004b05df⟩,
⟨525,0x34dd9d10f803cc1d00ba05781fc082019,41,0x60e086626985678030008632605b402430bbc17200018d1a0f901cac2e007bd0b8c0eb84e900b813800e841b2047c092234747090e0d0bb815b417a80a01be6006c3c605c4012c177c3d10cdd⟩,
⟨407,0x69bb3a21f007682e80fe041,37,0x403082e1e041068e0219c4065c4e009d207420d9023e04911636177868e8e121c0237f850e001b0bb815b405000b819802ce03c605c40f7a171804b0e0d0bbe37cc17a8173⟩,
⟨525,0x1af607983b41d00d003f8104040019,38,0x1181b60606185847c8c171b3836506eb8dd51c0432606710cdd190e17782e400031a1838487008dfe1438006c2ee07c80e5617006600c600f1817103de85c6012c38342ef82f5⟩,
⟨572,0x69bb3a20e807382f816407f020807c032017,10,0x28f089a05260a902ef05c80f901cac2e00096⟩,
⟨371,0x34dd9d10f803b40fe041,56,0x1770205c4da8af007bc010c0dd816b047832d01068328066e11cc1b206d213a40e8c36e80ca131a2de45eb0a6b150c15400cb82f5013405cc2ee05de0b90000c6860d1d1c24006c3e4056d0e56170005000b819802ce03c605c40f7a171804b0e0d0bbe37cc6fd8dfd⟩,
⟨407,0x67fb3a00f205601fc082016,31,0xf7c43b8043135c05ac05085c81a181e302e207bd0b8c02e05ee009a000611cc1b202f505a437bc68e8e121c1a177c2ee056d012c0e9000d80a0⟩,
⟨407,0x34819d007903b40fe041,42,0x63b85dd1ba82e5828f8293032e095465a05de0f901cac2e000b819802f7006505521bf411b02398b380f1817103de85c606540cdc1b202f505a437bc68e8e121c1a177c2ee056d012c0e9000d80a0⟩,
⟨371,0x1a6e0f803b40fe041,34,0x6eb0de119301ee866e8197065e0cdc1b202f501940b486fa83a40aa437bc0b985dc0bbc34747090e0d00361f202e3056d0f1817102ef872b0b80025805000b8⟩,
⟨283,0x1a6f07682e80fe041,48,0x4220dcc235005300b61a386fd81cf0bc2151036c06410da6152464306d218fe323412a8d2f1c241f183e405c001701dc059c0ce419a038002ef011b0e9038083af0cb61980000c32b8dff18c01e302e207bd0b8c025870685df⟩,
⟨407,0x34de0fa073835817809e04e02440fe041,32,0x105620ec6cd81061bc22c1c36e8be00bba1b4863f8c8d0b90000c3e4072b0b801ef42e30e0d014038086ff8cd01c0017784e900b80f18171004b05df⟩,
⟨525,0x19bb0d403c81d00c804881fc082028,12,0x1074205c4da84c3080217782e4078c0b8802582ef80a0⟩,
⟨283,0xd3783b40fe041,49,0x6a2004806d81d186dd05a0083430b80ee111a36706be0dd71bb223fc6490197131a2f645ea8a6b150c046c6680ce41c0432d87000dff0bbc17200018d0c1a34384800d87c80e56170005000b819801ef42e30e0d0f18171004b05df⟩,
⟨407,0x7683a00fe041,58,0x4bb0a7c150020e03950721127830c43dc0c130f5e2f604f48be0190c31dc6148c92196832ec66e8c980b901f1867400b8198036946da8dda1b2a366c6eb0de01b9836f46e78c4b1b3e372c63007bd0b8c38345e609fb177e37340b9811b0f1817102ef87c80bbc1cac2e00096⟩,
⟨283,0x3b40fe041,33,0xbd07bc0ad02a9047201941db00cb8af0177e37346fd81731be637f408d8b380bbc000c68d0e1200361f203c605c40e5617003de85c6012c38342ef80a0⟩,
⟨371,0x3a40fe041,28,0x17a100c1530e00020c15481a8833518801e183c080ca0ed817780018d1a1c2438347008dfe1438006c2ee078c0b8802582ef80a0⟩,
⟨407,0x6c8c0d206601d80e0048014,7,0x1d043a8827904ea15187090e0d⟩,
⟨525,0x34dc07f02080f0052019,43,0x35744248dd003d02d9c00709c00bd60ca04e9074105ac0b681d203a1075c09e41b205dc0b90347400d87c80ada1e302e200960170046c0b98df3013402f40c58043085403700018d1a1c2438342ef80a0⟩,
⟨572,0x3901780b703f810404e017,34,0x54385d714ba32d014f0c8614ee33785cc8be117d237506b40d87177a2e585cb8b850f901e302e2072b0b8033a03de85c6012c38342ef85de0170046c0b982a4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨579,0x34dc07f0390104052019,56,0x18ee114066e8c981bac37846ef8be50d6229dc2ff032f0dc037bc28f023c017203fc3aa87410866006c3e4072b0b8033a03de85c60bbc02e008d81730308065c0c580bd0140346806e056108e60cdc01180af02d60e741068096008610a804d00031a18384870685df⟩,
⟨583,0xce801fc0f407602080e805802900e005c028008,22,0xc3856701c80a640bb832a1bde34306a5801b0ada02580c581840854028068d0e121c1a177c06e0003⟩,
⟨525,0x1a6e03f8104052019,47,0x1ebc5ec8ddb17d02ef45df823c170a147801102470f3e1e78121816b073a0cdc2398561041a065c0c2018b008602f404d05dc1a18346870907c60f901e302e2072b0b8033a03de85c6012c38342ef85de014010a806e0003⟩,
⟨572,0x19a405d02e00fe07302080e0048018,29,0xa6e17d20a9c3d780d10f3e000c7008dfe1438006c2ee07c602362ef467407bd0b8c38346ed8bbf0f1817102ef87c80bbc1cac2e00096⟩,
⟨579,0x34dd9d10f804001e20ec0740384174091,3,0x2d9c4e009d2⟩,
⟨572,0x34dc0b803f810406e029,30,0x10d0082048608f05e307c80f18171067407bd0b8c025870685df0bbc02e008d81730854037000182d005680b446f80df31bde0b48106801b⟩,
⟨583,0x34dc09003f810406e029,24,0x8f806181b201bc0742177068d0d1d1c2438342ef856d012c02806f80df308a210a806e00031bde0b48106801b⟩,
⟨572,0x1a6e03f810406e029,37,0xc8617c231dc6f00cdd055237306e58b620410090c4e009d204d0091c5e6023c0bbc1f203c605c40e5617003de85c6012c38342ef80b8023605cc1680df31bde0b48106801b⟩,
⟨525,0xd3701fc082029,43,0x2f942b0806906c808681d08243177a2f185c2851e047837bc16882d205a0083421505dc0006343868e8e1200361f202b6878c0b881cac2e00ce80f7a171804b0e0d0bbe177805000b8023605cc6f80df3⟩,
⟨572,0xd3702a40fe041,37,0xcb415ae33784c68c7213a42ac85c10b671ba823905520aeb15ce2ed85e30bbf17702eb057805dc0b901f203c605c40e56170067407bd0b8c025870685df0bbc02e008d8173⟩,
⟨525,0x69b80fe041,51,0x43c28d886a170a35745de8de417ca29dc5328b26065e0f7c19b84730ac20d9017a8dfa05a437d41d20bdc1bde1010201823c041a17702e400031a183474709001b0f9015b43c605c40e56170067407bd0b8c025870685df0bbc028005c011b⟩,
⟨572,0x67400fe041,46,0x3898c911b7a32a46f18be514ee0cbc19b856106c830c417a8617191a0b4808983a41bec37bc2ee00031a183474709001b0f9015b43c605c40e56170067407bd0b8c025870685df0bbc028005c011b02e638086ff820d⟩,
⟨579,0xd105c81fc08203d,29,0xd801b40f9432b84c30c2e03b862b0c3113a4000c68d0e121c1a006c3c605c40bbe028005c0e021bfe083411e0af0170a17781ce8096⟩,
⟨583,0x1f60f807802000f707883b01d00e106e034016c060,4,0x16fe1ca8636872b⟩,
⟨579,0xd105c81fc082038,19,0xe841b204c3048630c44e905dc0bbc34747090e0d003615b43c605c4012c177c05000b8⟩,
⟨583,0xfe81fc082038,72,0x8fc0f342a203c5131a0d901b103e50804223c1d7045018242cf83910b7e0eb02aa46430c5c16842dfc6640cbb048e2d9c63682430f562e145780aba1b7a37386cd8d951ba237206548bbd1bc637886f08ddf0bb8172068e0d1d1c24006c3e307c80ada1e302e2072b0b8033a03de85c6012c38342ef85de014002e008d81731c203800106823c⟩,
⟨597,0x34840b605401fc0ec06702080f4070028,11,0xf341e283db07ca34707090e0d0bbe025811e0473⟩,
⟨627,0xe605d02a40fe041,25,0xb1a15b22b684740bb817582bc02e407c80f18171039585c019d01ef42e300961c1a177805c017319c8380010685df⟩,
⟨597,0x1740b605401fc0ec06702080f4070028,3,0x151012a8546⟩,
⟨597,0x1ee0d005e01fc082038,49,0x9bf16ce36e4154872207420eb81b20255080209cc3ac0c91192611405c907ab0bb83474709001b0ada1e302e2072b0b8002800b98e101c002f645f487c819d031fc6430be1048e046c2ef00b80f7a171804b0e0d0bbe38086ff820d⟩,
⟨597,0xd005e01fc082038,47,0x23f459f05d714182d0854588a118da29706e70dc81ad0375c6ea0dd916c4326012a85c80f8c1e302e2072b0b8005cc6720e0017b22fa43e40ce814ee31fc6430be1048e046c2ef00b80f7a171804b0e0d0bbe38086ff820d⟩,
⟨668,0x5e01fc082019,58,0xd082ff0eb01a882eb86d811421ebc52e0dd41bb635a00db0116176c2efc5d60617048631b8618868e04aa31fc32b8c8614ee31705ec8be117d217200018d271c241f183e4078c0b881cac2e00ce80f7a171804b0e0d0bbe177805c011b02e638086ff8e101c00083412382f5⟩,
⟨670,0x6b81fc082019,48,0x9880e8465b0c3113a4175c38b8a8b114232102e4001b1c0437fc1068bae0f1817101d703640ac2347470905dc0ada0bd40500dd4176c33a052e0d6817582f300b9872b0b801f2005c05de17aa29b814e07bd0b8c025870685df⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨668,0x1fc082019,38,0x3d786d8193c1b486430c8d18ee0a786ea0ddb176c2efc5e60bd50538091c17a87c60f901e302e2072b0b8033a03de85c6012c38342ef00b8023605cc7010dff19c8380010685df⟩,
⟨583,0x7f40fe041,15,0x14ec1238bbd0f901e302e2072b0b8033a03de85c6012c38342ef85de⟩,
⟨670,0x3580fe041,32,0x1bb62efc3d78bcc193c2f8416006d8190c1b4863f8c8d0bbc006c3e307c80f18171039585c00f7a171804b0e0d0bbe02e008d8e021bfe083414e0247⟩,
⟨680,0xdc05d02e00fe041,41,0xc12155431586188cb60e54175c54588a114b829b855f8be10b90046c106824719080a785d7078c0b8835a05d600b81ba8375c6ca0dd5176c1cac2e0017319d01ef42e30e0d0bbe17783e40096⟩,
⟨160,0xd105401fc09a041,21,0x36e05a20e846f801060c2e30c44e900031a023848706801b0f18171004b05df014002e0106829c⟩,
⟨572,0x7d82e00fe041,48,0x167c23d05a1053816ce31b412a80a004e6175c54588a114b8195c5f60a7718b80aa06ea0dc91ad02ed85e30bbf175817203e307c80f18171039585c019d01ef42e300961c1a177c2ef00b8023605cc6ff820d0478321014f0bd9⟩,
⟨579,0x2e40fe041,4,0x4aa090c5e6053b⟩,
⟨150,0xfe041,36,0x18da02805a10ae31634035032b8b3117aa31785f48dd404782ed85e30bac0486091c6ff820d02e6046c05c0ce80f7a1cac3c605c60b8017103e400960bbc172070685df⟩,
⟨160,0x3c0100070834017a09d,5,0x72114da2998395873d⟩,
⟨184,0x3e81e20e106802f4170041,28,0x16cc33345950b3019ba2c605f90b4b17e229fc3910a8c14b802806f30dcd1acc2eb85df872b0e7a2f5466c85de0f8a025870685df⟩,
⟨212,0x7883a01b00d005e82e0160041,17,0xb1a16962cc06ec8b6816ce2ed85ea8bed1b9a2efc66c85de0f8a025870685df⟩,
⟨283,0x7883a41c0041,29,0xb00630100c17486d20e5a32506438e00056815482a48ccd0f0c1e0406505de000634307090e0d0bbe38046ff0a1c003617703cb0ca8⟩,
⟨137,0x3c41c00d806802f4170041,38,0x44821a08c037bc3b802d105680b4863682fa0e602d2c248873a163426fc59504ea1ba8376406a0bb61b9a2efc0018e1200362f545f68cd90bbc1f1404b0e0d0bbe37c0654011b⟩,
⟨212,0x3c41c00d905e82e0162041,37,0x2ab05ea10a81b38cc01552287860d8cca18f230e05e48bc817542c601cc0dd4137826d44df8b2a09d417705ea8bed157633642ef07c5012c38342ef8ca802361ce8395801b⟩,
⟨371,0x35ed9d108003a01b20ba05c02b8158041,11,0x3808093061a1bfe375858d8b180bbc000c366872b⟩,
⟨525,0xf883c41c00d005e82e0082018,42,0x1b382b216ac37fc50f05381c04306c6428cca173630e06468c7717922f205d50dd6154837346e58dd00bb82fb455d8cd90bbc1f1404b0e0d0bbe046c06a02aa0e5602246f782d20da40b04654001b⟩,
⟨525,0x3c41c00d005e82e0082018,22,0xb98b4b16602da05b3820d0da437bc16082d200362f5466c85de0f8a025870685df1950046c06a0089⟩,
⟨572,0x1e20e806802f41700b00548244110041,22,0x52f8a6616602da448a8b671af035dc5e4081d1028239411205dc0b902f5466c85de0f8a025870685df⟩,
⟨579,0x69b83e010007f83c41d00d005e82c0150028,5,0x40016962cc05b40b67⟩,
⟨137,0x1f40f106802f4170041,35,0x30e01f90bc8175437586e68243047818680dd80c802e802c017482f50134083406a073a0e561b34044811b017033642ef00031a18384800d87c5012c38342ef8bed⟩,
⟨184,0x1a6f06c82f40e2041,24,0x14dc1ef41538128008a0b0415501ac0190380830d0dff000634307090e0d0bbe006c2b085bd1be01cf839585de⟩,
⟨212,0x69b846010007a03a0170071030816008203c,33,0x4c706ca16b82920616021838085ce0c8d17922ea85d28dd90006343050e07c5012c0de468e873e0bbc16f436903900752177000d873d1a7a384870685df⟩,
⟨268,0x4620f907402f4152091,4,0x154826c85ea8abb⟩,
⟨525,0x7e03a01a00bd05802a4122041,18,0x482896610a0297c52e0a660fe835706b20d791af635e06bb88e50bb82f5441d05c8⟩,
⟨212,0x3a01b20d005e82e00e2041,25,0x2f506d60b24275020d19e6035008605de0f8a02582b08bed0d9a1ce82de83a90bb816f805c0e121c1a177c00d872b⟩,
⟨184,0x1b20d005e82e00e2041,34,0x2fb03890d38047431282ba0b5c03203b606131622035036903900b7c0ea405c05bd0e7a1cac36685de000634306938d3d1c2438342ef8e011bfc287000d85dc⟩,
⟨212,0x1a6e07481c40c2041,33,0x69c0bec0ae8369011d071216b816086250c6a0320588861115f61db02ef00031a18349c69e8e011bfc28706f9873d0b7a0ea42ee05be1c2438342ef801b⟩,
⟨525,0x69b81b00bd05c01c40c2041,16,0x19d42ed45db0dd9021803502df073a0bbc384800d87c5012c38342ef8bed⟩,
⟨572,0x1a6e08083a01b00bd05481c40c0041,34,0x27d8b2006c20dc41d0820f165413480860aa41af8361c6f78dd41bb20b4858082fa19d432b83e405dc0bbc172068e8e1200361f1404b0e0d0bbe2fb455d8df3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨384,0x1a6e07d03c01d00d805e82e0152041,60,0x18c62a283948a5c13da29b81b4053a03002e0863b8cb41738325466e85d403762fcc5f8892d16840e845900acc131837946c08d6813642ca82750dd71baa37506ec88e5176c2ee011e05de0b90340470907c5012c38345ea8bed157627f06f9820d0f1038302ef8e011bfc287000d85dc⟩,
⟨572,0x34dc0f005e82a0120041,26,0x1538a6e01a202ec1b4022a01b810a820181bc074217140018e0d0ac237c06f984e40f1038302ef8e011bfc287000d85dc⟩,
⟨458,0x34dd9d10fe04001f40bd05401c4082020,31,0x1ba80e081ca00b011ac6fd009d054e150c5370b3101760d881b400dc0854100c2ef00031a1c34747090e0d0bbe006c5ea85611be037cc27205dc⟩,
⟨458,0x69b83f81e00cd04001f40d806802f41500910388180082020,16,0x153226a01b402fa05ea0b486f781ca00361f1404b0e0d0bbe2f5427205dc⟩,
⟨579,0xd3767444421e00cf06682000fd06c034017a0a004881800b4041,28,0x12da228435881531506214409a06d00e5a297058d8a9914dc2cc42e400031a1838487008dfe1438006c2ee07c5012c38342ef8bd5⟩,
⟨458,0xd3704001f40e806802f4170041,52,0x12cc212452f8a6014ca0d181a484960b861ef412182d2017603f8215040307480eb80e50de01ad035c06ae8dd61baa37645db0bbb0bbc17200018d1d1c2438345ea856117da37cc10684e40478060005c07881c18177c7008dfe1438006c2ee0089⟩,
⟨458,0x69b81f40e806802f4170041,25,0x61605783808378873206381c9065701ca030017783e280961c1a083405c0788011238302ef8e011bfc287000d85dc⟩,
⟨583,0x34dc10105401a00c0041,17,0x6161c040aec399031c0e4832b82ef0d1a1c24287000d85dc0f8a025870685df⟩,
⟨597,0xe90700180090041,12,0xc2c3118701072d0e6417782ef8e011bfc287000d85dc⟩,
⟨627,0x359210007a03601a00b805001800b4041,14,0x6eb0dbb17861c7464a86b1191a1a882ef07c5012c38342ef86d2⟩,
⟨579,0xd3703a41b00d005e82e01500910300104060018,44,0x14c0028012182c61b7637546b40d70175e2e905d28c3d187c311830b0e0204e6082012a81bb0318037021504031bde0aec16082d20bbc17200018d1a1c2438342ef8a1c003617705ea8bed1be609a0123876c⟩,
⟨211,0x69b81f40d005e82e0150041,49,0xde01b7432783908c5c0ee019580698103065e0f7c5370b3104e60da04d703a40dc037bc20180bd05f40bd412182471bf4150c08a023c09c8000c68d0e121c1a2f545f6820d01701e200448e0c0bbe38046ff0a1c003617703b601ca⟩,
⟨211,0x34dc0fa06802f4170041,35,0x29fc5f90722151829700500de61b7635a05d78b04195c1cb466e8b0916102c4406981ca041a17783e280961c1a2f5405c0788011238302ef8e011bfc287000d85dc⟩,
⟨458,0x3e81c20d005e82e0152041,40,0x17e22d08546098c14b82c805950de61ba802800860aa41b0235a05d98bb617762eb065707c5012c38345ea8bed157602e03c400891c1838046ff0a1c0036177058885de19c8380006985df⟩,
⟨268,0x1f40d005e82e0152041,33,0xbb5192a3764646810c0da41ce816087321950072858883230bbc1f1404b0e0d17da02e03c400891c1838046ff0a1c003617707010dff19c8380006985df⟩,
⟨458,0x8c01e80f20740360170041,9,0xcea176a2ed06ec85de0f8a025870685df⟩,
⟨525,0x3f00f40740360170041,8,0x19d42ed45db05de0f8a025870685df⟩,
⟨572,0x35ef9ba05402600e2061,4,0x63a0b046fb06d2⟩,
⟨579,0xd3787201d00d80680324122087,2,0x41d882b⟩,
⟨668,0x69bc1900bd03881840b4041,20,0x14dc0a9c3de8045025006a815506170640000c7090e0d0bbe006c2b08e021bfe37c039f05de⟩,
⟨668,0xd37834017a0b805401c40c2041,17,0xdd81b3a08341218c4a05381b8411e073a0e7c17782e4001b17da02e07010dff⟩,
⟨160,0x1f40e806802f4170041,48,0xa700da06fb0c86191a31dc64a8b8717de138053f89a8075c1c883950a8c14b802806ea0d68177608340e50bd517da02e07010dff19c838006570730053804303c400891c1838046ff0a1c0036177006987c5012c38342ef85de⟩,
⟨670,0x33a20c805402400e205b0248104078028,25,0x1fe00300d9002e02f50134071402f821a0582189036b05490006340468e8e121c1a177c1d0840109c017700dc801b⟩,
⟨680,0x35920e1068032017a0b805402400e20680300124082028,30,0x38008d054e08205330024022e09cc351029e03720e846870d270ac22fb405c0cae0f8a02582ef0113000634307090e0d0bbe006c6f80401⟩,
⟨683,0x1ac9cdd03d01c20d806802e00c005a0248104040010,14,0x1201b6041009cc35100031a18384865707c5012c38342ef85de⟩,
⟨685,0x1ac9070834017a0b805402440e20600248104050020,45,0x96e1ae02a304288dbe0dba0ff837a0a6e166215c015082a406d00d900b581b605ea026826582c10db41b602a482ab0bb8172068e8bd50ac22fb405c0cae0f8a02582ef0113000634307090e0d0bbe006c2008268⟩,
⟨698,0x1f40d005e82e013e041,64,0x33e045833c065718a027b03ab0cb618ee332864a8b82178621b86eb0d701b7436ec6dc8dbe0e442a302e400031a4e38484fe01b6058209cc1d702ad05501db065707300f8a025870685de053802e03c40bed080210ac0448ce41c0038046ff0a1c0bb81e8c70605df0218006c30b8c4a014038086ff80d3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨137,0xfa06802f4170041,55,0x11e037185c307bc1ef45350a6e0dba0ae86fd85440db01b4c2a48273075c0ab41540401022610ac30b8c4a0ed802806570730053804306720e021c001e8c6ff80d301701e200448bed17aa17780018e0c1a1835207090e011bfc287000d85dc0f8a025870685df⟩,
⟨160,0x1ac9d4ee8001c20d005c02a014009d04881f40e206002d8124082028,30,0x5d90c1e0e42191853803de0cae11e0334074d0dc604b42e180031a903848708079a19c41e9836986d80dc01cac65707c5012c38342ef85de⟩,
⟨211,0xd6484001fe0fd07d03d01c20d005e028013a060,7,0x37806dd0be60e3a29dc38d872b⟩,
⟨160,0x6b2753ba000f083841a00b8050027412207d030016c092041,23,0x2802158786161e2eb85d90db91c1838046ff0a1c003617703cd0ce20f4c1cac65707c5012c38342ef85de⟩,
⟨160,0x6b2753ba0007d03d01c20d005c028013a091030016c092041,14,0x539871d0e4202803de80d301121cac65707c5012c38342ef85de⟩,
⟨160,0x6b274df9ba07d03d01a00b8048816c092041,64,0x17e215c03b984960948170c2af07bd17c031dc3158c9517042f0c265886e0f0c1db06f00dd6161e37946b80bb21b7436ec6dc8dbe0e442a3036e80a00bb8172068e8d4501121e6867107a61bfe1b8017a8dfb0a880ca019f83580a921cac65707c5012c177836d073001900b0400d80031a18384870685df⟩,
⟨160,0x3593a6fcdd03e81a00b8048816c092041,23,0x2ec83bb071d025c322005006da195c1cc039580c80bbc000c6860e120f8a025870685df19c41e98160801b⟩,
⟨160,0x1ac9d37e6e81f40d005c02440b6041,34,0x11e07320f1032b866c89b8177420c4121883b1894185c30d00a0065017782e40e0c1c0237f850e001b0bb81f1404b0e0d0bbe38403cd0ce20f4c0d6019f86e1⟩,
⟨268,0x6d434df9bb11886a0170091038816c092041,14,0x4d902c0103420e819185400c7217202ef801b0a8a17702ef0549⟩,
⟨668,0xda806a01e20e805c02a4122041,5,0x81a107426d42e405df⟩,
⟨160,0xd64e9bc1f40d005c02440b6041,28,0x20c133014e078c0218185c1218bba178a2eb064d0cae0a8a32a005005490bb817782e400030f8a025870685df1c201e6867107a6⟩,
⟨268,0x1ac9cdd83e81a00b804881c00b4041,26,0x4d40bd60e3a35a05f78bae177c1dd83c60ce20f4c1ac43510c950e7c32b864d05de192032a064686d20f8a025870685df⟩,
⟨680,0x1ac9cdd83e81d00d005c02440b4041,22,0x4d40bd60e3a35a05f78bbb17501ac43510c950e7c32b864d05de192032a064686d20f8a025870685df⟩,
⟨268,0xd64e9bf3760fa06802e0122041,17,0xf40c2e10046250b13055004302ef00031a34384870685df0f3433883d300a0⟩,
⟨680,0x6b2737410007a03841a00b802d0124082010,6,0x1d702730556326839e85de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210041 else 0x18e031806280c40186030806080c0017e02f805e80bc017602e805c80b7016c02d405a00b3016402c405800af015c02b405600ab015402a405400a6014a028c050809f013c027404e009b0134026404c0097012a0250049809201220240047808e011a0230045808a0110021c04300850108020c0410081)) else (if page<4 then 0x21a042c08501090210041c08301050208040c0810101020003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e401c6038807080e001be037406e00db01b4036406c00d701ac035406900d101a0033c06700cd0198032c06480c8 else (if page<5 then 0x29e05380a6814c029605280a48148028e05180a28144028605080a08140027e04f809e813c027604e809c8138026e04d809a8134026604c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e811c0234046408c0117022c0454089811202220440087810e else 0x328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c1018102fe05f80be817c02f605e80bc815d02f005dc0bb017502e805c80b8817002de05b80b6816c02d605a80b3816602ca05900b1816202c205800af815e02b8056c0ad015902b0055c0ab015502a8054c0a88150))) else (if page<9 then (if page<7 then 0x3b207600eb81d503a807480e881d0039e07380e681cc039607240e401c7038c07140e201c3038407040df81be037a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd0199033006581150195 else (if page<8 then 0x436086810c8218042e085810a83740428084c109021104200aa010700a4041608281048208040e081810282030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da else 0x4ce0998132826404c60988130826004be097812e825c04b6096812c825804ae0958129825104a0093c127024d0498092c1250249049009081208240047e08f811e823b047408e411c0237046c08d411a0233046408c0117822e045a08b011582290450089c1130225044608881108220043e087810e821c)) else (if page<11 then (if page<10 then 0x5640ac415802af05580aa815382a6054a0a9015102a105400a7c14e829b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05120a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b0275032e09c8138827004de09b8136826c04d609a81348268 else 0x5ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082bf057c0af415e02bb014e0ae415c02b7056c0ad415a02b3) else (if page<12 then 0x66e0ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d028a05f20be017b82f6 else 0x70e0e181c2838407060e081c0838006fe0df80b4037c06f40de41bc037606e20dc01b7836e06da0db01b5836806ce0d981b2836406c60d881b0835f06b60d681ac835806ae0d581aa835406a40d401a7834e069a0d301a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d0338)))) else (if page<19 then (if page<16 then (if page<14 then 0x7ae0f541ea03d307a40f401e783ce079a0f301e583ca07920f201e383c607880f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed41da03b307620ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d083a0073e0e781cb039507260e481c88390071e0e381c6838c07160e281c48388 else (if page<15 then 0x83a107020d841a0830105820a8414082610482088410081c1034206040b081410242040407080c101420204030804100420003ff07fc0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fbc1f703ed07d80fac1f503e9053c0fa01f383e607ca0f881f083e007be0f781ee83dc07b60f681ec83d8 else 0x8c2118022f845e08ba117022d045908b0115c22a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8215842a085210a02138426084a109021184220842108020f841e)) else (if page<17 then 0x95612a825484a8094e129825284a40946128825084a0093e083c24e849c035e126824c8498092c1244248048f091c1234246048b091212202438486090a12102418482090211fc23f047d08f811ec23c847808ee11d823a847408e611c8238046e08da11b0235846a08d211a0233846606d211942320462 else (if page<18 then 0x9e013bc27704ed09d813ac27504e909d0139c27284e409c6138827084e009be137826e04db09b4136026b825405c6134c26880a205c40a202680204099a133026584ca03a613201ae84c7098c0cd012204c3098012fc25e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac else 0xa6e14d429a05330a6414c4298052f0a5c14b4296052b0a5414a029385250a48148c29105210a40147c28f051d0a38146828c85180a2e145828a85130a241444288050f0a1c1434286050b0a14142428405070a0c075828285040a06140827f84fe09fa13f027d84f909ee091827b04f509e813cc27904f1))) else (if page<22 then (if page<20 then 0xafc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056e0ad815ac2b505680ace15982b285640ac615842b0055f0abc09482ad85590ab015582aa85540aa615482a885500a9e15382a6854c0672152c2a50549022815202a385460a8a15102a185420a82032829f053d0a7814ec29c8538 else (if page<21 then 0x1a816f82de82470b6e02802db02730b6a16d02d985b202a416c42d781690b5c09542d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f else 0xc04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b02f585e80bce17982f285e40bc617882f005df0bbc046c2ee85dc041a072804481730bb606002ed001b0bae1758086029c06bc174c11885d201ca17380f705c90b90025805c05c5048a170c2e085bf)) else (if page<24 then (if page<23 then 0xc88190c32106410c8018fc31f063c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182430406070c0c18143020603 else 0xd101a1c34306840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833206630cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c9219203238645) else (if page<25 then 0xd921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a303450689 else 0xe1a1c3038587090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90dee1bd837a86f40de61bc837886f00ddc1bb437606eb0dd41ba437406e70dcc1b9437206e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xe961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873b0e741ce439c023c0e6e1cd839a87340e641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c8439002a90e3e1c7838e871c0e361c6838c871803801c5c38b07150e281c4c38907110e201c3c069870e else (if page<28 then 0xf141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f07fa1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c else 0xf9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bd0f781eec3dd07b90f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f241e443c8078f0f1c1e343c6078b)) else (if page<30 then 0x102620484088810101e2038406880c101620284048808100c20144020803100420003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fd81fa83f487e80fce1f983f287e40fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf else (if page<31 then 0x10a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac4150829104e209841288241046208813a0821103e207840e081b1034206440c0817102c20541120814 else 0x1138226c44b8896112a2250449889211222240121888f111c2230445888a1112222044388861108220c4410881110021fc43f087d10f821ec106087a10f221e043b087510e821cc438886f10dc21b4436086b10d421a4434086710cc2194432086310c40ab84300a3010bc217042d885a10b2216042b8855))) else (if page<35 then (if page<33 then 0x11cc239047188e211c2238046e88dc11b6236846c88d811ae235846a88d411a4234446808ce119a232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022b445608aa115222a045308a51148228c45108a11140227c44f089d else (if page<34 then 0x125824ac1f1892a125224a04938926124a248c4910920123e247848e891c1236246848c8918122e245848a891412262448488090f121c2434486090b121424244840907120c241448209031204240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f111e023b847688eb11d423a447408e7 else 0x12e425c44b8096e12d825ac4b5096912d0259c4b2896412c625844b0095f12bc25744ae095b12b425644ac095712aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b0935126824cc4990931126024bc497092d)) else (if page<37 then (if page<36 then 0x137626e84dc89b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133026584ca0993132426444c8098f131c26344c6098b131426244c40986130a26104c18981130025fc4bf097c12f625e84bc897812ee25d44ba0973 else 0x13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc) else (if page<38 then 0x147a28f051d8a3a147228e051b8a3607e028d451a0a33146416b45188a2f145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205030a051408280c5010a01140027fc4ff09fd else 0x14fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85360a6b14d429a45340a6714cc29945320a6314c429845300a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e)))) else (if page<46 then (if page<42 then (if page<40 then 0x15882b0c5610ac115802afc55f0abd15782ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885500a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5448a88150e2a185428a8415062a085408a80 else (if page<41 then 0x16082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc57702a315da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305650ac915902b1c5630ac5 else 0x16922d205a38b46168a2d0c5a10b4116802cfc59e8b3c16762ce859c80de16702cdc59b0b3516682ccc5990b31165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c0b16162a2c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b05)) else (if page<44 then (if page<43 then 0x17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a else 0x179e2f385e68bcc17962f285e48bc8178e2f145e20bc317842f045e00bbf177c2ef45dd8bba17722ee05db8bb6176a2ed05d98bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8b) else (if page<45 then 0x1828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d62fa85f48be817ce2f985f28be317c42f845f00bdf17bc2f705ed8bda17b22f5c5eb0bd417a62f485e88bd0 else 0x18b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39186e30d861a8c34186630c46180c2f185c30b46160c2b185430a06138c26184a30906118c221842307c60f0c1d1838306c60d0c191830305c60b0c15))) else (if page<49 then (if page<47 then 0x1936326864c8c98192e325464a0c93192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d0c59 else (if page<48 then 0x19be337866e8cdc19b6336866c8cd819ae335866a8cd419a433446680ccf199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064e8c9c else 0x1a48348c6910d211a40347c68f0d1d1a38346868c8d181a2e345868a8d141a2634486888d101a1c34346860d0b1a1434246840d071a0c34146808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce0)) else (if page<51 then (if page<50 then 0x1ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d25 else 0x1b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b70d6d1ad835ac6b50d691ad0359c6b30d65) else (if page<52 then 0x1bd637a86f40de71bcc37946f20de31bc437846f00dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b90371c6e30dc51b88370c6e10dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dab1b5436a46d40da7 else 0xe121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37cc6f88df01bde37b86f68dec)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 37, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<3365) : wantedMask i=outRhs i := by
  by_cases hh26 : i<1664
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
    · by_cases hh19 : i<1216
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
      · by_cases hh22 : i<1408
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
            · have h := outPg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases hh39 : i<2496
    · by_cases hh32 : i<2048
      · by_cases hh29 : i<1856
        · by_cases hh27 : i<1728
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
      · by_cases hh35 : i<2240
        · by_cases hh33 : i<2112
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
        · by_cases hh37 : i<2368
          · by_cases hh36 : i<2304
            · have h := outPg2240 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
    · by_cases hh46 : i<2944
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
      · by_cases hh49 : i<3136
        · by_cases hh47 : i<3008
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<3603, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank82565) j)) : ∀ i<3365, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
