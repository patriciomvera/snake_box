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
    let pair : Nat × Nat := if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a070432a701e0020701a70a0e0208050435bb10010707050301d60a0e02080106070301e007090b040401d709110a04410602048732b8231d143c0602049d2ebc03ee100f210719080401c027110721050201c0300f031e050236ef03211304091c0702318a018040200404318a0180411f1805032d02a530e62f1008396008042eea02d6166a4020060430e601802f141d10180702378a042507040330b63001804f090810031509025b32ff01b03008060a0106300a0331a2018008381728060301c30c0821040401c02018030402e9019d32917f0a07070907090301c0201906040336e31c031127041107022f32ff55018b100807320f090203c008241804033782082913040301c30419100f050336f21c25030503c520070c0403048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050337930b2d030336f22d0803041d060337820c2518040301d50a0c1a04042d33cf01a20d2505053793010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b05080b030201de020e020d050403050a0001dd0101018301015c01013d01010e0223030101c02018070510060101892d01b3019d32d2171f0f0306082104040e00,543) else (if page<2 then (0x2e8019e3291060476060a080401c03008030401892d01b534b50707060336f22d0b041805022d338b1c0309032d0f590704250c0331c001c106030501c003041910050301c0011f010f050301af141d07090f0602318a0180610304318a7b085e18050301c0011f030501c1061910010e0602019f1c44030334e8251f030303c51b0c030333ad01c31821040401c0201c030c050232d658280838201f0703378a09200b040301c02018030401c1021d1007050301e1180608040231881f1c0445572907080201b4712d31fd2b041e730803063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c0901019d020849040301c020100f040201e0100e010a0501019f210f21040401c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f03046e32e8102f100c060208010231c604172107018806033c01031c01030c010331b801e11e080408060103db32d410542018060234a6010601b433fb01b629120e1508080202d61601b119100f0603039b3a080715030507080133d42018018704023c0102328c08670303202002021c010234e8251c03140502300103101002020c0102380804050400,454) else (0x2e2d33af01be061427070201f932ef0921040301c10e12030331dd0192200a1e0502019d31a93f20019917060201b532f4087e49050333fb420273301806035b33f93801c004042d35ae45030433fb01b60141040401c038020401b72819030435b235040807050301c039020401f107010610050201b55b01f731f0018821060401b70a200304048731b801b70c1e050401b718020533b101be11030501c00f1217040302ff30f931019738050401c02f020401c12e020432f003f6301804045b33af01b707220f060432f004b7020504a80f0709040301e32d01f733991205070702048732ef0c38040337820c2c0414050132de78081f28081118080231884f350704311b2108130a0101c0201807120501318a01800858180a060201c30c111f040301c02f100311050132880401830302400102080102041002015b31be0395130902010839090235a6172a04060e1007023796020f07050407050f09012d2f33f1026319060433fe17020533d70180080707020f070301e0100b04040333ac10107512050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c30060231b80180402027050236e605300f1c050233fa482a1d310837070334e8071120040301c0271803035b019d329b7c040431f12a562611050301892d01b3019d3397050501b5019d32df38030e060301c1261107180c050700,525))) else (if page<4 then (0x2b2150901070a06060311060f09015131100136f2101904062d0601018733cd64180f2101021d09022fc402fc02053192740c2f180503030c0c150719060231f3206711040231f32070082b050101805b150c030917070236e6240c14040236da301d0328050133d7330b1a060e060232b80106332b0c0227050101b5019d32b9271632060231b801800838040331b80180020531a25d2337092f060231b8018037030401b532c91018040331a70191430c040334e8070a0304018732ff01ee02080720070231b801804017040301b72808180402029059019d31e170030c21070f110b0234970807110f050201c11e020401ef1a0807120e060201da071f19040332c7600187030401c01f0811040330fc019008292f08060333d97345030502e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df12080624070101b7390f030201c030080704022c040802052206012d33f901df120e050301c01f19030430fc019008580807032108014001022d33d901f008072406020801020420020136da281904060e1f0701028f4331df4f121706022eea02d6166a4719060331e643040c0d100602019d319101800189070b051b080136e313090314050301bb140c240402038c0c350c0310060234d432091407050236da250335040303ad0403082d050301c708111c03180601028e019d31a90180181f58070233db01d71c0507050332ff55018b0e0a010630080201e0130c032d050201b718082814050600,551) else (if page<5 then (0x2eb010702e7010702e3010702df010702d720100804040a160a060a0503060101820a012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c131c050235a9083851040335d540450c0f5c060101b732f3612601115b070132d4701037095306015b33af018003031b3d41030202b35a02043d380952040136da180409035006015b33af018003045b01062e2d33d7583e050335ba58281604032e2d34af030534c2010633e7483806064f060136da15020436e303090318050236e6090310040336e31309030848060133d1601003090645070134aa0401830128050236da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f0602018934a664370705060302e8338e1040200910070436da1c09030436e31804030c44060101e0100807040201e0100e01420501029e4902018c09100f070301e010080703410601101002020c0c04090403080802021c01030c0103040440030136e3080403213f060101f931b801804f083c06012d32900a1e37213b0701019d31a90180401f080735080132d41818271107114020330a0131b87a060859050201f932b8372a32050600,492) else (0x2d33f9020632c701c03008040301c031020434b37e3a01070721070101c03807031e0501019d1730be5401981003150d320a0301c001300e040336a14f29070509060301c030020501c12f0205019f0e2c030503018027110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a767073108190601318a0180370c14210602028f32a240041d17060232dc018040201018060132d301a70a0e0a0730070201895b33c9041a60031c090f290b0301f730df01c02018050301c02117030332f004aa0d0709070602080f200948183906110901028d0f09071918100f28020d01031518151002318a01804020190503318a0180570a180b06022d33af01bb250405339e49018622040501c02018030432c402eb7c3f111006045a03dd07050407060301b90739030401b70a38030401c020190605050201b2101707110e0203080201c038020501e0180703020c060102d6186027084018070202e9019d32a9580f110604019d5a30e701c0160505019d31c101af12150a10070336d70f091f1a0f0f070232dc01c0160a10010e0908010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a090313090301c020020501c11f100f040330e6010701c02011030435ad1c7f0908012f010e050a0201c0201f030401c030020501e0100f03020408070031c204052801c305012d33af423e01930501018901b80811060b0608010608210c031009020423100806010182050b00,573)))) else (if page<9 then (if page<7 then (0x240c0f0312050301c020100c0305014001032002020d040033fd60130903410601018060100c04045b32fb01804f0c1b06030909022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048632a93702200e07121c090136da0c41030436da113c030436eb2b11030436eb300c030918060130e6018040071910140701048931e1045c4105032d30db1f1c04019c210c0802019f1c41030401c01b21030401c0201c030908060102e9019d3291430c370a0c0411030b0101c020100f03020c070001ca31fc10080187050101800101328c01041008474004012020020110010330010220200202100102380810030140020e03013808020140020609040001f81731fa181012250950090132dc78081f28050233ef0f1018040232ff018f020433fe100711040202bd32a558286707020f080233fe01065b33b601a017040533bf01f902062c5b32ff01e00e02080741090101e30d0807033e06015a33cf06020198050501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060101f932b83729040231b80180370c1d30060136d70f0a0f08071928080101e1170106051b060201b5019d31e17e38030e07027e31110303019d31a9724e2e0a0721080900,489) else (if page<8 then (0x31d3250b151b040189070131e601025b31b90180030131ad4079030130c001af141d280502318a1c03110c03090418780a012eea01d6019619312806032f9f02c010311f0901770801329908137604012020306104012f8902c04056040231d940464b040101e01f030204380601028f31ba0c1311185e1108310a01180a5e0302360903020418060131c320200185040231f920018303033299087b020c050131d940020331f9200189030231db40026f040201c0201f0504031a061903020408070102bb01cb5a2eed02a83107222f03113004100e0001800101602040030101f00f0438040110010202200201081802014001022001022010020202100201019d5b30e6018040010608070a170a0c0108080201201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e010938070136e60a290f061b060136e9010603a6010603a30106039e300e010918060135ad4737120d23071701110e0b000180010110104003010180010320023e030131b8018040202b05012d2fa502bb24110c0c7324090140010210010204200201318a6120105e0913070140010220010204100201202002023010040d0400,444) else (0x9100f2019092650080102eb2fda02e80202523709084f0a0102ec0189020303ec0920030202ec0199020333ab226d030303e7021c1040050120010310023e030120010310043c03012c5b32ff01d7090e020f080203ec2902032001031001032d3281019a1f142d10300f080a02020638030134b1612f081137060133ae4f4003023010020233ae06126e040301f8329118214d050333fb010432914f370303019d3390020432a967070904022e338a4537040520070132c502e802020189050531bd02e8047a0e010908301f0a01049d31c2200121018d0602049d31e201211d70060233c620205048050202e9019d32ec2b03050301b70930010e050231b7018f0203019d3397020432910186020431d8724d0908050232e9018801211d1356070302eb019c329a460f310718080136d830020636f018110e010915070101f107010605050201f00807030213060132ef40100301019d319101800a3660060201b5328d0180184b1c03043a09022d01f730f001e01f09092f08026e31c068582010060233fe210f1804030102d031d908018f2711090f090130df03d10408070c0c070131c0019f241d17050233af01032008020230e36e01986a040a1068500903019d5a30e7019f21161a0708090101bb14111f090311070031d7180a0e1901a0060131ef40020231d92020019104015b01f731d7292017060232af010331f920080189100500,521))) else (if page<11 then (if page<10 then (0x33ae181067040231cf102740040233c511081f310f060233d6084f07091906011731fa28085f0811070132a23720200905013288047c030232a2010431df7a0204180500018001010840020104a8280201380820030104c00102018001030810100301319001c03f090810090701400102200102020802013808020201c03e01050c0187060338010318010302060217040036e1180601113006014331c70180403806060702018040380601051c070101804038071105020180403e0305018078020601c0380601050c1016080031d21603071007080a720901600101084002012801012401011e01013c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e30106039c0106039518040311050235af01a4020536e3130903080930070136e4010534d4010503a1010503963704030336e339020435ba032b031405020390281409040436e30106039c3804060e050202e9019d2eea03f33307020f0203100b01028e34cc1c07162b060231a769772010050201c12e0907040201c0200117040401e0010e09010605070101c020180703021407000180110200,428) else (0x82002013488181030602a0602021e020101b5019d31914c020a07091805034741170e0110010231b801b70c1d0f050232ff01c00203348738020335bc03072a0710060132ef01031040020208380202202008030132e901e0031c1130060201c10e08210402338f180191030336ff01160a17050202be2e32cb437a16060232f004b7020434a80709200199050436ef380709040201c0330507040101ff050c0110050232ae019867070a0b060702081801c00303200206030135af019b09172405020180403f1113050240010320040419040002d22eff0297091f1101900701328f0103202001890301328a01022d31df020231ff010331bc23020231ae01c03f090810080702329c02040180040131cb407f030131f92010030233ad1019030333bd08110779050130b801c01739700501308a01c02018031606022f9602c31120180709016f090133d601030233e609181810126e080101b231b908514805025a34a0232648050132a2010302043d4304015b5932d6423e3e42070101f80703023c050101b533ae18102629060232c6681810301f31070101b531c92917205029070133812858030233cd10020332a008110751050202d331de1a2f091947070232a7383128040132a2010331df5d23180400,469)) else (if page<12 then (0x4200201101002013c01021c040201021d0200328601022d31db018003012ef102d92018077d060103980105038d3c031110050133b201024332d9020231ff019d020233c21b02710402019d172ffa01c03f09081060220a02200c020e021c06000180010133c638020232fb01af110709011717031e170b02329118221558050133a757020333c6380203329029020432a910271048050132ed0851480402592f32df592747060132f62068100741060134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140050108023e030108043c03015b34af3e01053b06012538110f3805010180601f060b37060101b01107131e07211722090201af2b0e172117111136090132c401803728040225381117040225381105120502348101042f33d4019a030308100202018832ec2a021c100838100f0a0234c2018007030d0502040c020233fe17020433e620183811060a0730090103851920172117111001072f0b0101e0130507052b060101801f02025b019e329a0e470c1428080132933737210401329118020333ae0612030333b80e6f20190500,448) else (0x180601f05040401807f03020408060235ad021c7f09010707020180601f03090530070135901b021c7f0908012f090133e9600f100905030180601f03060b060230f001e01f0909022d070101e01f03021305025b02d0309701e01f090906290901019d1731ff3b3f050230e302ec018910031d210701019d319101801828441c070130fa018028183f061b0701318a018708022f2006020180403f030204180701019d319101800a3650060233a1104019200f31070232dc01802f18040330e601804304190502019d31910180404205030180403f030e050235af3c403f040435af3c4f30040435af3c5f20040402a532860408400f0907030180403f05040401807f020602a601cf30030204060301ff0603080402019d319101804049071007010180403f0504090f2008000180010135d81e384704031e024003013c0101020838030120010302103003012020020101fe01090522111f0701400103020818030101e801ff0c271d05020210020208081003013e01021e0202010180601f09090629011f090032b201021732850180030130c001cf111f05040169080134b1100f1e04000180010133cd7c010b084f060134e801031c044003013e0101200103040838030101e01f030608330601200103041030030140201d0300,478))))) else (if page<19 then (if page<16 then (if page<14 then (0x3f0500201080102024002010207051c2105012020020108040c03014001021001023008020202080201300e020238010302083604440436070308060227040036e1050a1806230601038f08060121200601018040380601050c260800018001015001011801011401010e010108040321019b05023c0425030036da0c09030436e3010603a40106039d0804032105022d3298029c040181131120080136d703110403101918080136fe041904060e0601039931ae01c0300f09010a0c41020a0c0101b70a30070705060101c030080703022407000180010132b801037131b1086f040132b801034331df020333ae2837030232c02f0202102802024003151803072607022540020132b80103329c020457040232a201040204084f0402202020030102b13f0908701f21070002e9019d32911810186007015a2d32bb01800f0838112809025f30700504030180601f03020406020180601f030401806f100603380601018701cb30c030018f21100f0901071f0902360f0133ac110f0849011e0c35090133e960220e04020180601f03020c06025b32e7018060010225070303d931b71b027c1f0907030180601f03050180631c03060830200800,444) else (if page<15 then (0x19d32e00204039b010432914f37030303cb0709080401029033cd07021048111628190a0233a70191020301b6338d18682905032d33f901df0304339f3801a7030435b129020433d7018027030401c01f120707050133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040133ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010233c0010433b4010532970c02040180050132cf4002030709200302338407090f290f69070131c401c3350a1e050231c401f1070c1c0502338418161a0f096007013488010434aa073119215f060133c6225e0301020703023c05010e206003020903021c20050131d84079030232fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c51080201f832a92147180501328920181f1612080514090102b310271a0f09014706120a0130c702b30130070184060233b80104329b0e720e040133977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a20650402339801047132a97a030333c6010532a96e0c02042806000180270200,443) else (0x34b20103019d339702033381010303da010303d7010303d2010303cb010332910180060c040271329b018003032e338a7c0408022c07000201032001023801f80708190101ae070102b708081120018f06010180010102203f6f040102bf060111062a056808015b31aa018501c00f11170206125e0b012e2d34b103032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030133a767070a2705012d35b8020301e334de02033486010333d7018702030101b5019c31e0105027070335b10104039309020308200202021e0202041c020234a9018609051b200601018833d5027e29081807010810020101c11e020f0f0501020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d32c1352a040233de4f0203301008290400,395))) else (if page<17 then (0x35aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d0701308902ea7c010e28060231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e091906060231c07808430419060131ff01f00f0918030617080131fc01f80e0a102077070201811e210303019d2fb47501c037081908083f0a0201ff030607110f060201b532f20c5808470811080132ba3f060b040101f730e1019f0838110f092e0902019501f0010d0109181608022d01b3019d30e101f00f091801150a0b010180403f03020408300800018001010e024003010208380301100103022002020818200301301002010c010101fe01260208180602400103020808030101fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f0800339001024332d102024332cf01800301019d3390040f0401338a0878082e0500018001010c0440030110010304083803010420200301400102041002010e01013c01020c040201022d020032d001022d32a5020245328f0180030101f00c030938050101f00c0321200501019d32900401830e0501019d339002080b050171329b0e670b0505070131fb430c3a0704060134900102338f081863022c0600,460) else (if page<18 then (0x4201014001010a010108010103d3040333040001804f20090601053208000180010133c4185f03012ee902e73f180907120702021618380a56060133c4010333ae010431b718370302202030030233c6010418181f030233c6221540040110043c030133de1f162a040102d231da35050517482708011020200301731702017a010231da50103f0402019d32a93433040233de1f0203100103019e31f751080f30060233ab020808080f2120081f200b0238481f030233c64d1a030201b43293184708100601019d3291020431fb186e03023291183737040235b208484e20050234cf010533c6184f03035b338610220e20470703019d32e0020432ca30020334930e371020050350301f070931060031c2310f0189040131f3120e780401018858338e104011500701339c201008490f410701339f1d1040110f09070201f00f03020438060101f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d0109060301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918031d300a00,458) else (0x439020031b8018008391f38060003af010238080180030140010308047c030140100202040c700301041c60030108103003012020501624050108200202101020030101fe01110d0a19060201fe0118090f1107070133c61708500402080237030004b1010133b60102338801024332c902024332c70202019d329b0202328501023387050180030101c0380601050c060202cb01090801d502081706030908700a0102a73f060b016f0601338b120e180a69060131a501b137081063060101c335060121050201c0380601051c0602019d309b01b706381b0603318801c03818040301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e310306111001200406028011270a070703106009013f0a0707030603070e520a0101c03b030130050201c00f101f040501c0380601052b060243308402801206090117060c270b024201b60711111f01111f090201c03f11050218060202b803152a170712070201b718260a21050331f202bf0a30010707130f090201c038072808050201c038072e0205027501af11310608210151090102f33b010701090601090f2714160d01309301b40c1001260821470b0a01010d1e130505070a10090305040105020a060109560a020a01c035030601071019470a0b0171329b7b0504017130c701f5030c0c105c04360a000180330200,512)))) else (if page<22 then (if page<20 then (0x19d30a901c02e1109060301c03f07030707030618090201b40101f62ecf02df290711480901019d31d1182e0a07091801470a011f2009082a050240200b460401019d2fd502023801c00304211e020711263a0f0132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b07010565021440050001800101019d329b096c023f060001fe010c0530050101fe01050418050201fe01050c040301ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff09051012113e0700018001015a329104104005013801013c043d030031f3019c60030c0b2a070101fc030a17040201fc0309030401ff03060810050201fc030c0c0920060101fc0309191f050101fc0311130419060130fa018523183f053c0700339501014332bc020101800101202066030131d9401056040140010101fe010908330501329210271026050102bb31da018025040101fc03091821050120010133c63709270605016a0214050401040101023b020031c2102901860401338901022d33870180030101807c03030301807e01212005010801a80703013381067a0302019d309101c049071060070231e040203b0214063a0800018001013c0101329b0e6708390500,489) else (if page<21 then (0x338578020302e933c610270403101020030132ed5940081f050101fc030908101b06015a32f52a182736060201ff0c0c0a1a050133c90c1c0818184006190901318a0180083817050134cc0319030301ff110b0c140501019e31b808681008400f08010c020105040a07070102070c0a1a05093a0d120101ff0903150f0c060101b5019d31a901802d32060233c6181f28040231b80180400f080501090180180741050033ac0102338301022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03016426019a1f2009060301c03f020601df20030204050301c03f060308700601038b272303023c0e020232fd400803022f309b642601a910310769090101c03f03020405030c0c091b070218070201c03f030e040302a43f0205019d309101c0013e05055d01c0112e0905042f30ff01c044040501c03f05030501ff030204040402a43f070208050302b1010631ac01c03f0a040426019a3f0703071007023001c00f09180f11010f090201fd3f0502110960070132f1401f5e040102a43f070a17050233cb01032f6f32af0303019d5a31d608040202a53e05020a100759080107111017072906022f9f02b13f09270502022028030333bd01042e338f0818040207029d0738071a060330f301f94602180f51070133ae181008500501221d030e100109084e090131df1020090813114c400900,509) else (0x20703021c050101b530bd0387180a27180701100f09080711112706120a0101f807020412060103020c060132b601e0031c0405018a308d02d031100f03063c090201e0100f030204480700018001011001020820020104a018020108010202100201602002021010080301100e02022d328402a708064257070318010308060247040001800101080102042002010801020410020110100202100c02021808020208040445040044019c100f03061c100f090a0132d101805b0c0a120544080035e1010101b701010809019f030102920f03019404010180010102840c020402bc020a102005022a130577040102a531d1180f1f020a026b090101a80e0a10030c20070232f40a08101b050f6808011810010e200464070158010102b60906043e050202ad01090e01261b5508015a01b431c12a1827060233a801b709300f1850070133d7010907091e0a0720480a0102080808010707122f090202010907091e1107030e0a07270a07210702338707090f0f0a1f070331de2207190405028f31ba0f0907091e0a100f09470c0131d0430e01c0102106082101460b014501013e010109130547040202bd019e32a810081f060231ff12290f0402040c30030132ad18039a4b200502041c20410400,464))) else (if page<24 then (if page<23 then (0x33fa027e03022c33a327384b024c07000180010110010101f00c03030101f00e014b04000180010132f5010431d90801870302019d31d9503f040233fe010332f50187020335b1010820040132ef31022411271117080133d413483f040233d4130186030334e801045b34e60204348e010434da3037070110060101e301f6329019500f060133e9630c19030c06012f03d731b5313f050202e702018c030302ec0189020303e7020c030303ec0920030202ec0199020303e7021c030332c503e8021b04031010020220181f160a05021001030808080301019f32b827210705012001031002060301200103100404030101805d0a090f0501490800018934a8080801a1050132f620019103015b3587020233d2010233a701022f33a50180030132f91b216f040135c1010332f41002032f34b0084004023384211f61040131c601b31b270960060132f91b3203021b10225e04013394010332f42002030917400302338e410751040131a50401d10b10123e070231dc01e107031e400601338704102b040301b530bd02d8082722060201b530bd02b71809011d1121013f0b0101f80703021c480600,426) else (0x31d501e0100f41170603038666091010050104a00e0201046810010e160a51080001f00f0302041806010180601f03020406020180601f0603085007001010018003010e0220030110010302081803011e02100301020808030110100202020e024f040004b1010133f8010233cf01022d33cd0180030131f801072d31cd01e0100e0a060301e0100f030501f00e01050438060202a6100e0a0705042810090202af100f093503400701018633a320080711080722090201e0100e014602394e08001c01030c0401800301200878030108384003010c04200301100103040818030134e801031c041003015b34e604070905012001030408080301101004030101e0031c03060906022001031002024d04001802e70201b104011802ec01ae030133fa010233d101022d33cf0180030132ad1802e50838050232ad1802e5103075060102b5100f0918100c44080102c1100c020141060201e0100c03033e060202c408080807053c070201f00c03030638060201f1030c15080403050c30400b013201ae0b140310092002080a0201b501c8081107092f21013b0a0132ad1803e8023005011803ec02021803866603022d30b502e61f09170a18180d2e0b011802ec019a1404012d33ba100183024c0600,465)) else (if page<25 then (0x33a7010401862f01b331f2303708070134ec04020101b533a5670701590600028e01cb31e828195058070034f20101018001015a010101892e34831047050233d7100c3b4205015b33ee103104025b349f020318073103032d104103011c0101180741370a05011e020803010457020001e333cf01a20301349c01022d33f101800301028f33d2792604015a2d33cf6b040706015b34ea040356050001800101082002011e0101101002012eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c01020404020102550200349e01022d33f502022d33f30180030134ef01025b33e64903035b349f103e060501359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e040235c601035b34ed020333d710473f040331c202c419212d050303a30104039b010403970104039301041c02621804030c020a030333e701800604025406000180010102800948030201f010093f093f060133a30467030202ec01891010510500,375) else (0x1e0031c0c053006030c10090b2d0739070102a80e1109040430093709012708092f040201e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a0103110b033e03112c08011f0302043807030e08020e110d0430010e030204280b0133e71f020307020f19073a06020711070c05071118080302b00f0907090f19101909025b33ca27120c18071208025b319702c81f3805035b33d6020602d131e0280f29050301a001901f090f19100f0a090201b430bf02bf2107410127080134b1130617210f0b26080118039a4d021d050135ab0d12090803111c241c0a0130e3018601e003250830261a090134f0010334c2010333e76d13030132eb0e3251040233de096e02106006000180010104041803012d01cb30c001bf041d100f090126025f0d00018001011802ec018d10040131a101fc0318295b060234cc0103041c0403012002025d040035af7c060e10050132ee080877110b025c08002d34ee020132f5010143329c020131d92020460401329c0241030131d940020331f920083e040131d940103604012f8902e120100f09012c080120010118010131cf102716040101fe010908130501040101025b0200359d01012d359b0201349501032f349301800302319802e008180811171011065a0b000180010138185003015b01f732b8030302d030ff603708590600,500)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x35e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd027e030233ce204033040235b101030397010303930c0264040031c201980201018001013019180302082f020102021c030128010202bd3292102704021f0102020e0202040c1061040034c0010233e901025b33e70202338f010233cf18020234af010333d41302025b34dd120180040179010101e01f030204087007011802e702316c050102e7021c1008690601381849030132ed083803035832f611101719060232ed0830091848060101e01f03020438060201e01f0306040401e01f05030501ff03020408050301f101081801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c08020196019a0e1104050b07040196019a0e11090803070446019a1f090902131a0802030c090711031d1040090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b2d013f090101e01f0306083306020603040a07090404181b0a0231e901e01f0908012f070301e00f10090b2d060301e01f090b0429060333c9010203061311141c033d0b01019d31d008510f39600700,449) else (if page<28 then (0x5b34b1020201e30103018833d7020234a908018003015b34ba79030134af020a0274050131c2206903015a33d7072059050135c1010333ce1002035d31f102be0904035a33d7074004025c31d701f00e061c200739090131bb02e50927103021070135ba60020201e333ce1059040235bb3120030102be339c27090f0918070101e3329f01f00f180a17070133cf087e030234b10977030233d70a0272040234ce0f314f027006000180010102040c0301020e026f04000180010104020e0301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b208480302019d31d93003032e01e033ac0304018733cf0803040328203f0401329f01b008280e2928070131d908483609050132fa2b57030234a908280710400807011004046904002d32ab018f104011030c0306680b00018001010c01010801020e020803010e010206026703002d34bd02022d34bb020233e3018066030001800101081002010e01010c040803010c0102040402010265020034e801022d34bf02022d34bd0180640400,401) else (0x1c020100f09050101c020100f040201c02018030301c030020401e0100807030501019d1731d22718180902018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c5018601e0031c090830227e0a000180010118039a4d030201ff413b027d050035af01022d35ad0180030133af01fc0d261140060133af01fc0d124421060132ad18039a4e027c0600020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20467b060018039a52030101fc03020301fe014140040103852d133f040102f52040177a050001807702000180010104020675040035ad010134ff010134d6010101e301025b34d4020133fc0101018001012f34bb027104012f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b10940377205000180010131bc4a020135ad027b10040102020c030102bf338b110f18180a1402710a00358a010234e101022f34df02022f34dd020234b30102018934b10180700400,408))) else (if page<30 then (0x30a901087901c0020701b1010701b60a2e02080721070230b801c0172804030199070729111f06035b32af019f59040402ac071a38040401b70a020501c0013703040703021c040603020c101e1a060401cf0107019f1a20030502d91e021804045b32af01b72a1707060301c038010611050202ce062307090e060201e11707050c05022eea6c6a018f10303007032f9f02e10f11040401c81116030501c812150a1f0503018d01c003130a07021608032f9f02e1200305019f22020601af121f030530c001c0031d0405018d0401cb040d050502d40107029101070289010701f116020602e10f0207019d30c101c0030c070a070501e13f0908100f06031f110f11110e0603019d30c10401d20a040c040b090301b709013e080503029f3807050418080509090212200601060b060302b61e1221040402b6102e03052d34b9220f070713080609020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0031c2010103ab010103a7010103a30101039f0101039b0101039701010612203b040133c70106028d31ba07111020320701328c0226030107212f030231c94008030202ee071a280403338627040607072307013f0908101a050131ba3f18180b01860600,462) else (if page<31 then (0x3e010301c03f0504250503340201f00d09020115160a1f0b031e01030e020803011f031d0a0711060301c02007170111060201af1819100f0503200b050703050307080110030617210504019f1031030501c020020501af121f030501af181910040401102908070906041c140c0309040f07030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1020702b7070a040c010e070301b70a040c040b06030401dc040c010608070302b70722030431de0198111804041302ab0a0711050401895a319702bf190505328101072d2f2d31ff040731a701e0020602be0a100807050331a701e007090b050431ff01d010100803060401e0100902044106020291040c010e050431a701e0020702be0a100b04033e070201990711100f1130070232ef0f050407090f1928090201b0070a0709010e0f11090301c0032e0e04030f01a00742040407050c101e0a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050291010702892e020807210101870800,443) else (0x29e091e0108390602029e27010818210602060204111f030f070101d0091e021f050307070a1f121e06030185019f0752040401c02018030401e10e0907050d060102be011903042d2f2d31ff01d709100f080331a701e0100807050301e010090604030401ec0405030338070201e007090f0335060201e01906053305021e120e072905020705030a0f020d191f090202aa0e3a081e05025b32f901b7390f050301b709310e040331de11181904045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060201c106020530c001c30419040401c3040f0a1005036901900f0907270a020e09036001900f09073106056001900f091820030d0803190f200304300f07030501e7040311040404060e030407090f19040502d41602060a072003040a07090f0902019f1e2a030501c0200717040401a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d10030c060202b7071118300503329001042801030819010e0f21060331cf030e1008021e011e090301af121f17040331e810200f10050302d90820030501bd050308130a100704520f0181020199030106031c0201091202020e080713030b1d100106080a070112080f09220203090909013801022020020218010230100202080801870300,510)))) else (if page<35 then (if page<33 then (0x5b01b3019d31d10f102011080301c0032d03042d32fb02062d32f901df0305019f29020534b11c020b1108060301c107073b04040a10080712070707027c01b709012f0a0507022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202080802023e01030e0220030102ba050901182906022d32f901df03050a1008071907031f080101c0300807051d060102ba15090111271807010c10030503042c160801040d110e040302be0121030402be0a1807040301e00712060403110c07080430060202b83008072105022d32af01c00f020f1f0702029e1e0a0e121e06025b02d12f9f02c048050331de01090738050302c910111e040333b511020301a701092e020f060302c910210e04032d32fb01c038040431de011031071006026001980711103806030185019f071c360503019f2435030330b8019f19172905030722070f1a0503019708043d040402a507113004040a1008071118060301b007490304019801a61a2f040402b30141030502c9010602bd38020501a61a2803050a1f110807090712080130010220200202100102380103180802023e01031e010306021001870400,442) else (if page<34 then (0x1f0080703021c060131ad01d00a0e0918060130b801b709200403432ecf02b611091e021f080230a701b00752040330b80106028f432fdf01c00405432ecf02b61a2018060332b101c02117071106015b32af019f241d1f060302c9102f030d050301c03807030e05012e309902b13311070510080201c0201f030401e0180703020c060101d70910030501e007090f03350602018d01c00f070a1f060202801116111805022fd84202a303050837070401a821161a0403308d02e1200304018d01c0160305018d019f280f0a100603019101ac142803050f070201c3041910030c0907010801d80808080a050336080a01019f1031030501c020020501c31d1003040401af2d040c0f060301c1021d13040401c1022d030530f92d031d030d030c08030401dc040c040b0306080101c020100f040319071007050305070201c0201f030401c030020501e0100f03042c0b05030c0302040188090001e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e820020234b11a17030201895a33d70f19073a07010711030d080304113109010711070a0818060202a40b071e1230060102b00f09030d08071929090102af050901211728070102a7080601211d060208070d0b0411060331d8070109100f0f020f09024f01b0220e12050302b8081021090e060201a80705020a020e28080321080719072201870700,527) else (0x2be010602b6010602af300e010918060101c0201e0304019f1e2a17010908070101c0031d030d0f03018e0800101040030120010310083803014001020420020140010220010202b13c06051005020410020101c020100f0401043c0202201c0202300103100c04030101c0300c030401200103100202018d040001e0100c03030638070102c5010602c0010602b8010602b5300c030918060101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c070008043c0301380820030108041c03012010020238081003010838020220010308180202300103100808030101c020100807018906000198071a080741060101cf14100c040301e0100807033e060101e010080705050201e0100f030401e018020501f0080703023c060101b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403018801b60a310404019f2912070721060101c03807031e050101c0300807040301d908010605050201c0300f03021c01880700,409))) else (if page<37 then (if page<36 then (0x40041c030101ff090310251b060131c401c02e1104027901e702080e05026f32a00203400103100103019d3297020402f7090803020206020202a430200303040418030131ef010343319640030210300202328f01034331b602032020020201b927020301d90719100401029107090f19050301e0180f0a10050232fb11170f11090f070140010320020e030102c03c03090705024001032004020201c708111c030c060133cf270434040202b8211e2104021018020201e019080302019f30300408050101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f030204380601303102012b010101c0300f03021c060101c0300f09040201f00f03020418060101c0201f03020c060101f1181817090709070101c03f020501e01f030204080190070010043c030101fe01092704011001020220020120010202100201201e0202319601f0080718050230100202300e02030101c020100e01018f060001b001e0100f040401e0100e0105043807014e02b20e0a080f050418200a0102c3300e010918018e0700,408) else (0x2801012401011e0101100101400102380102040802013c01020404020102c841020302dd010402d4010402d1010402cd380403019505000402a90205070a040242090102bc0409030839060102ad130c080435060102bc010602b9010602b4010602b1010602ad1804031130060102b8142904060915070102b937040c0414060102bd010602b8010602b4010602ad3804060e10060101bb14200d0309060102d9170721040202d0091e021f050207052b29040302cd1721030301ab1129030402d9010502d5010501e9010501c520180705050101c020180703020194070002ec0920030202ec190203101040030120010310023e03012001031004020202023c030102e7022c030302ec290203200103100802020206020204043803015b31e746019a031c09040b0f0a025b33c707111f080729080132cd4002022020020233ab010301f731b6100302019d31e0020402ac370203019d3290070920050101f0030c091b1d1f070140021e01910400,368)) else (if page<38 then (0x2028020131d708100c1b2106014001020820020101f807051d2005020201023801f807111f11011e08012d319602c9010f2f060202d0091e11040210010232ef07090f3008060202c9100f190710060131ef010301b9400202328f20020201d9071908040102cd1b1d030207031e031d18060201c028171110050202d91e11030302b4100f19040430d60119030630d60a101e0a0709070801400206030134a604184404024004020202d9010501e9201803040199060001e0180703023c060101e018020401e5130711040202bf020407030e060201f80703020c30060133ac28020102b8141119121106015b01f731fa2e10050102be37040606040c070202ae37041408050201c0201f030204019807002001020240020120010202080201201e020197040002ba010602b7010602b2010602af010602a71806011105020703040a0a060407030106070a070901030e300a0102a41b0601110f2107014201b607031e1a07070302aa35060111050201c0380601050c100701071101060a38060202a10106070a1001030e27090b0102a7050901070801112008080b0102b7031807112d060201b70c020501c0031d1807050228170321040301960700600101044001950300,455) else (0x1e02019f030001e01e010938050101e01e0111040201e01f090830050101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060133e8040739040101fc0303250402040838030101fc030c0c180502200103041002020808300301400102042002011e01011010020102a4301d030907060101fc0309084b05023c01021c04020102019d020001e01c0311040201e01f0204000601fc03090830050102a83c0303091506014331d90202019f5d020201e01c02019c040002b00711030231d101f807050c050202b007070a040202a50708094f050101f80703021348060101895a33d7030332ff010333cf08020333d4031047040133f001025b33ce20030202b7010402ac0719030233ce0917030202b007110f040233e608020233d7100740040101f807050c10050201ff030e030d3f060120023e030120043c030102a4180d030834060131f302b00707290502338e1802022010020202cb09070c040202af010602a81d07080430060102ad180403112b060108302801990400,404))))) else (if page<46 then (if page<42 then (if page<40 then (0x2b30a022e0807060201b709300b040301a6070034fb01015001010440020101fc03111037050102bc09040330050120010201f804032004011401010e010102b82b0c090401400102380102040802013c01025b32a901ff180a0e2007020404020102cd380403040140010308020201a5040002ad030c1804030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a8080403212006011302a4020308041f1213090102b8050307170a130d080102b811380705050101c0300807030201a4070035b752020102023c030131ef0103433196020301b9010320202001a1040046019a01021c090816080202ab0830071a050101c31c200306050201c03f060318050101c1023c030401c31c2009040301c33c0306040301c03f0504040301ff0603030302b1211e070208100701211718030201fd3f0513040201c31c2011070901a007001e024003010208380301021002020808300301202002011c01014001030208180301401002020808100301019d329002130d05013e02019f0300,392) else (if page<41 then (0x2b001050191071011040231d101f80711040301ff03020c040301ff060b10040201fd07130e2f050131d101f80721012e06015a32ef07082805022d34b8020333de010331e8010310010302ba010402ab0920030232ef28080720050102bc080403211b06010830020218200202211718030133b301024001020810020102b007070a0709200f080101ac040701090f22070202b007071a21050202c9031c12040202b1070831090502020e020132cd01036f31e0020330bd01042f9f02c0400302019d31e0020402bb010402ac37020311030d080304030c0803019d3290020402e307090804012e308d02c91f040332fa1c020b19050201e130be02e8030401cf29110303150318090c0807070140020603014004020201c001300703040601072d01f00f0504012d0e0301a90b005b5b32f5232c050101f008020401f5030721040201f80703021c20060101c030050a09050101c0300f03020401a80700024002014001021001020208020102e30e0302040101c03008060101a7060002b6010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e1201a60b00,429) else (0x2083803011001030220020208182003013010020102080803013e01020e0201af030001f00e010938050101f00e0121040201fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040806010191030c0918160a0201ae09000c04400301100103040838030101f00f030618230601100103042002020818200301400102041002010e01013c010201ff0418052b050201ff04180c2405020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001fc03090731050101f00f091820050102a1030a0334100601019d3290020402e002080b040102de0e050301339001026f32a302022f9f0383020233b20103019d3297020302f7010302ea010302e30c0201ac040002b0070302024906015b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010434a906010840050110023e030110043c030131d101f82803020f04029d0704032d32ab01f80106212f01a90800,385))) else (if page<44 then (if page<43 then (0x83802023e0208030101fe0105011b05030501050c07032007080132a701fd02060635010408014001020802020102b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f80711102001b606004201014001012501f80703152e06010a010108010102f7010302f2010302e3040301b3040010023e030102023c0301100838030101f00e01211d05013010020140020e030102020c030101c03e0105040501b1070001f00f03020438060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f906050517050201f00f0309150502070305050410060306080a0f080502020b010912020420080101f00f0504191f060101f00f03061b050232b301f0010d01090714080202b0010732b301f00e010919060301e331d701f00f091801021d090101f00f0a18061906012801c80f090304090f03160a01030c0903090c0c14080111072011040101090503060a0e120e0901030c0903090c140c080101a90e01090714060301c107070121050413029d0e01091806042d01f00f09011703070302a40f09190213060232862d01f00e01091b040f0a0a0102b31020090801b006000e0240030110083801af0400,483) else (0x21e02021010200301380802010401b9020001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b040201fb0403050930060101a907020501ac04070a0729060101f80703021c050233b2010532ab010531cf01f80d1b040202a5070204319902b10608040332a601fd0c0319050201e1010501c9010501c1010501a907020431d101f8010611050301f80705030401ff03020c040302b0010631fe02a507070a050331d101f8070a0710060201f80711030d050202a50713020c050201e80810030330bf010702b007110304019907070a070920070101f807050c040301fb04080911050202b0071110011f0601319702b028030402b0072102021c060102b00730030201f807062a040202b00707030302b703020229050201f807140418050201e331cf01f807180a0e070202a50723020b1106010106060b08250301b8080006024003012501f9060502013a0701021030030102a4021303022501f8030411042d070102b0010532ab010631d101f8071110050201f906051309210601080103022002021010020201f80705130a050201ff050c10012006010213101d0401329601b107210f12060102a60e0901210f01b70700,452)) else (if page<45 then (0x1db1d020301e018020301f0080403040108020201c5040002023c0301020602020404380301020e0202040c0202080830030101fb04030e27050133c8200202021e0202041c020208180202101020030101ff040d101b050101fb04031e0402081902025b31cf01f906040401fb0411101705010c10140c040131cd0401fb04111f0801c1080001ff0302040830060101ff03020c102001c0070002043c030102f0010204043803010808300301041c0202101020030101e01e01110f0501023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe01090810200601010501030e0a061a0801090718080301be06003801013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc03090810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc0318090f1101bc07003295010101f701024331bc0201400101030902120a021907010401bb020001fc020141040101f903031e23050101f9060a300701ba06003c0101020e3001b90400,422) else (0x2a103180d03080601041c020210100202100103040c04030101f0030c090118060210020201cd04001802e7023104011802ec2e030101f00c03041d050101e01c03090801cc0600101004030101fc03020101fe0101cb030033e0010201895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b34b00203015a33d6030331e0010308010302be010820040110021e030110041c030101ff03051018050133d001035b33ce20030202b7010402a40719030210100202180810030120020e030120040c0301101008030120010310020603012001031004020202020401c9040001f0080703021c060101e0100f03020401c807000220020120010208010202100201100e0202080602030101e01008060101c7060002fe0703040a07090107010901c60c000801020420020133ec07110301080102041002011802ec290c0401100808030101e00711030201e01008070401100c020218040401c50400,360)))) else (if page<49 then (if page<47 then (0x81010030133d018020202a407110801d9050001f807030e10050101e101020411070901d8080006022003011c010102101003011801021e020803011e0102060201d703002d33f3020102b7041f030101f80601111005015b33ea040301d60500080102042002011e01011c04080301040402010201d5020002b118020202a20d11020b050134ca0102349c010233f301025b01032d33f1020202be010302bb010302b6010302b3010302af010302ab1c0201d404000390010210021e03011004020202021c030102ec091010040103a0010220020e03012004020202020c01d1040001f00f03020418060101e01f0302040801d007000e0220030110010302081803011e02100301200103020808030110100202020e0201cf040003b1010101f00e010918050101e01e01090801ce06000c04200301040818030101ff030910140501101002021c0410030120010304080801cd0400,343) else (if page<48 then (0x2d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c030104040801ef040004020e0301040c0401ed040008020e030108040c03015b34aa020301e333ce08030234aa010402b7010402ac07010801e9050006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b05015b01032d34bb020201e333e102023389010233cf12020234b1010302be010302ba010302b7010302b3010302ab0c0201e40400020602020404020201f90602180401020e0202080810030130f201fd07030e0701e1070031db010101ff030204081001e0070002041c030104041803010390100201021e0201df040001fe0105040810060131cb01ff0501080d0601de0800020e1001dd04000102030408020e0201dc090008021e01d90400,349) else (0x1c8010101c4010101bf02c9020001ca010101c6010101c1010101be02c70200359602c1020035a002b7020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001ea010101e1010101de02a7020001ef02a1020035ba010101ec029d020035be01010280010101fc010101f7010101f4010101ef010101eb0299020001f90297020035c6010102880101028401010280010101fb010101f7010101f302910200028a010101fd010101f9028f0200028c010101fc028d02006d01fe020201fc020101fb040002020401f9040035b00101358701012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f504003589010134db01015b34b0020134ad010133d60101018901025b33d401f30300,311))) else (if page<51 then (if page<50 then (0x182039b02000198010101940101018f0101018c01010187010101830399020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019701010194038d020001a8010101a40101019303890200018f010101870381020034d80101018d0101018602ff020034da02fd020001950101019102fb020034e6010101a3010101a00101019b0101019702f10200019c0101019702ed020001af02e9020034f6010101b4010101af010101ab010101a7010101a302e1020001bc010101b7010101b4010101af02d9020001c4010101c002d102003588010101c202cf0200358a010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc02c90200,296) else (0x5501014e03cf02006301015701015403cd02006501015901015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a01017e01017603a7020001900101018c0101018303a1020001920101018501017e039f02000194010101870101018401017f039d020001960101018d0101018901010186039b0200,241)) else (if page<52 then (0x27010123048102002d01012901012501011e03ff02003301012f01012b01012701012403fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901012e01012603f702003f01013b01013801013301012f01012b03f102004101012e03ef02004301013701013401012f03ed02004701014301013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014c03d902005f01015c01015801015303d102006103cf0200,224) else (0x2b37ab02002b36ff02002d36d102002d36cf02002d36cd0200018701012b36a30200018701012b36a102002d35f302005901012b35c902002d01b60201590101018b2d02012b35c702002b359d02002b359b0200029001012d34ef02002d34ed02002b34c302002d34bf020041348102004133ff02004133fd0200019b01012b33d1020002a701012d7133d0030001b301011533bb02001533a502002d33a302002b32f702002d32c902002f04810200,176))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101).symm
def seedValue (i : Nat) : Nat := bankIn (if i<3365 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<3365, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3009,0x6b274df9ba08003e81d20d005c0168082010,45,0xbc10dca1ba0331065f089010c41a0833f0e6009e822e85a1023016b417404d30a7a1a9c0f9055c18b031805dd0bb30c901cd82a306e1149c04146148d241a3e155008f059316e2000c37d870e1804158038d055f⟩,
⟨3009,0x3593a6fcdd03e81d20d005c0168082010,15,0x46039806a718262f405e0859316e2157c0018d240e6c151868f8560⟩,
⟨3365,0x3593a6f0808168092041,12,0x2301cc03538c1317a0157c0018d240e6c151868f8560⟩,
⟨3366,0x3593a6f07d03a01780b80308168092041,33,0x18c007a1aec0dd06240ba218040888b830dca197c58a8b1219ea33ac3980117022c04602d6855f188431286920d1f0ac0344432405b90210000c30c0d25⟩,
⟨35,0x4600aa0490208080032005,2,0xd00023⟩,
⟨3366,0x3593a6fcdd03e81a00b802d0124082010,21,0x2303d80d743488aed0d4a1a806930d250abe000c6148d240e6c151868f85600ab2189c30c0bc1⟩,
⟨1338,0x6b274de0fa06802e0122041,42,0x36084de0cb8138c5f207300d4e1bf42ad8c1317a02fe439c8cee15d832d83fa85930b2c34985e085510a74157c2a38d1e18c634906898d1012bc15502ae07360a8c347c2b002401a441c38601071a⟩,
⟨203,0xd64e9b82020fa05c02440b4041,56,0xc86156806589e004f00a5418982bf06540c8020e83fb13e02f9063106c10828132019904de0a6a14d832e062609c614fc29f03580e601a9c37e8c1317a02fe439c855f0006347861c0c631a48344c688095e0aa8157039b05461a3e1580691070e18041c686830618⟩,
⟨365,0x3593a6e07d03800fa05a02c0120082010,37,0x32108b007cc2570d03189a174c0b68c620bfa17c402404c806940cfc090033204ae14d832e06260a8030a461c0c581a48347c2b005461a0c026430c000306b01a9c2ae0554⟩,
⟨499,0x6b241f40e807003641a00b80488168090041,41,0x7b4135022d853289a214a42e0c53d8b05162a2c485e20b1d19ea332467d0c7819d633a86778add18101cc00b68bb40c86151c2ac82400c4e18605dd0bb30c90157c39b05461a3e1580065853a⟩,
⟨1019,0x69b846221d0fe07702000fd07d03801a80d005e02440c2041,25,0x53e0dfa23dc48187b4116826a04d609a217062c545890c080abe151c68f0d241a3e15806898d1012bc15502ae0c78⟩,
⟨365,0x35920fa07403801a00b80488168090041,45,0x7a50efe23ec1a68d03053c132416e84db066405b427185400e600fec67b0cca19d42b945748aea15b607cc2af85471870349039b05461a3e15802ac8240180434185d986480c4e186006583580d4e14e82ae0554⟩,
⟨365,0x1ac907d03801a00b80488168090041,9,0x53f0df605b435385600e1c300838d053a⟩,
⟨499,0xfa07103401940aa041,9,0x3620d8c03500018d241a3e15802718542⟩,
⟨499,0x6b274dc10007483841a00b804881f40b4041,25,0x33311e60d7429c0be40d8207cc2a104e30ab830e06920d1f1a4418603588bbe0dc21bec527070e18041c682b0055f⟩,
⟨499,0x3593a6e08003a41c20d005c02440b4041,25,0x3a8055607b0479835d0a70302039801f308e8293837d86e10ab8349068f856004801c38601071a1a0c1ac45df055f⟩,
⟨365,0xd6483e81a00b80488168090041,24,0x11da2c143488c8316342bb456f81f3176c2ef8358816d01962ee83138bb30c3019202af87360a8c347c2b0053a⟩,
⟨499,0x1ac9cdd03a01c20d005c02440b6041,16,0xca626cc4e586960d2e1a445768650177c2f40358855f0e6c151868f8560⟩,
⟨819,0x11887e41d00ba05c02a4122087,3,0x23dc3c087a5⟩,
⟨866,0x3593a6e08003a01b00d005c02440b6041,33,0xa9e03ea0c9c380845f0a7c0ccc6718ae515cc2ba42af85471a481cd82a30d1f0ac0090060104d00cac0bcc18e0306057e0a341ac06a703e634182ae0554⟩,
⟨1053,0x1a6e080816c082020,22,0x22c06fd0652304c5fc87390abe34786898d1012bc157039b05461a3e15802680656057e0a346830554⟩,
⟨499,0xd64e9b81d00d005c02440b6041,37,0xa9e0f001cc048201a507501500380802201520d241a4064306c410741ac06a703e615702a380031852316069207360a8c347c2b00c020cac0bcc18e0306057e0a346830554⟩,
⟨499,0x6b274dc0d005c02440b6041,13,0x3a801e2293837d81f30cac157c00185600aa81c38601071a⟩,
⟨866,0x36fda6ece883a4092041,11,0x40c2678a4e0df61b842af8003186c349068f8560⟩,
⟨498,0x1ac9d3704001a00b804881c4092041,29,0x5430a7a0ccc3538cef075007c856e80e7023c157c2a38c36048034185d9864803e60d8808280031852349068f85600aa81c38601071a⟩,
⟨1224,0xd7b6b2435210007402e0092041,8,0x22c1a803218ced15d432502af8003⟩,
⟨203,0x35920fa06802e0122041,35,0x14e038f06a006ba119c0600023016a0f4c14483a80aa0132038081f206c404140b680cb0c3019200f9853a1a441c3838d0c020ab8000c6148c361a48347c2b00554⟩,
⟨365,0x69bb3a21f00f006403180f207403401500910390180092041,30,0x45a08b015241ed03f0069608f213580700103058a0f4c144855c0a8e15506830bf90e02039c1d40c361a48000c2af87360a8c347c2b006a0⟩,
⟨498,0x36fda6ece887c03c01900c603a01a00a80488180092041,7,0x1af836886c702da30106910560⟩,
⟨499,0x1a6ece8878036c0f107083601a00bc05c02440e604101800a404e019,29,0x493157623b4254873401621cc020b84e3048e093012800970a8e30d869203cc01a2000c6408cf615e02fe439b05461a3e15802af8711⟩,
⟨499,0x69bb3a21e00db03c41c20d005e02e01500910398180082008,36,0xf6a22d0482069604f20a700f601f302de119c06407110a8e30d86920d131a2025782aa055c0480341068303cc01a20ea00018c7515e01a805fc87360a8c347c2b0055f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨365,0xd3767441d00d005e02e01500910300168092041,43,0x2a0454e87e108f2135826c0af801c0040c0b683d303e6328056f86461a2c07c86718c6d18ea2bc057686a00a8e344c688095e0aa81570683004617f21c0407383a8186c3490001855f0e6c151868f8560⟩,
⟨365,0x33a20fa07403401700a80488168092041,46,0x4da03fb199633dc6708ce6153e2a7813c83271208032038b027f05380a2406003580d6205b45fc870101ce03441e603a80abe000c6148c361a48344c688095e0aa8157039b05461a3e15802ac8d041a0c344468a00cb⟩,
⟨498,0x69bb3a21fe08003e81420710308160092041,25,0x662157a0d04197843308b0168429e855f1870316039b05460d620d602ae02810180000c6148d241a3e15802aa0d06⟩,
⟨498,0x1af6d3767443f01f00d484001f40e806802e01600a90508184092041,29,0xa6d0ab02f705408a9d0de61c040f9064315f02ba82af8d131a2025782ae07360a8c0a7006000031852349068f85600aa8341867d0c91⟩,
⟨498,0x6bdb3a20fa07403401700a90488184092041,52,0x1162256442d048e091420b419783210866116037e8c0a17f21ce40f907d9191831dc64e0c93192a32443c087800efe0a5414e028101800d60358855f000634786148c381a48344c688095e0aa8157039b05461a3e15806830d111a28032c3d28547⟩,
⟨499,0x1a6e08083a01700a90488180092041,28,0x14781e0408f02950a86199416286fd18142f405fc87390abe000c68f0d131a2025782aa055c0e6c151868f85601a0c1e942a386a0⟩,
⟨583,0x1a6ece886a01d00ba05c02a4122087,3,0x1dfc47c07a5⟩,
⟨700,0x69bb3a20f207403841b00bb05c02a40e2041,15,0xaf060407300a84150c2ae055f1870349068f856008d20a702aa0d06⟩,
⟨365,0x19d107d03a01a00b80488168092041,39,0x1c0447d02bc0f080b380af82c503400afc1a9009a053826b04e3024715d407cc35001f20f4a05b42af8547000630a46920d1f0ac0344c688095e0aa815706820d061a2234500658648⟩,
⟨365,0x7d03a01a00b80488168092041,38,0x4d98610133c2ed84e586960d2e320c57688f315be2f4016282da0c860ac4011829e0a5e0d4c5850d0302da16e42af8003185234906898d1012bc15502ae07360a8c347c2b00648⟩,
⟨498,0x33a00e806c03401920ba05c02440c0041,26,0x45a0859133c1f104e5886f0d2c1a5c6418c7815d82bb44798adf17a00b142af87360a8c347c2b007a60a8e0a786818554⟩,
⟨700,0x69bb3a023106802e814009104702200c2041,14,0x480070114aa14f845a88f710b21d9c2a38d241a3e15802aa0c78⟩,
⟨866,0x33a023108003e81b00d005d02e013a09104702200c2041,27,0x2c485770701181014f819388f708f2216845889a80ab8157c6920d1f0ac015641a982bf053c340c2aa0c780578344468a00cb⟩,
⟨700,0x67402000fa07403601a00c905d02e0122041,36,0x156e2b402e98b1a019426fc4e002fa12b20d8815e0b890f8832343fa088e15b02bb02ae055f000630ac69205540e6c151868f85601a22345006587a60a8e340c35881f2⟩,
⟨498,0x33a00fa07403601a00c905d02e0122041,29,0x84008f214f819386fd18262fe415e01f20abe151c68f0d241a2634404af055c0e6c151868f85601a2234500658353057e0a786818554⟩,
⟨700,0x34dd9d00808364110041,27,0x119037e826f17f21ce42af8d1e1870344c688095e0ab81cd82a302410c8630a46920d1f0ac0025c00182bf053c340c1a98554⟩,
⟨623,0x34dd9d006c82200e2041,18,0x13784640a7a30e035002410c8630a46920d1f0ac0025c00182bf053c340c1a98554⟩,
⟨498,0x19d007d03a01a00c905d02e0122041,42,0x2570b77017829a85308a5517122a045c88a9d15380e88380826f19c62b4856c02bc01522d6c5ae06a00c8607c814f0d0706a6340c2af8003185234902aa07360a8c347c2b00d111a28032c3d30547⟩,
⟨700,0xd7b69bb3a20f107403641a00c905d02e0122041,28,0x14de1cc02ac054015020d3454e8a9c048e338c64b0ad215b024105fc85471a481cd82a30d1f0ac02d705ad855f06b01a802ae0554⟩,
⟨700,0x6bdb4dd9d107403641a00c905d02e0122041,37,0x491065e0c842198762193811605588bfd19263244199083a048e23e029e853e0dfa0af01ac0b5b16b81a802af8d1e1870349068f85601a2634404af05540ab834183d30547⟩,
⟨866,0x1a6ece883601a00c905d02a4122041,4,0x108023e02af8547⟩,
⟨1075,0xd3767441d00d006482e81700910388168082020,35,0x2760476864602842144641888e15b02bb057683280e720d342af80031852344c688095e0e6c15183d3054707980ea029f0d241a3e15802aa047406c40af0324055c⟩,
⟨1075,0x69bb3a20e806803241740b804881c40b4041,44,0x53202d845a09cb0e281a5834b86730c8c21640a107c410a231e04470ad815d82bb41ae8699086611d029f055f000630a461b0d241a2634404af05540ab81cd82a30d1f0ac034183d3054707500d8815e0648⟩,
⟨498,0x7d03a01a00ba05c02440b4041,35,0x22d8529085a15021f1054e8a9b111c338c63a8ad815d824105780bf90e0210cc15e01f20abe1cd82a30d1f0ac0344432407a60b2405b44af05540ab834500658547⟩,
⟨700,0x69bb3a227e08003e81d00e606c03401920b805902b015009c02080c0040019,15,0x212c5bb8bd6014a256c1d405470006349068f85600aa8156456c055f⟩,
⟨700,0x7d03a01b00d005c02440b4041,41,0x2d30a7a1bf43f302bc0bda2e2442908310fe822385760d1e0ac0344c68807a60a8e299855704690538325856c0739066a0d484d609c61a0c344458501f20b2405b44af05540ab83450065855f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨365,0x3e81d00d005c02440b4041,33,0xb0618102b441938b5d16b62d7035002bc0e720cd415f8352053811a458509ac138c07c82c9016d0abe25782aa055c0e6c151868f85601a0c344468a00cb⟩,
⟨498,0x6a701d00d905c02440b6041,28,0x48e32581d40ad80b2402a420e80c006b01a80321855f0a8e000c6148d241a3e15804af055c0cac0a342aa02f3060c0c706830d11⟩,
⟨241,0x1a6e07403601a00c905c02440b6041,41,0x85a039c1f10007088e0ad231d457606b512082bc05fc81760e0202d402100f101a20ea023083620f4c157c2a38c361a481cd82a30d1f0ac0193432b02f3060c0c7004b8003057e0a346830554⟩,
⟨241,0x1f40e806802e0122041,36,0x7a6040c1d4024715d42f4016280c00b2403c40f902f3051a1958183031c0c9a13400b6855f0a8e000c6148c361a4825782aa055c0e6c151868f85601a0c344468a00cb⟩,
⟨365,0x69bb3a210007483841b00d0048816c092041,19,0x193c51f88f80f4a0bcc0818650060c0c70268055f0a8e000c61b0d241a3e158068306e1⟩,
⟨498,0x69bb3a210007483601740a90488124082019,23,0x23b43b28c8305a228fc51f08f80f4a1bd82af85471a2634404af05540ab80b1406000031852349068f8560⟩,
⟨700,0xd3767442000e906c03401700a80488124082019,40,0x11680d484e587b401521a5834b8c75059c2b845780bef08f21c0426b00b501ce040c1d4055f0a8e30d86898d1012bc15502ae07360a8c3418370864802da0b1406000031852349068f8560⟩,
⟨365,0x69bb3a210007483601a00b80488124082019,27,0xd480af89ac138c0b380f90a4c057819200b682c50180068015f80970abe000c6148d241a3e15806898d1012bc15502ae0d06⟩,
⟨365,0x34dd9d108003a41b00d005c0244092041,25,0x2920d442b8829f87a51488290c52606f6052a0a200b6855f0a8e30d86920d1f0ac0344c688095e0aa8157068306e1⟩,
⟨365,0x1a6ece883a41b00d005c0244092041,23,0x293035103a80a7e039c37e8bd017f205b42af80031a3c30d86920d131a2025782aa055c0e6c151868f8560⟩,
⟨185,0x1a9cce883a41b00d005e02e0122041,45,0x93b124e256834b086719a633ac63c0ae215ae2b600f6053c0a5c02e429f8ab117f80ea03d306f816c82d945b68b670b1e16480b6855f0a8e000c61b0d241a3e158068b8d131a2025782aa055c0480341868886e1⟩,
⟨365,0xd3703a40c2041,5,0x7010abc14fc3588560⟩,
⟨498,0x1f40d005c0244092041,49,0xcd519dc1a5c57a0bb6177418403478c08065011d052602ce0562008c2978003185234906840353057e1bf426304da1a3c344c688095e0ab82f4039b05461a3e15802af88f3058a0a78681855401721a800b68d1101e234500658559⟩,
⟨185,0xfa06802e0122041,42,0x4ec0cd30650320c571047415b02d905b2858f0b2407c84798bd00dfa0b1415f84c6053c0d4c26d0b0a1a0602e4350016d01e2344468a00cb0abe34786898d1012bc15502ae07360a8c347c2b00559⟩,
⟨203,0x34dd9d007482400e2041,18,0x167058f149814dc14f05441a10340c2af8c291a48347c2b00d131a2025782aa055c⟩,
⟨241,0x34dc0fa07483841780b805482400e2041,30,0x4ad09f3136e297466e8ceb16242c54571043015e42ff051d0a441486163c526095e0ab81a80357855417a01cd82a30d1f0ac0157c3850466⟩,
⟨241,0x1a6e07d03a41c20bc05c02400e2041,15,0xbc0d303a801e2032c2330003186c349068f85600aa81b846820d06⟩,
⟨498,0x1a6e07482400e0041,24,0x10a07f81c184d909b4108c20704c60dec1c042af8003186c349068f85601a2634404af05540ab81b846878d06⟩,
⟨241,0x69b81f40e905e02e0120041,13,0xa0058a14b8078846603e4000c6108d241a3e15803578554⟩,
⟨689,0x1f40e906802e0082018,40,0x3b0006013c0108013201bc049014f046418605e08281051a308461580e1186c04146148d241a3e068c2c9835101f211c02ae06fb00062dc468a0d11149c344807885590ac0157c05c8554⟩,
⟨205,0xfa0748340170041,62,0x34f8cd5171c33e02f70b15170401e053585d107060e180ff00cd081e343432a838f0b40132817083280644009015f82b106a204780d1810501f203842c9847016e22f4052706fb1a281a9468907171a2203c42ae055f000630846148c361870349039b05461a3e15802ac88d60d401abc05c8554⟩,
⟨248,0x1a6f07d03401700710248104060019,47,0x2385c101f40b4016f058909d80c300ca031e82ca06a2009007c01a005dc0afc2ae0c291a48156446b0d141a222bb46418adf19ec2b946020d12019a2f4035287360a8c347c35006af017215502dc811e0ac0000c38b855f⟩,
⟨689,0x1a6fcdd03e81a00b80388124082018,31,0x1a1413c8bba0c4e01bc0490bb30c303498324028d06a234102af80031856349039b05461a3e1a8006686a50d5e02e42aa0d141a2230106890560⟩,
⟨700,0x34df9bb07d01c40c004902080c0040011,31,0xc8825783fd095c01e02e985ee171216c802885d10296006c6108c380aa834445e806a50e6c15182af83a601ce30d86920d1f0ac0000c0cd8232⟩,
⟨689,0x1a6f07d03401700710248104060011,30,0x324808e170016f034b06910a700d7415e02321a2834445768bd00d4a1cd82a30d1f0d401abc05c8554019a04782b000030e2e157c15880f8⟩,
⟨631,0xcbb82600b6018,3,0x9dc183031c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨248,0xd3783e81a00b80388124082030,37,0x9bf133c2c683428bb61774189c5d985380c30192013b81fe056203e008f000311ac1c5c68a0d11180834486418adf019a1a805e806a50d5e02e42aa07360a8c347c2b0055f⟩,
⟨689,0xd6483c81d00e106c02240b4041,14,0x4a68627176618603240bd00e6c151868f85600abe1e9c3d68547⟩,
⟨248,0x69bc1f40d005c01c4082030,41,0x94d174a2c3019402bf051a0ac41a883a603021eb43d381a514621e602c980f80ab8151c2ac87171a2834445760cf615ca301068900cd17a01a9439b05461a3e157c2b006a00d5e02e42aa070a⟩,
⟨248,0x34de0fa06802e00e2041,28,0x4ee0ac40ff02ee0f0c08b0238047901f015702a386a01a28344457b0c041a2403345e807360a8c347c2b0055f0d4a1abc05c8554⟩,
⟨556,0x35920f207883a01c2090044816c082031,9,0x54f08b611e446b06a00d5e15502680657⟩,
⟨700,0x6b2443a0f207883a01c20d805d02a4112041,2,0x50e854f⟩,
⟨821,0x4520f1074039c112041,9,0x7ae17d82fa42af85470e6c151868f8560⟩,
⟨700,0x69bc45221d0e406201e20e80680240112041,26,0x4a68ba516822f6019a884f11220af03d687a70a8e23583500d141a2230106890bd00d4a1abc2aa07360a8c347c2b0055f⟩,
⟨866,0x69bc1f40e506802e00b6041,64,0x17222e245c985d3170a09d02e8815706480cb015f80970caa0a341a880f909c6116c0d187300a9a2c505f2055c000630846148c381a48156446b0ce319ec2b946020d120b261e5815e070101f033b46750ae918d62b7c5760bd00d4a1cd82a30d1f0ac0157c2a380cd0d401abc05c855409a0195c68a0d11⟩,
⟨1075,0x1a6f0ff07e41f40f107203841b0041,14,0x5d4055d17862f602af87360a8c347c68a0d11180834482b00ceb⟩,
⟨248,0x1a6f07d0340170041,38,0x4df899e16341a145db0bba0c4e2ecc30c06480a700d885f204330e0203e067d8c8315ca2ba456f8bd0180834503528d121a22157c39b05461a3e158046b06a00d5e02e42aa00cd⟩,
⟨866,0x1f907d03c81e20e106a0340170041,25,0x99e137e1a1834b8b1a17742ea05ce88d615da03346408af017f21cd82a30d1f0ac0157c35006af017215506750ceb⟩,
⟨1075,0xfa07a03c41c20de06a8340170041,28,0x17122ddc5c88ab716382af04df899e17001a1834f869711ac2bb40668c8119f62bc05fc87360a8c347c2b0055f0d401abc05c8554⟩,
⟨866,0x7d03c81e20e50708340170041,57,0x13d097012dc4620891095c2d305558a81143a2ddc5a0892417262a6c498092d13f224c449d09b3171226785c709cb08662ea81b10cb019dc33b46758cea15c62f905ef05470006156446b0c711902338c5780c6b15be033435006af017215505fc87360a8c347c2b0055f⟩,
⟨866,0x3e81e40f10708340170041,28,0x14f0234c5108b1e14d82a585f60bdc17ac0d882ae00f81930338c67d8af015be033435006af017215505fc87360a8c347c2b0055f⟩,
⟨1075,0x10e87f83e010007f83e81ec0f107703a01a00b1,3,0x296058f0a6c⟩,
⟨1115,0x8843c010007983841a00bc05c0290130060,8,0xd2c24e449d892412b41a805fe0ab1⟩,
⟨1124,0x7c01fe0f1074034015a0a5,3,0x2a6c4f889f3⟩,
⟨866,0x1f40f10708340170041,28,0x153a285054089ed14a4119022d8ceb15f02f8c1b10adf0ab2235857680cd19c62bc05fc87360a8c347c2b0055f0d401abc05c8554⟩,
⟨600,0x6d43539a6ecff67472ec1a807883601a00b002080c0028011,14,0x4003a80d98096054b055f0a8e000c61b0d240e6c151868f8560⟩,
⟨600,0xfa0788340170041,59,0x1b300400be9075010cc510825819d42ee868604340132050869101fe0992115409206461a061c3814e8281051a0a785730d140cca0b1435106a706c433ec6718aea15e02fe42af8003185230d86920d131a2025782ae07360a8c347c2b008d60d401abc05c8554019a341068300f8⟩,
⟨866,0x34dc10007803a01c00d005c02c4120041,35,0x1eb03cb88d41a4419182c90c980e1c0a340500ae51a28199416286a20d4e151c0018c211a48347c68304660dfa34782b00d131a2025782ae0aec0abe1a803578554⟩,
⟨1075,0x4001f40d006482e0162041,35,0x2c7853c8a7819f62ff446a8ae217ac27b84f8088010a420c444707ac0a8e1cd82a30d1f0ac02ba857608d419362b7c1b100f8019a1a8035785540abe02e412c055c⟩,
⟨1075,0x6b202000fa06802e0162041,55,0x102421b00f614ca174058a8b821a1833d434f84c919d62e381910ae805a20afc60400a00860164868a0003184230e069207360a8c347c2ac88d606a2341823306fd1a3c15806898d1012bc2bb446a0c9b15be0d8807c00cd0d401abc2aa055f017209602ae0433⟩,
⟨1109,0x1ac911088743f810007e83e81d00e106c02f0162041,15,0x2c6852c0bba14ca2ea05d28b15161830202af87360a8c347c2b00c02⟩,
⟨1075,0x2000fa06802e0162041,48,0x864340c158829e09ba0afc260854209c60ca0398045519ec33ac6750ae515d2300821988d419362b7c1b10c631a481cd82a30d1f0ab20d4468304660dfa096068f05601a2634404af055c01f02ba82af86a00d5e02e42aa00cd⟩,
⟨1115,0x3593a6e0d403a01c20d805c02c0082039,12,0xf0c0ea01588d03051a0a7815f83cc0a8e15506830c02⟩,
⟨1115,0x6b242000fa0708340170041,46,0x4df8b1a133c2ee84db8ba8174a2c4858609d818100ca022d8cf619d62b945748c020e6c151868f855911ac0d4468304660dfa096068f05601a2634404af055c01f02ba8576843319062b7c06686a00d5e02e42aa055f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1124,0x4001fa0fa0708340170041,31,0x2e745dd0bfd163426fc4cf09dd136e2c485860cf519d633a857409d818101cd82a30d1f0ac0156446b0aed19062b7c06686a00d5e02e42aa055f⟩,
⟨1115,0x2000fa0708340170041,32,0x750340c420029e0b240afc1e604300650119068a045b0abe151c68f86a00d5e0d4468304660dfa096068f05601a2634404af05540ab803e005c8433⟩,
⟨1075,0x10007d0340170041,36,0x3020ea00d308400b24340c050029e1a28199416286a708b610cc2af8547000630846920d1f0d401abc6820d0608cc1bf412c0d1e0ac0344c688095e0aa8157007c00b9⟩,
⟨185,0x7d0340170041,45,0x54e0f580cbc34c8d030284164814f0d140c8c10c016286a20d4e10746098bd00e7210cc23306fd04b00d4468300f8019a1a8035780b90abe151c0018d1e185230e06920d131a2025782aa055c0e6c151868f8560⟩,
⟨205,0x1a6e08082e4082030,26,0x1dc869909520ea029f0d2414562ae85e8035306501bf45fc8d1e1a2634404af055c0984304c39b05461a3e15802af8554⟩,
⟨205,0x8082e4082030,22,0x13d02b50d4a033419404c218261bf45fc8d1e1a2634404af05540ab82f285e807360a8c347c2b0055f⟩,
⟨205,0x404172041,24,0x8ac34502698d1108c411d00668bca0dfa2f405fc8d1e1a2634404af05540ab81cd82a30d1f0ac028ac55d055f⟩,
⟨248,0x33740b90388184082031,10,0x68a04561a22134c23a055c0aa828ac55d055f⟩,
⟨600,0x34de10007883a01a00b003e81840b4041,19,0x2a5c37285960a6a04640018c631a4818605dd0bb30c903450688855f0e6c151868f8560⟩,
⟨600,0x1a6f07d03c41d00d005801840b4041,25,0xbc317682c505de0cfc19ee33b454f873004b02ee85d986480abe1cd82a30d1f15f8033405c8d141a2230106890560⟩,
⟨600,0x1a6fcdd03e81e20e806802c00c2041,33,0xb9117122a745bb8ce513d432d86598bd80fea2a582c9859601800a3412c0547000630a469207360a8c347c2b009f616022adc55d055f019a02e43578554⟩,
⟨1053,0x2000f107403601a00cf06482c0122041,10,0x6728a9d196c2e443fa05470e6c151868f8560⟩,
⟨1075,0x1f40f107403941b00d006482c0122041,12,0x13d22e145bb8b89083a27d85808ab71574157c06680b9⟩,
⟨708,0x69b81900b90308168082019,20,0x5880ea030c00a91a280b682c9095e14562ae82af83580ab8155006000031852349068f8560⟩,
⟨1053,0xfa07883a01b00d006482c0122041,24,0x109e32d42f10ced152e2ef05fe85d316ee2f585c48433083a2a582a387360a8c347c2b00ab71574157c06680b9⟩,
⟨248,0xfa0700340082031,39,0x181c15780ae01780e301d4071401522d703218b5b083a0b10324027f08c20d6012c055e0e0203e0357846208f2000c6148d241a3e15806898d1012bc15502ae0a2b157402e42af8bca⟩,
⟨188,0x69b81e60b90308160082019,15,0x2f01c603a80152000c6148d241a3e15805158aba0abe0d602ae0554⟩,
⟨687,0x375610007e83cc1e20e806682f0160091,5,0xcf519c41cb84808733⟩,
⟨687,0xfa07883801b20d006482c00c2041,34,0x1fd8cf5199233886708ce6153a2e445c48b77055e2a545ae0b5b0e6c151857e0ab71574157c06686af064e0d6012c055e179415502ae0d1f0ac003e026100b9⟩,
⟨188,0x69b81e60c805c81840b0041,12,0xb240a2468a00bc18041c582b0095e0aa81570515855f⟩,
⟨687,0x7d03c41c00d906802c00c2041,30,0x5d583fb162433846730ccb19ee2a7854f80bc055e0c9c1ac02580ab81cd82a30d1f0ac0130857e0b01019a02e45e500f80d5e15502af0643⟩,
⟨1019,0xd3766e81e20b105401840b0041,13,0x90401dc03bc1d280031852349068f856011fe24003578554⟩,
⟨687,0x3e81e20e006c83400c2041,18,0x14380c00b7216581fd82af0c86000c6148d241a3e158051580b90abe2f283578554⟩,
⟨647,0x69bf3740f106402c40c2041,10,0x6002870b26000c6148d241a3e15803578554⟩,
⟨1075,0x34df9ba08003c41d00d806802c40c2041,23,0x2ee85d98bbc0c9033b80fa8cb60fee1fd41438c041a283448688855f0a8e1cd82a30d1f0ac009003578554⟩,
⟨1110,0x34dd9ba11882d815c0ac02080c0052020,13,0x210084129c14e0a5514a415700018d241a3e15802aa0d0f⟩,
⟨1075,0x3e81e20e006802c40c2041,32,0x17ac2fb05fe8b14177833e46778456064e0e941ac0433120023fc2ae07360a8c347c2b004c215f828ac55d055f019a02e45e500f80d5e15502af02af⟩,
⟨1110,0xfd07d03c81e20e80730340160041,11,0x33dc58a0a9f17ac1cd82a30d1f0ac02bf006680b9⟩,
⟨188,0x1f40f107003400c2041,29,0x5920b62345005e0c0208ac0c9c1ac041d152c096021982af0abc157c6898d1012bc157039b05461a3e158026100b9179403e03578554⟩,
⟨600,0x1af607d03a01b00d00388184082030,37,0xb150e601b9408c84390b261fd465a8cf519da33ac5de054700062bf058080cd0d5e14f43000ab715741c5c5dd0bb31a28344429f0a2b017234902aa055f0e6c151868f8560⟩,
⟨687,0x26607d03a41500710308104074030,27,0x174c2f804350366043402e010501c218fc2c9844916e21b840018c29186c3108630053d0c003450688853e1a48347c2b00554⟩,
⟨188,0xfa07003400c2041,43,0x19782ba033f0668043421c85b504f41658172864304b00abc32b8d140e2e344430006ac09a614f829e86fd0178000c68f0c4218b0349068f85601a2634404af05540ab828ac55b8aba0172157c5e500f8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨131,0x7d03801a0041,45,0xcb519da22385de01ea1774020c42881420750164829706461a060a24140828d053c345033282c50d4a1a9c35000bc1a082f282a38003185234906898d1012bc15502ae07360a8c347c2b00a2b1574157c06680b9⟩,
⟨188,0x9984520fa07403841a00c90500244110087,13,0x5e10ba62ddc42c8b890f88213c3fa07f2196a31d835006b1⟩,
⟨129,0x1a6e07d03a01a00c90390104074018,39,0x26cc4cf0ba913962ef034b0697190433b466a00bc03d807a80ff008109520ea0681829d05380a782a380030aa81cd82a30d1f0ac028ac55b8aba0abe033405c86a00d62020c6820d06⟩,
⟨248,0x69b81c20a805081c80ac0540240104032010,13,0xa9075015ec10201f4000630a46920d1f0ac01ac4683035d⟩,
⟨248,0x3591a6e11403e81d00d0039012008203a,49,0x45a00d4090007c035d0d2e2e385c485f00ba02ddc5c0092c168204b03138bd617402fb05dd0bfd177833b466a00031842349068807360a8c347c2b0093e160228ac55b8aba0abe033405c86a00d62020c04085921a2825782aa055c⟩,
⟨106,0xd6409981f40cc02080c0032011,14,0x3505f00ba02ddc0018c211a48347c2b00d1012bc15502ae0209⟩,
⟨600,0xd3702a00a00410180080022008,9,0x1550a6830846148d241a3e15802aa0240⟩,
⟨687,0xd3767441720410180080032008,11,0x8425483a80ab8000c6920d1f0ac028ac55d055f⟩,
⟨106,0x1ac8d3703e81a004402080e8032011,38,0x2e9806c17120aa05c702f50d3e00980450d021a060abc301825800d41168104803e0480000c6108c2b1870349039b05461a3e15802610a2b156e2ae82af80cd01721a803588083⟩,
⟨138,0xd3702e412004101d0080032010,11,0x340c68102af03fc11680d305541456157c6820d06⟩,
⟨516,0x69b84520fa074034019204101d0080032010,17,0x42055e0ea022f820401781e98045055c0a8e000c5158ab7157402e42af8083⟩,
⟨188,0x4cc22907d03a01c20d00648280122087,2,0x3d300bc⟩,
⟨106,0x1ac8d3703e81d00d0039012008203a,24,0x1780d441ae820400d415ac4278cb501f002042a38ab7157402e42af86a00d62020c68305921a2825782aa055c⟩,
⟨129,0xe484001f40f407403841920bc05202500e6041,38,0x26f86e50cbe138c4f2092c0e602d045868bd60e282fb05dd0bbc19dc33d465a8cb61966157c6318d241a2634404af05540ab81cd82a30d1f0ac01a8035887160e221c4c324064d⟩,
⟨188,0xf706483140e6041,18,0x5a08bd60e282fb05dd055f1a2634404af05540ab81cd82a30d1f0ac01c58324064d⟩,
⟨248,0x7e41e40d806a832418a041,4,0x17ac15745a08560⟩,
⟨129,0x1f40e806803240e6041,37,0x7a7111c25384288ba80c2003e06758bbc0178213c04086480e2c193431886250abe151c6898d1012bc15502ae07360a8c347c2b00afc13ec24f858080cd01721a803588083⟩,
⟨188,0x34dc0fa074034008203b,42,0x26b0734177607f83980085012a092c0bc004201a2025c1c184820502136426d047c099a1330211840e000630d869205540e6c151868f8560098428ac55b8aba0abe033405c86a00d62020c6878d06⟩,
⟨33,0x6f5f4dd9d1060010406e0300148080032005,2,0x210021⟩,
⟨248,0xd37038416c0a8050824408203a,14,0x1084a90750117c0f608f306ba15700018d241a3e15806830240⟩,
⟨516,0x3593a6ece883e81a00910390104074019,32,0x152c241036502f302ec0a8815307010084034401080b609520ea022f855c000630d869207360a8c347c2b004c214562ae805c855f0d401ac40418d06⟩,
⟨521,0x6b273a00fa0740340140041,20,0x19d8334c5de06911774189c5d986181a1019582af87360a8c347c2b000cd01721a803588083⟩,
⟨516,0xd64e9b81f40e806802440e4041,28,0x19d8334c5de06911774189c5d986180c900a34102020901f0155039b05461a3e15805158aba0abe033405c86a00d62020c68300bc⟩,
⟨132,0x6b274dc0b90480104074018,13,0x84075007f8681829d053c000c2aa0a2b1574157c6820d06⟩,
⟨106,0x69b81f40e806801c8090041,37,0xbb60d0c2ecc30182fa1a10340c12c006f055e0228012008408b406981a8820400d4000c6148c2b1a48155039b05461a3e1580515855f019a02e435006b10106341068300bc⟩,
⟨106,0x34dc0fa0740340090041,8,0xb243450040871a00d425782aa055c⟩,
⟨129,0x1a6ece809981f40a8048012408203a,9,0xce08b4000c6108d241a3e15801a98554⟩,
⟨132,0x69bb3a01e007d034014007302080e8060019,28,0x550092418704e313961cc034b87341870349039b05461a3e15802610a2b156e2ae82af80cd01721a8035880830e2211f804b8003⟩,
⟨132,0x1a6ece803e81d00d00398104060019,47,0xe1c3f000d101a4240c124870109c60ca03980ce418f02eec66a0cd119ac02102ae05471a481cd82a30d1f0ac0130806686a00d621c4423f009700062c281a985541a18341c07c008100d42adc05e0083157428ac05c855f⟩,
⟨138,0xd3703e81d00d00398104062014,36,0x6de0dd820e038207180344069024909c61cc022b0a960e0211d023c855c000630dc69207360a8c347c2b004c214562ae805c855f0d401ac404180bc0e2c1c44389047e⟩,
⟨132,0x69b81f40e806801cc082019,25,0x40f049e0ebc06884a9075002100450097000630dc6920d1f0ac0344c688095e0aa815702610a2b157402e42af80bc⟩,
⟨132,0x34dc0fa07403400e6041,35,0x9b01320324062a09e020780c8075e034425483a81a0609fc14f008408fc1c480018c371870349068f85601a2634404af05540ab813085158aba0172157c68300bc⟩,
⟨138,0x69bb3a20b9039012408203a,9,0x3b609520ea022f855c0ac028ac55d055f⟩,
⟨224,0x720248104060029,7,0xf4c0700003186c349068f8560⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨516,0x34dd9d007d03401400910390124082030,41,0x8bc191413c466b03240d2e0bfc3dd89cb05ea0c380b1038c01c0151c61c07360a8c2ae806686a00d62020c681827602ae0d4c04b80030984068014485540ab828ac05c855f1852349068f8560⟩,
⟨106,0x1a6e07d03a01a0041,65,0xb2315302ef03d50ce419d832283b08cd419a6335834b89cb061c2f580b10a9607181c041de047408f2081030500f8059c008c01580810a5e0d4c68406561614340c04501a0012e0a24042006a0178151c0018c291a48344c688095e0aa8157039b05461a3e15802610a2b156e2ae82af80cd01721a803588083⟩,
⟨129,0x1e107d03c41ca0d004e8244082031,18,0x5408a5215301f4c6720c7819a833582a387360a8c347c2b000cd0172020c23c8469⟩,
⟨132,0x1ac9cdd66881f40f1072834012204902080dc062020,22,0x4d986960d22020417d0650060c02b014f0003185234902aa07360a8c347c2b000cd01721a803588083⟩,
⟨188,0x7d03c41d00d0058027c122041,26,0x45807df15241ed06720c6e18f0335066b069711d0272c4d305470e6c151868f80cd01721a803588083180834480350560⟩,
⟨132,0x33740fa074034009204101d00dc062020,39,0x7b02a480ac05620c7018680bc010807f806780cd18083448234822617b02a58380845d145602e42ae0105000634506888c291a48155023c86a00d62020c39b05461a3e15802af806a⟩,
⟨129,0x19ba07d03a01a004902080e806e031,34,0x4d986960d2202041a900bc06a20d740420bd8152c1c0422e855c0e6c1518515855f019a02e435006b1010611e408280031a2834440350c291a48347c2b00554⟩,
⟨129,0x3e81d00d00248104062028,38,0x3b0869106a20d7431380ac0562186014084d001020e2c0828547000630a469205540e6c151868f8aba019a1a8035880831a2834446020d1200d4158023c8469074c28ac05c855f⟩,
⟨132,0x69bc1d00e10648244082031,7,0x152c3d305470d401ac423c8469⟩,
⟨516,0x3e81d00d00648220082031,30,0x5408a9814a433945368cb60f1a1e58234884817b02a5839b05461a3e151c35006b10e0211c0042006a01061570515855f0ac011e406680b9⟩,
⟨516,0x1f40e80680324082031,19,0x8b015882040e0211c0042055c145602e42af86a00d62020c68a0d11180834480350560⟩,
⟨129,0xfa0740340082031,49,0xd00c3011f026804ca09c6100c39800e408ac1b2854b03cd0762034404081050b2608102348479000634786148c361a48344c688095e0aa8157039b05461a3e13085158aba0172157c35006b101061c5c68a0d11180834480350560⟩,
⟨516,0xfa07403400b4041,34,0x4df88cf11da1a183488cd5191a320c5828cee19de2c685de0bb61774189c5d986180c9015702af85540e6c151868f8560019a02e435006b101063450688806a⟩,
⟨75,0x674737597613303e815009003d012408203a01800a0028008,16,0x3001e002d85f00466012c2e981fe06580d440018c211a48347c2b00554⟩,
⟨521,0x7d03c41d00d0024810405c020,57,0x8c00f5633982788549153a0c903de09001502103c20c83830ab8151c61c07360a8c130806686a00d620e9c26502f3060c0c70328004b0340025c146865501c01c5c08280031a2834440350c291a48347c2b005540c9c134055b8aba1456081004184540b72157c04080b9⟩,
⟨521,0x3e81e20e80680124082020,54,0x22b0730152c138c47f8324070c108020582090ab830e039b054609841a803588083180834481c58d0d09940bcc183031c0096068004b828d0caa11502dc80e00e2e04140018d141a2201a86148d241a3e15802aa064e09a008100408ab7157428ac05c855f⟩,
⟨556,0x3e81e20e806802b4092041,46,0x3d808ac14da0d485ec00bc152c23fc2a387360a8c2bf04fb06a00d62194002581a0012e0a3432a80e00e2e04140018d141a2201a86148d241a3e15802aa064e09a02adc55d0a2b0408020c22a05b90abe020405c8209⟩,
⟨188,0x1f40f10740340092041,51,0x1a584da8cd506a41a5067280bc153a240054083a30458082439b0546019a1a8035882f3060c0c70328004b0340025c146865501c01c5c08280031a2834440350c291a48347c2b005540c9c134055b8aba1456081004184540b72157c04080b9⟩,
⟨521,0xfa07102080f8070030,8,0x8561508271855c1870349068f8560⟩,
⟨556,0x1fa0fa0740340140041,14,0x39a0bbb0e6c151868f8560156e2ae82af80cd01721a803588083⟩,
⟨75,0xfa0740340092041,59,0x9ac194026208fe1b401bf04dd03081aec21c0542023a138c398022c0b4e16d437e80bc0ca0012c0d000970caa0a341c5845401c004142dc80031a3c30a461b8c6018c6349068f85601a2634404af05540ab813085158ab7157402e42af80830e2e3450688806a010213403270204⟩,
⟨188,0x1f80fa0740340122041,52,0xe022e442a108c20cb21efc4280b8e0dca2e244f20b7216ee2d044978bd8174a2fb05dd0bbc19dc32f865c0cb6196632c83fa85470e6c15184fb093e16022adc55d055f019a02e435006b10106345068886490c9c08102c9804b00d41cc068f8560⟩,
⟨224,0x11603e81e20e8068033c120041,20,0x11a629e058e0a6c153a33f46728c9a0ab828ac2af80cd01722e380418b910e6c151868f8560⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨224,0x3e81e20e8068033c120041,30,0x4a68b4716901e9c42787960d3e32d866a80e010a02e382af85470e6c151868f80cd01721a8035880831a2834446020d120ac0164c025806a⟩,
⟨388,0xf407883a01ca0d806803341920a4,2,0x5c289e9⟩,
⟨587,0x1f80fa07883a01a0041,33,0x4df0bbe1b2036081840ba62ddc5c480e018c634904fb0b01156e2ae805c855f0d401ac40418d221a24192432702040b26012c03504e30e60347c2b000bc⟩,
⟨128,0xfc07d03a01a0041,31,0x2001d306bb06a207f829c83280c981bf412580bc0e60000c68f0c3618c6349068f85601a2634404af05540ab8130851580b90abe01a80408204⟩,
⟨188,0x34de26607d02a012007102d8104060020,23,0x17c003c05d30030014802d814d007c025c14683a6041c08f40ff00031842349068f856009a019583260554⟩,
⟨526,0x34de26607d03841500a1038816c082030,9,0x28c058623a032808e501781550268035d⟩,
⟨587,0xd64888443a10007e83e81d00e106c02f0162041,2,0x67a8455⟩,
⟨600,0xfa0740340122041,28,0x49632cc659041d0fea151c57e00cd0d401ac468a0d110b26012c380820e04580200102008100d4020c55b8aba145602e42af8560⟩,
⟨75,0x7d03a01a0041,33,0xbec17962f605c2018416ee2e2407002580e02083811600800b26012c102008100d41cd82a30d1f0ac027d85808a2b156e2ae82af80cd01721a803588083⟩,
⟨106,0x69bc1fa0fa07482e4120041,48,0x3b0017413c0018013207f8013056705921860067803701780c881c581a40b5004141a88d0401c2164c22a047016e21bec68a0d121a2215700018c21185230d861c0c421a48155039b05461a3e15802610a2b156e2ae82af86e1⟩,
⟨106,0x1fa0fa07482e4120041,20,0x30006981d404cf08e0341006581f21a0c01a82ae0c361a48347c2b0055414562ae82af86e1⟩,
⟨128,0x34dc0fd07d03400e2041,34,0x3da08b614ca29745ef8b12162a33d466e0c7819a4335839a00f8099e1c282a38d1f0ac0151857e0b0114562adc55d055f019a1a8035880830dc201a802580b9⟩,
⟨128,0x1a6e07e83e81a0041,56,0x31617c008580bd059c17405bb80e40b2419a402106480706345026b0482050213682680423081c300838b04c617de2d9c38080801a0c343c0018c29186c31086920d1f0ac0344c688095e0aa8157057e0a2b156e2ae82af80cd0d401ac404186e10e6601a802580b9⟩,
⟨129,0x69bf374098038814009203b,3,0xb2414084d0⟩,
⟨188,0xfd07d03400b4041,58,0x53a89c30aa61ffc5e208bc10081eec67d0cdf19140a646688cd60d021cd05db01ec0c4e2ecc16486180c90151c2aa0afc1602033435006b101062c00120006a17e216a055b8aba0e6c15181d300e70b262dc468a0d110df63448040004b186c349068f8560000628ac05c855f⟩,
⟨106,0x7e83e81a0041,62,0x53a89c30aa61ffc5e208bc10081eec67d0cdf1914194c5d40ba519a4334466b06810d1e1cd010700bc08ba02041d300e70b5004142c98b7117e21bec6020d141a243444040006a0ab8151c0018c29186c34902aa07360a8c347c2b00afc160228ac55b8aba019a1a8035880831600012c05c855f⟩,
⟨128,0xd3789981f40e905401f4082038,36,0x70610502120446041210e0265045d09b602041d305a701ce04142c98542026e2dc437d8d221a283448688855c0abe000c6148c36187031806920d1f0ac0155037084e3⟩,
⟨131,0xd3703f016c0a803881a0082038,19,0x6c801e8404005e034425483a806a6082419404740ab8000c61b0d240aa81cc068f8560⟩,
⟨75,0x3e81a0041,41,0xe4012a03442c9009707063450241028109b411f0211840e180413185f78b670e02020c6830d0f0100138c398006a0dc2012c55b8aba1456130805c855f000630d86920d1f0ac025782aa055c⟩,
⟨106,0x66e80fa06802080ec06e029,15,0x5e404a8042012e0a0423e0c361a48347c2b0055409c60f300688003⟩,
⟨106,0xd37674416c0a803e81a0082029,27,0x104c1d806b507fc093c1ba837200820d780c0045f00d430d86920d1f0ac0344c688095e0aa815702718d060798034400184a9⟩,
⟨128,0x1a6ece883c41ce0d005401b008203c01b80c0052009,26,0x1a786a0064810ac54b0404120806c00d3003d0ab8157c61c0d240aa81cd82a30d1f0ac02c1c0258d041a0c0f300688003⟩,
⟨128,0xd3767441e20d005b02a00fa06602080c0052014,40,0x152c241035003510a800c90215837a02de020036606c41a441ad43870095049e157c61b0c381a48344c688095e0aa8157039b05461a3e15805838bfe0096138c68303cc01a2000c254806a⟩,
⟨18,0x69bb3a20f106802d815007d0330104074029,31,0x990389026c0d6a0c90009031507fc09e00b88098012e0150020825a010030d861b8c381a48347c2b0055409c634181e600d1000612a422f855c⟩,
⟨128,0xcdd668c1e20d005b02c012208803e81d808203e01c00dc060026,35,0x322045e0c73178e2c904318bbc0f7633b018687620d4009b013b035d0a80098c192042b0ab8151c61b8c381a482c1c2718bf90e6c151868f8bef0ac0157c5ff004b⟩,
⟨18,0x34dd9d107e03c41a00b60540104074029,56,0x69a1b901ae872210ba33c06370c7819c2339854c030a0f782a040d8827814a6101018a84f001000a78021003d034a24105eb06ce06ea05d806f86d20024117c2ae0547186c34902aa0b0717fc012c6820d0617f2157c39b05460798034400184a900d41cc068f8560⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨18,0x1a6ece883f01e20d005b02a0082029,19,0x5e004a8042012e0a0423e04cd002412a4692055409c61cc068f85601a0c0f300688003⟩,
⟨106,0xcdd03f01f60f105b8104076029,25,0xaf90e3c33b01260cf1012e1c8814084d51a4815505838bf917de2ff81e600d100062ae8568055f0e6c151868f8560⟩,
⟨128,0x34dc0fc0308104070030,6,0x1ac03270ab8347c2b00554⟩,
⟨131,0x69bb3a223111487c03200f106802dc082021,19,0x29483ef87ee12080d441ae85470aa82c1c6830bf90e6c151868f8bef0ac0157c5ff004b⟩,
⟨18,0x1a6ece889981f80f106802a0082029,54,0x1ff0378036005bc02a00410492120024884f10e3a1b90192034d01061c886768ca019e2338c63a8bbc15cc2bc0350008008be01a825e8ad0157400482ae0547186c30e06920554160e138c3980d0617f21cd82a30d1f17de15802af8bfe00960f300688003⟩,
⟨106,0x8203c01800a4040019,11,0x250192055c1870349068f85600798034404b8003⟩,
⟨18,0xd3709981f80f106802a0082029,54,0x2a507a602c803e025e846202f211ec16c06cc0494182854b03bc08b411e40350d220e1c093c02100970c8602a014f00e806a6136832b0d03002403441e60547000630a461b0d241a2634404af05540ab8138c3980bf90e6c151868f8bef0ac0157c5ff004b⟩,
⟨131,0x1e20e106c03401600a004f82440c0041,24,0x16462a745de07aa19c833b0645076119a8334c66b06971396151c5838bf90e6c151868f8bef0ac0157c5ff004b⟩,
⟨148,0x69bb3a00f106c034016c0a8030010406e031,29,0xd140b24152822c8043034a0588187008301f011886148d241a3e25782ae0bef0ac0157c5ff004b012e0a786818554000611e422d04da⟩,
⟨148,0x34dc0d806802d815007d0380104062028,32,0x356071817a81f0062a0c801980540012812a86158c381a48347c27187010ac00ea41a98d07012e000c15f829e1a061550115855c09b40ea0583804b⟩,
⟨148,0x1a6e06c034015007d0380104062028,26,0x3f70a5519da297c5650acb15a02ae804a0bd6152c151c5fc87360a8c347c5f787010ac0157c5ff004b08f2116826d03a8⟩,
⟨149,0xce803f01b2041,23,0x9b419802f50a800a9412086a00c8615706148c381a48138c3980d1f0ac00d4c04b8003057e0a786818554⟩,
⟨168,0x69b81e20e106c034015004101e00c005001f,39,0x1d9c5658900034a23941c60418013a055c17d0315055209b417d854718522fe439b054617de157c5ff004b0752341c04b8003064830e06920d1f0ac015701a982bf053c340c1d40554⟩,
⟨131,0x34819d007883601a009f0488180082028,7,0x20c47983a2058a0a786818554⟩,
⟨18,0x69b84cc0fc06802a00e0041,30,0x1301a601060bd418700a8058a020004a0095057e0a786810d0706a6340c1d400120006308461c0d240aa8138c3980d1f1a0834183808560⟩,
⟨131,0x34dc0f106c0340152041,19,0x2f7041f0a9d1442338c5730aea15e0151c5fc87360a8c347c5f7856017fc012c515855f⟩,
⟨148,0x34dc0fc0788340152041,36,0xab029b45ee0a8115362a743c006480f4a0d2450f83580a801abc35880950d40190c0418a2b0ab8151c62c0d240aa82c1c3980bf90e6c151868f8bef0ac0157c5ff004b⟩,
⟨18,0x1a6e07e03400e0041,27,0x119c040071e012a1a8057c8af019d833c45680aba095e305455b84ae002402505f78bf90e02157c39b05461a3e15805ff004b⟩,
⟨128,0x34dd9d105401f40e2041,30,0x1bc035e07fc0f700d900c8038409e01880209016603441e6042f07500d3423a0003186c349068f85601a2634404af05540ab8138c6830542⟩,
⟨148,0x34dd9d106802a4082021,17,0xc930ec423e012387a506a20d742a38554160e34185158a4c0ac0157c5ff004b⟩,
⟨168,0x22507b03a017c0b805b82a410e036,7,0x27d444004a60912324c64f082d⟩,
⟨185,0x69bb3a21a807d83d81520a60440200082030,17,0xa3c0d4033a84fe06af08641e1044002470a8e15505838a2b149815802af8bfe⟩,
⟨168,0x6bdb4dd9d1cd1834015208804001f4082030,56,0xb3616481a005eb1a280c605fb8bc8177a1a803218bb3061a2be451e08061006201c559048a093612983ce0ced1938325864a0c9101723160688095e0aa834184168cbf015013c41958ad00e6c151819783210128157061c0d241a3e29302b00bfe009628ac2af8547⟩,
⟨168,0x34dd9d107e0340082030,45,0x6a717a0345051385920d40328021806af09121eb03d280a80c900a7826e84f115a00afc260832b065e0c84194055f0a8e30e06318d2412bc15502ae07360a8c2ff802584e30e14150804a008000241cc068f8560⟩,
⟨148,0x1a6ece883f01a0041,15,0x116019900a8012802002ae0c381a481550683054200241cc068f8560⟩,
⟨18,0xd3703f01a0041,52,0x4ec254842a8bd604822ec85f202da179030282ad82c515d4325864a87810ed41fa43d28a4c14562100233047408f20ca415f8097053c02541a986561a0602502a100120abe151c0018c291a4825782aa055c0e6c15185838bfe00961cc068f8560⟩,
⟨148,0x69bc1b00d006482a4082019,9,0xbf90e0228c4177055f0e6c151868f8560⟩,
⟨168,0x69bc1ec0f106c0340192041,19,0xaf03cb07f5196a31ac6768cea19de2ef05fc855f0a8e1cd82a30d1f0ac02dc468a0d11⟩,
⟨132,0xce803f01a0041,42,0x23182c50f4c021023803280a841bf4054009416e22ee815f859317660a78082809506a63420681855f0a8e000c68f0c291a48344c688095e0aa8157039b054617fc012c3980d1f0ac034506888012⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨148,0xd3787241f80fb07403600e2041,32,0xd822f90361855b09c403345e80bbc17742ecc324064e0e4433b86780cb61964157c6318d240e6c151858384e31a2834446910d120a841cc068f8560⟩,
⟨148,0x1f80d806803240e2041,52,0x1680023011e015e06a2097836081fe04f00e9826e85390c9819382de0306063819240c082b108e01a942b587ac034a1abc42787960fea02505b8855c0a8e000c6250c631a4815505ff004b09c61c5c68a0d111a443448009070a0a841cc068f8560⟩,
⟨149,0x1f80f407403941b00d004482000c0041,31,0x1a7c5a409e5178e2ee84fb0bbc19aa2b9467606e519e633c432c87220c9c19241588b0717fc012c68a0d1117a01a9400907360a8c347c2b0055f⟩,
⟨185,0x3f01b00d004481c40b6041,46,0x33d06910ba233542f00cf30ca01964391038f0c9c192458384e31a2834440420bd00d4a1cd82a303a6149802540cb81a50d8204746910d12023c1c5c2a107300abe2ff802580e70b2602500090c361a48347c2b00003⟩,
⟨149,0x1f80d806802240e2041,46,0x47686971122320c6688c6912a6253c5db0bba1766192005c8a4c012a2f4035281970f5a1e9c0d285470aa81cd82a30b0717fc012c68a0d110a84047838b855f0d8204742c9809400061cc06920d1f1a4434480090560⟩,
⟨185,0x3841b00ba050824411004101d00b0050018,17,0x888070a0e982658c8103d823b4120055c17a01cd82a30d1f0ac0157c68684ca⟩,
⟨188,0x8003f01f60f607a03941b00d40548270110041,19,0x2ab4493878b126a26845728aea149e27c03c48a4c145615702af85470ac015505838bfe⟩,
⟨185,0xf003f01c20d806801c40b4041,56,0x2a407b00d18383074c02f005c8414099414ec26880230cbe0d7434f86860d2e30a46318554160e012c0420542023c039c61b05b30e2e1b0408e85930128000c6920d221a2402543588bd00c4e189830c07301774157c5db0bb30c90345068880120e6c151868f8560⟩,
⟨149,0x3f01c20d806801c40b4041,65,0xa7e13c2106458d8761084013c41a8835d04120ca0265045d074e0e2c26004cb169227ec5ef84d514802b205de072219d833e86780cd519a6334405c8bb617742ecc324055c0a8e1550583804b1a283444042011e0e2e039c61b06c1023a164c04a00030e6034906910d12002402545e807360a8c347c2b0055f⟩,
⟨149,0x1f80e106c03400e2041,44,0x84008241c1845d071629005640cec082833c426086590e44132826e864e0c92134004a8bd00ab8318c39b0546160e012c2718d221a2402102a10730023c1c5c2af80e70b2602500090c361a48347c2b00003⟩,
⟨148,0xfc06c03400e2041,19,0x17e42d0863f02301a9c04a85930128000c62c0d240aa8345068880120a841cc068f8560⟩,
⟨148,0x7e03400e2041,19,0x17e42d08118177c16583500643012815082af800318b034903980d1f0ac034506888012⟩,
⟨149,0x1a6f06c81f40e0041,13,0x28d018004602cb06f90d40157c0018c291a48347c2b00554⟩,
⟨132,0x7e03400b6041,50,0x1c300f501c2213c2e8847916942e145360a9d17262f605fb0bec177829006720cec196833c86788d0d0e44132832704d00a8e000c61b0d24160e34446910d1201081bac38b8bfe00962fe4380855f0e6c151804a809400241cc068f8560⟩,
⟨18,0x3f01a0041,65,0x6f03d809e007c8a1d08f20444549031f0cbe269046780230d3e1a18476835d176c1a443528cd519c833246468c83023033b86768ceb19d433bc2c98bbc01502ee83130627176618603240084012a2fe437587010128345038b8d1100241cc02ae055f000630a46158d240aa81cd82a30d1f0ac02c1c5ff004b⟩,
⟨111,0x34de1e008003fc1fa0d806b834019a060,4,0xd3e2e085db06a5⟩,
⟨132,0x69bf3481f906c035c1a006002a8124082030,30,0x14e832c00461744476835d00de1a443528003184230a46920554160e012c60980120e6c151868f85600abe34506888627190633bc66a8cee⟩,
⟨148,0x6b243fc10007b01c80e20610248104060020,19,0x2c6c374066209e211241a2832a0b4214f42d9855c1870318069207360a8c347c2b006b1⟩,
⟨132,0x34de1f906c035c1a00c80540154082030,33,0x903153e1bac380809404f4030035780841a0803e40018c291a4815505838bfe0096304c00907171a2834445dd055f0e6c151868f85600b2633b467d0cea⟩,
⟨149,0x4520d005801c80e0041,10,0x54f86eb0e021cd82a30d1f0ac02ff80258012⟩,
⟨132,0x1a6f0fc83601ae0d006402a00aa041,34,0x34884d609a4134c1d3047008ba039c04a8479010833546770ced0ab830d860980120e6c15182af87171a32189c0828593000634506888c291a48347c2b00554⟩,
⟨168,0x337426607083601ae0d00580244082018,20,0x129e1eb43d3876119a21cd00f602400a8e2c1c0258c1300242ee82af8bb60e6c151868f8560⟩,
⟨185,0x19d105402400e2050024811008203a01c00a0030014,20,0x3b009e002f0018004c07f80d183510006308461c0d241a3e158022e855c053a34101d30554⟩,
⟨188,0x34df9ba13303801a00c803881a0082018,25,0x5740b860d04087033a04f414f431f86a70006310862c0d240aa8345068885a50b261cac00907360a8c347c2b0004b⟩,
⟨200,0x7f82000f606f02000e20680280104060020,13,0xb1b0dd013c4224832a0ab830e06300d240e6c151868f8560⟩,
⟨205,0x43a1b00c803c01de0e907083601ae0b10540280122041,11,0x1d4845a87a714ea282c2a90a7917cc15702a38cdf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨132,0x69bc1b00d006402a00b4041,74,0x3d6894f0cec255845a89b814b029e04668b1b019a33e864d8ca518f0334466b073401502ed835881ec0178090005c82c9010216941d30ab7079a2ae826106fb17de1b8457a0bbc0108151c68f0d131a2025782ae0b0717fc3020609872b0024012c38b8d120c4e02645dd0bb30c90157c39b0546020a30a46920d1f0ac0155008405930006186068a0d11⟩,
⟨168,0x34de0d806802a40b4041,43,0x154858d894812aa26fc2a68781133e2ed815886850a701a943578cfb190633a81998ae5149e29085260a2b0a8e15505838bfe0096302060980120c4e18605dd0bb31a283444324055f0e6c151868f8560⟩,
⟨132,0x1a6f06c03400b4041,27,0x1a9415886af0f2c1fd465a8ced17782dc404200a817742ecc68a0d110a8e15505ff004b1826004839b05461a3e15802af8648⟩,
⟨168,0x22907403801b00d005402400b4041,37,0x6cc066a05d80c080d107981e5c1d405921a44340c1448d161a280a7833286460d4e0b1423101a60d5e151c0018c361a48347c2b00d131a2025782aa055c1a0834180420cb5⟩,
⟨224,0xe403a01b00d70680324122087,3,0x22383d30851⟩,
⟨232,0x34dc0e006402a00c0041,12,0xb240a2468a06650d4e0b142b00d131a2025782aa055c⟩,
⟨168,0x7403801b00d706802a00b4041,26,0x4818a9f0e0214f807400e0015032d46768cea1778151c6920554160e2ff80258c13002402105dd055f0e6c151868f8560⟩,
⟨168,0x3801b00d706802a00b4041,9,0xe816da05b4054055f0ac02ff80258084⟩,
⟨267,0x1f908003fc1fa0e106c0340174091,6,0x47689d819aa320c6770cef⟩,
⟨205,0x8a41d20e106c035c1a00b10540280122041,39,0x1eb44a7867612ac22d44dc0a5814f0233458d80cd0ab8151c5d50bba0d622ed85f78bfe194a335867d0cd10e682adc564010b18262c1c0258c0800241cd82a30d1f0ac0157c63b0c99⟩,
⟨270,0x8741ec0de06c035c112087,3,0x253c3d687a7⟩,
⟨248,0x1a6e07483841b00d706802a0122041,34,0x66876119a80438668873401f02adc564010b0a8e2c1c6040c1300242ee85db07360a8c347c26786fd17de157c5ff004b1a3c15806898d1012bc15502ae06e1⟩,
⟨248,0xd3703a41c20d806b8340150041,25,0x3a8005e032c0d300f808e81bf45f786e10abe000c68f0c361a48347c2b00d131a2025782aa055c17fc012c6820d06⟩,
⟨168,0x1b00d706802a00b4041,50,0x4a489f5156e2798390869e167a2e24428883117ac1ffc4a7894812aa26fc5c10bc2133e32b46418ca00d2e1a7c3430ced19d633a86778bbb177803e05db06b101502ee85d5054717fc3020609855f0e56004839b05461a3e15800258084⟩,
⟨248,0xfc87801c20d806b0340142041,25,0x931135224e44cf89cb0d3e2eb02ae8cf5173a320c6758cea19de2ff80258c081826004839b05461a3e15802af86b1⟩,
⟨338,0x7e01d00e106c03581a0041,41,0x8c20f8221405b9099f167a2e2465f8cb91902278c6560721173e2e745c10bac17841a7c3430bd613ec2fd85e38bec15d02ef02a38bfe18101cac02586b11776304c00907360a8c347c2b0055f⟩,
⟨338,0x1d00e106c03581a0041,15,0x276064180f819de05485dd8b070096304c00907360a8c347c2b0055f⟩,
⟨259,0x1c20d806802a00b4041,68,0x9e219e41918bac05fe272c3dd82760c200bd41870ab702ae008c0b104aa159000ac47983531a060ea415f8097021613240d0010301ce0a2029804cf08e8164837e8b6d17de1b840a906b10a8e000c68f0c29186c30e06920d131a2025782aa055c160e2ff80258c081826004839b05461a3e15802af80841a282ecc0540648⟩,
⟨350,0xfc03c41d00d806b0340122041,27,0x2d1c54489e512062e746718ce117262f885eb09f615f82fd85f60ae817782c1c5ff004b1810304c00907360a8c347c2b0055f⟩,
⟨168,0xd806802a00b4041,30,0x54f890319da33a80af070102da14f83578646020605080540003185234906898d1012bc15502ae07360a8c347c2b00b0717fc012c0090084⟩,
⟨259,0xd806b03400b4041,30,0x32301520284000c6148d241a2634404af055c0d5e0ccc583855b18102b985158c1300241cd82a30d1f149802a02b0055f17fc012c2a38554⟩,
⟨356,0xe006c03400b4041,39,0x164868a00a010801a9c16283620006308469206af08cc1bf40418d1e1a2634404af05540ab802101998b070ab630205730a2b1826004839b05461a3e293005405600abe2ff80258547⟩,
⟨131,0x6c03400b4041,44,0x163615484a40955137e1e04467810e0d0a27605db016417742ea808186af19d433ec6458c810666156c5730ae515da020c5260a2b015002102ae05470aa82c1c5ff004b1810304c00907360a8c347c2b0055f⟩,
⟨132,0x1d00e106c03400c0041,47,0x25244fa8ab713cc1c8434f0b3d171221444188bd60ffe251c4a40955137e267c6568c8319402e085e10ced19d633a8677869f0d0c1a5c5de0bb617742ea85dd81520a8e2ff86040c130abe1cac00907360a8c347c2b0004b⟩,
⟨132,0xe806c03400c0041,6,0x14682c5179402102aa0083⟩,
⟨168,0xe806c0340170041,29,0x903012a1c041740ced19d40ccc2ad8ae60a8e2c1c5ff004b1810304c00907360a8c347c2b0064d0cac1abc14686b20108157c0418554⟩,
⟨259,0x66e83f20d0038016c082010,7,0x2540fa8ced19de19343808560⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨132,0x7403601a0041,23,0x2ee80af0bbc02061c041740a2b0150090014686af0d6402102aa0c1300241cd82a30d1f0ac0157c32b0083⟩,
⟨168,0x23111488741ec0d806b8340122041,26,0x327810e019a2ed82a387360a8c347c32802c505d0293037585600c9a2ff80258656051a155026580840ab8157c2680083⟩,
⟨168,0x46222911088743880d806802e4122041,57,0xb1b1396296032987b414d623745f308b8167e24c44950b1117582e940540b00127c2bf02a38c081826004839b054616da345068883a8016c000c22e8c361a48347c32802c505d0293037585600c9a2ff80258656051a155026580840ab8157c268008318f0321c67d0cf5⟩,
⟨168,0x1f806c0340122041,54,0x49f892b161e2d245d60bd6174a2fb05dd0af4015033d46570cd419a4334c6688cd60cd01940609872b1a2834441d400b60006117461b0d24156e2b2060400120e6c151868f82c505d0293037585600c9a2ff80258656051a132c042055c09a0020c2aa055f⟩,
⟨168,0xfc03601a0041,49,0x780be00e0c2e2840f065807f81c783510150169455b8ac818421ccc604072b00241cd82a304ca160e195416282e80b260ea005b028d09961550001845d0dd613402ae064d186c349068f8656010629305b680840ac0157c5ff004b⟩,
⟨111,0x3601a0041,47,0x1bc07c008e13b016800ff0cd51906042c6770cef0150164c68882c507500ba005b045d0caa0a3437584cb16da293004206560b78192432684d0010615700018c361a4815505838bfe0096304c00907360a8c347c2b0055f⟩,
⟨131,0x3400b6041,40,0x153c1e0051589040750069437587010b2c02a40af834801800acc15f8097051a19583268547000630a462c0d240e6c151868f8560160e2ff802580120c861ac4359055f0d5e1a800378554⟩,
⟨132,0x788340152041,20,0x153c1e0047d07360a8c347c5838012145629302b0055f17fc012c3d286af0d4001bc2aa0547⟩,
⟨168,0x6802c0152041,42,0x4f8092417ac2aac4a00bec15a02e8056e8af91928324864887810ef82c1c6040c1300241cd82a30d1f14982ff802587a50d5e1a802a385450dfa021068f05601a2634404af05540ab801bc515855f⟩,
⟨132,0x340152041,37,0x59604de14bc2ac08f611e802a037e80840f4a293051585471a3c30a46920d131a2025782ae0b0717fc012c60980120e6c151868f85600abe190c35786a000de15503240083⟩,
⟨168,0x1d00d005c01c4082030,30,0x67d009419d42ee808b0bb304f4345017285960e2e344429f00031a48155060980120e6c151868f85600c861ac8350006f0abe19200418084⟩,
⟨205,0xe806802e0162041,14,0x2dc8596050e0fec38080a808f2158032186b20d4001bc2af8084⟩,
⟨205,0xf10740340170041,24,0x15182d185d58bd6173a2fb056e8af919c233b454f0a9f17fc012c6040c1300241cd82a30d1f0ac0157c03780cd⟩,
⟨168,0x740340170041,24,0xa5e11742cb00a80a7c134c37e80cd1a3c30a46920d1f0ac0344c688095e0aa8157032186b20d4001bc2af8084⟩,
⟨188,0x13303400e2041,18,0x5e05b30b720b942cb07170a7c349068f85600aa81ac435906a000de157c0418084⟩,
⟨205,0x69bc1d00e606801a0092041,54,0x29985ee167a15b44f28be20d942f585838c0818261abc2aa09f60c4e18605a7895717682ecc68a0d110c9032b86718a9e050e16e43590bfe00961c0405e0736021a069401b86430106310869205a2156e2ae8054055f0d4001bc2a307330024347c2b00003⟩,
⟨55,0x34de0e806801a0092041,55,0x26e04df8a8a108e2fa40668869034a00dc2ae0547000631086920b071826190c357855415fe16883998ca3012a1c5c6708ce3169e2ed05d98d141a2219200418c7819cc2a7814385b90d641a800378bfe0096004838080bc156e2ae8054055f0e6c151868f8560⟩,
⟨55,0x34de0e80738340092041,48,0x222197c3628a720d82211c5ef054700063490604064315f82bfc6910d120c3033dc04a871719c2338c54f02870b721ac83500bfe0096004838080bc156e2ae8054055f0e6c151868f8560169e2ecc68a0d110c90020c0378037⟩,
⟨55,0x1a6f0740340092041,65,0x27903541d4445b803d034a2cf40c609e5151219745f106ca17ac00dc65701080132189c6718cf70c302a7804a8d14050e1c5c6888547185631085838bfe0096302060987360c861abc682008315f827d838080bc0b72168855b8aba01501518399801204f403000018c291a48347c2b005540d641a80037855f⟩,
⟨55,0x740340092041,56,0x9e21f9c5408324083033841c0040f08162a780b7804601a20ebc22f84a912080ea004504c9006e342413d02810a5e03002ae0547000630a461b0c371870349039b05461a3e2c1c5ff004b0024190c35906af0d4001bc2aa008409841c0405e0ab7157402a02af8560⟩,
⟨138,0x36a1a40cfe88941ec0f1074031808203801b80c0052008,12,0x108e1060366017102ec151c61b0d241a3e15800688003⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨149,0x74034015e041,49,0x4f106482a2820b8a81085430e06920c1309842bfc1ac027f1a060a781620bb4176634502c90b5f19c22a781fd85960c861ac8350008400241c0405e0ab7157402a039b05461a3e15802af8bfe009625782aa055c006e1920041806f⟩,
⟨18,0x3a01a0041,78,0x4d1009f1350197c4538a6f14e4294004a8869034a02286910b4f0c4e1c3825483a81a122ecc30c071a0992340c68a027f05020a782c902c416be31e06718ce119cc332c67b8a9e153e0fec1ac0596006e1c0405e0ab715fe2ae84fb0afc098402a00018c2b1a4825782ae07360a8c347c2b00b0717fc012c60400120c861ac435785541a081ac8350006f0abe19200418084⟩,
⟨18,0x1a0041,43,0xc5413c032a06101174257033f04f416842978d14017814f426982e50b2c344437e816d17de004804200830d641ac4350064300de2ff8025855f1a3c30a461c0c581a48347c2b00d131a2025782aa055c⟩,
⟨55,0x1a6f0748364122041,37,0x9110bdc17440d98435086214f402e010d0d40190c6210c601a221b8422e8081074c039c61b0d241a3e000c2ae059d0dd61c5c2aa06040024164c5b68a4c0abe30106890560⟩,
⟨75,0x69bc1d205802080dc040018,41,0x278062a0c20195033f0a7a1a940898c3818b01b8422e855c017212bc08400810b3a181000900990c300a341d300e70b262db43758717186c349068f8a4c0abe301068905600aa834506888003⟩,
⟨75,0x34de0e902080dc040018,57,0x2780354077801e81d306ee10800c5042507061aec07b01210ba217b848909140c8c18f431f804b017212bc6158c421a321b8422e855c0b3a132814e00810c08004804c81080c300a341d300e70dd61c5c61b0d241a3e29302aa0d141a22000c2c98b6d0abe30106890560⟩,
⟨111,0x34de0e902c8104040018,61,0x32c122417143960542171203203ff0cfa176c33a83230af40c7e190c6108d190dc2047822e855c053a34106928bba0e6c15182570aba100c12ac02584ca053802041d3859d0c0800482a38bb30c900a341d300e70b262db43758717186c349068f80031498157c6020d120ac0155068a0d11⟩,
⟨75,0x1a6f0748104040018,54,0x67d009419d41a9457a0113006e07f8045806f157412ac0258bba02102ecc30c0d250c90132814e828d0538310839b05461a283444370811e074e341022e8081074c039c61b0d241a3e000c2ae059d0dd61c5c2aa06040024164c5b68a4c0abe30106890560⟩,
⟨111,0x1a6f0748244082020,35,0x177835d811f0ba216602f709121228313068882c50180192832485bc05921bac38b86040024057c0d0059316da157c6020d121852349068f8560012e000c15f804b⟩,
⟨75,0xd3783a4082020,45,0x5ee00f02de41c1808e081e07f81c7806f09940bcc32a85bc060c0c7032482c5059203000258c211852344422e8081074c039c61b0d241a3e000c2ae059d0dd61c5c2aa06040024164c5b68a4c0abe30106890560⟩,
⟨55,0xd3783a41c2041,63,0x2c444db89ae06a41f5c3728cf51914111c6758cef084c2b201c08ab701ec1cb039805d10bdc2e242a10912122811485e805471a3c31806898d1012bc1cd82a30d110dc2047822e80810ab81674302001206ba00dc1a8804b074c039c2c98b6d0dd61c5c61b0d241a3e000c526055f180834482b00554⟩,
⟨55,0x69bc1d2041,21,0x27a05d61a9401b804b074c039c2c986eb16da29302af8003186c349068f85540e2e30106890560⟩,
⟨75,0x1a6f07001c4082021,5,0x27a056a1a945e50554⟩,
⟨111,0x34df9ba0388168082021,49,0x9b706a41a603eb8ab719aa3228396073019dc33bc2990bbc0c3c18f45db0bba02262ecc30c06480a8e000c6318d24006e0d743588bd00e6c151868f8bbe1a28157c5c489140ba2244868885b30b2624341a885540096004838b8560⟩,
⟨111,0x1a6fcdd01c4082021,24,0xd7616602b085bc0c9401bc08385d10bdc164c4890914121a0d440018c4a1898349068f85600aa80048688804b⟩,
⟨131,0x1a6f07082a4122041,27,0x245c55b8b070a901e1819987a50a8e00485200d2215d432805730a2b17a01cd82a30d1f177c3450688855f180834482b00037⟩,
⟨132,0x1a6f07d033016c0b10388124082021,47,0x92c534073014b0100858e0b9c01ec2e385bb85d111b01570009070a0b7233a86758a401a44330467d8ae514562f4039b0546006e2ef868a0d110abe30106890083074c039c61b0d241a3e1580001804b156e12a00378479⟩,
⟨138,0xd3789981f40cd0388124082021,42,0x496893a06a02d145d409cb17121a402d90b7b0aa80048602035d0d62047838b8aed145600dc6758cee14802ef868a0d1117a0157c6910d120e6c151804183a601ce30d86920d1f0ac0000c037804b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨132,0x69bc1f40b60388124082021,41,0xbec178821045ce0b8e01082ddc46c008a0a8e004838505b9023c1c5c5750cc119f62b945158bd00e6c151801b8bbe1a2834442af8c041a24020c1d300e7186c349068f8560000601bc0258ab7⟩,
⟨138,0x34de0f407082c0152041,27,0x2e744a6855d0f5a1e9c420877c0a8e30105750a2b006e33a85200bbe1a2834445e8055f1a44344839b05461a3e158046b0083⟩,
⟨148,0x69bc4cc0e70388124082021,42,0x5ce08460e581a4042a811b17502e74360855d17d82f782a380120e2e30101ae86b115da28ac01b8cea19d629001d300e7186c3490001806f177c34506888bd00096157c6910d120e6c151868f8560⟩,
⟨149,0x1a6f07803841a80c80548290140041,34,0x40287ff11002360087069017742ea05ce854700241ac45750aed19d433ac5200d2219822b945158bd00e6c151868f8037177c3450688855f180834482b00083⟩,
⟨132,0x34de0b60388124082021,50,0x470b7f03fc1c8813b864e0b78192430c0627012a27c05eb009401082adc2aa060400241c281ae85b905dc33ac5200d2219e22b945158bd00e6c151801b8bbe1a2834442af8c041a24235804183a601ce30d86920d1f0ac0000c037804b⟩,
⟨132,0x1a6f0388124082021,58,0x4980bd6011c24e82ae81fe06a0025413b85bc0c9222ec44c82b10f461e9c2a400840114020c6500c8919d62b985728aea05dc290051583a601ce04782dc8547000630d869205540c08004838b8d221808344801b870a06ba2f4039b05461a3e15805df004b1a2834442af806f⟩,
⟨148,0x1a6f05481c4082021,40,0x8041cb02540ab70a9011e4650078615cc2ba83d60a40145615702a38d221808344801b8bd00e6c15185df0d140abe01bc5c48b5801ec17445ab05930108012c0090d110006349068f8560⟩,
⟨75,0xd3781c4082021,41,0x372095c0ff439602800a8407f821e035e010a0ae41ef80d1079811c01d3009401ec17442f70b89121a2d585ac0593010801bc025855c000630d86920d1f0ac015502a3060400243450688870a⟩,
⟨111,0x69bf3760c905401c408202c,26,0x1b904ae07fa1a74191032806bc0f001ef80d107980e983590bca0ab8157c0018c361870349039b05461a3e1580009004b⟩,
⟨132,0x66901e00900390104060029,4,0x8e06040018554⟩,
⟨133,0x334821d0fe03f41c209003881a009e04101800bc040009,23,0x2c3837281ac14d0111c0ff0a50084c01e0215055f184230ac6300d241a3e1580302001211ac010401e8003⟩,
⟨148,0x33a009002080dc060020,17,0x9a6064c040468180031852349068f85601a2634404af05540ab8181000904af⟩,
⟨133,0x1ac9cd208743f80e106602400e204f026810406e030017808003e009,24,0x48606ec36a0085007a01046148328095e0ca8210055c18700a740ff00781842349068f8560000618100090554⟩,
⟨132,0x69bc43a1fc07083301920a8038810406e030,39,0x55c134025c010a0bd017f829d064807f821000780702025004205ee121a2d602ae0c211852155030200120e2e34503850d0400de03d82e88d1100060c88257804b1870349068f8560⟩,
⟨111,0xd37899c1980c905401c4082030,48,0x4f00c642f702e8068a1fd008000ca0a7a1abc352808419ec33a85728aec15e8304c60403280ab8151c61585540c0800486020d12006e012c5b10d1400de03d82e88d110006349025784ae15742b4055b855f0e6c151868f8560⟩,
⟨132,0x34de0c905401c4082031,18,0x23186a50f4c243423284700ab8151c0090c041a24158001b870a16c4157c68a0d11⟩,
⟨133,0xd3789981920710308134082030,18,0x2f700fd1218244029e86af0006155039b05461a3e158030200121a2834446910d12⟩,
⟨111,0x34de0cc06482a00e2041,23,0x3f42a105ee0e602d6034e86a5010a01bc04200030aa81cd82a30d1f0ac018100090d141a4434482e88d11⟩,
⟨132,0x69bc100071024810406002f,12,0x8480ca821d055c187031806920d1f0ac01810009004b⟩,
⟨133,0x69bc4fe0e106602a00e2041,36,0xd7606282ef01a3088e24502130b890be0310863005b30e2e041c22e855c070202041d306040024041468a0c290aa803d82e88d1101ce164c0378c361a48347c2b00003⟩,
⟨133,0x34de0e106602a00e2041,54,0xef027803a6010c1bb818a0d76109809105ee05fe139048a032403fc108006784af095c1cb00428c38188415182d98717020e01e40258c210a8402101c080f60ba2117404083a601ce30d830200120ab804140018d141a2230a46920d1f0ac015502c9806f⟩,
⟨111,0x1a6f06602a00e2041,26,0x352853d010a02101c0845d01020e9808280e70b2601bc07b05d10ab8000c6148c361a48347c2b005540c08004868a0d11⟩,
⟨132,0x69bc150071024810406002f,25,0x2c90caa0a740ff00780bdc2de448906a51a0814f407c80840b72000c6108d241a3e15802aa060400243444025806f⟩,
⟨133,0xd378334192041,6,0x35786a512162d582aa0012⟩,
⟨148,0x34de0e006681c4082030,26,0x2b805ee021a0d1448884310c7e14f435786a5000631086300d241a3e155030200121a28344402585b30b26021438b8560⟩,
⟨24,0x1a6f05401c4082030,33,0x1fe00300a740840099059218601c781a31224025020783810102341004200e101f230d83020012020a164c042806f000634506888c291a48347c2b00554⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨24,0xd3782a00e2041,22,0x19903a608ba11940738018020a164c042806f0ab8000c6148c361870349068f85600aa83450688804b⟩,
⟨111,0x1a6f0388124082031,28,0x9901fa4692864808d019285e503450114119423484790a8e18100090d141a2230106890037009628ac00c011e0ac0000c38b855f⟩,
⟨115,0x34df9ba06681c4092041,35,0xbc0028807800e6005c31e8108013206b80ff01930c30069014e828d010234100018c211a48347c2b005540c08345002582ee003024482f70b79012801bc0090d11⟩,
⟨115,0x34de0cd0388168092041,60,0x810343407b0a640994171419403220a8412bc0640ab7090c2ed85dd054817660ac4324055c0a8e30e06920604009616cc5bd808a023c000c38b8aea15d223584890b8916f200486500a2919ec33ec5728bd00e6c151868f8a2b003000dc5df009400de3450688855f180834482b00073⟩,
⟨115,0x1a6f06681c4092041,30,0x79005100f01aec0d701fe0b3009dc2de064a09a001cc2f70b79122402500018c211898349068f85600aa818100090d1100960bb800c006f⟩,
⟨131,0x1a6f038816c082010,8,0x10607f85e50277051a15501770018⟩,
⟨111,0xd3781c4092041,56,0x1100201415887ff0d40236446c06af19840ccc4ae89f019da33a852786c115ba2ee8090862709902ecc30c0d250c90020c03c85d100e601bc2d9811e0b72151c0018c211a48155039b05461a3e181000907171a2834446910c041a24158001b870a009628ac00c055f⟩,
⟨115,0xd3781c40b4041,41,0xbb60d4a253c357880511ee2200675095d142e32582ad855a13e02f902c188511774189c5d986180c90155039b05461a3e34506888d22180834482b00037145616582af87ac0b2601bc2a38018⟩,
⟨24,0x69bc0e2041,30,0x22b814d009001480460240010609dc14685bc0c92134003985d1010a164c03782ee0030012c0018c211894349068f85600aa818100090d11⟩,
⟨75,0x69bc192041,9,0x6af0d4a24385ad055400241c0400c0560⟩,
⟨111,0xd3782400b6041,36,0x8bc03e45128655156e2bbc0ff07240e42023c32705bc0c9213402ae00031a2834445fc855f0e6c151868f859300961a805be8b8917161a9435785540e0200602b00012⟩,
⟨115,0x1a6f0540240082031,21,0x22603fc0a0414e802306a2341023001050b26012c0018c291a48347c2b005540c3001bc68a0d11⟩,
⟨35,0xd3782a0120041,27,0xa74196002306a2341007c8073000630846148d241a3e164c02585d116fa1a94357855400241c0400c05600c3001bc68a0d11⟩,
⟨35,0x69bc120041,28,0xa9828740118cea17782ee85d982b10c9001bc35286a00d5e23582aa0d141a223010689003717f21c0400c055f0e6c151868f8560⟩,
⟨24,0x34de041,32,0x6320cf813c027a0bba0328060063f0ba217b83528bca1226245448b00230b26012c38080181a2834440018c29185631606920d1f0ac015503020012⟩,
⟨35,0x6b242000e80488184092041,21,0x4c8048e1920515829c051a0a2406001050ab8157c2a380031852349068f85600aa8341800c071a⟩,
⟨55,0x35920f10700244082018,70,0x37401d315440dc80ef0a6f04fe0e9c20c0a5319c81ce03f7031519da2adc25707301778190c2a0854017740cf819e0d0c1766342418c84c90c301920681827805380a04146829e0a8e31603020d06120e2e241ac00180bdc24540650003185634902ee85d10b24008c2af0bf90abe1cd82a30d1f0ac025782aa055c121c244c00906a7⟩,
⟨75,0xe005401840b80580278104038019,17,0x2f507500c64054833e000630a462c0d241a3e1580302001206b000602ae0554⟩,
⟨55,0x35920f107002a0122041,35,0x2941d4072008c2195832702da00960d6000c05ee122a03280018c2b1a4817742e88592004615785fc855f0e6c151868f856012bc15502ae090e122600483538037⟩,
⟨35,0x1ac90788380122041,38,0x55b87380a820cfc3218aea0aa028ac01b85dd0ba216480118d2206b01c38353871a18043160692095e0aa81570302001817f2157c39b05461a3e15802af090e12262e2448a8012⟩,
⟨55,0x1e20e005482440c2041,44,0x156e1ce02a0830f0c862ba81238a2b0a8e31605fc855f0e6c15182af0b890bda24541ac029c04f0032861585d01226344068300181a060a7806005921a28008c4af055c121c00480018c291a48347c2b00554⟩,
⟨35,0xf107002440c2041,40,0x648105c18a8171095c011806883cc0e400ea013f8531006e340c13c029e018003281ac0003185230ac61b0c381a48347c2b00d06003017404898d100b243450011895e0aa815704870012⟩,
⟨35,0x788380122041,28,0x15d41df014e07a514560b1407406a20d40008c483890e0abc2fe42af85471a2634404af05540ab81cd82a30d1f0ac000486830018⟩,
⟨55,0xd4e03c81ae0a90488180082018,27,0x16483d081f314782ba83c08247052a1e945260a2b0a8e25782ae06a00538341800c0d03053c15505dd055f0e6c151868f8560⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨55,0x7002440c0041,42,0x257091001ba174039803e30798242c04003a801d000dc0a104580c8c340c140828d053c345033282c50d4e1a880018c291a481cd82a30d1f0024341800c06fd004634782b00d131a2025782aa055c⟩,
⟨75,0x700244082018,53,0x3410630190c1868a3c10062ac824d8491193813c44168ad006423244195832f08b01e043bf8d03052a0a7862c07360a8c1810009016d066430e01ac05430a7a3418515855f0f4a14f801b80181a48347c37e80231a3c15806898d1012bc15502ae0547⟩,
⟨111,0xce88380122041,38,0x57c8c1318101e04568032811f00cbc22c07360a8c05b41990c3806b0150c29e8d061456157c3d2853e006e00606920d1f0dfa008c68f05601a2634404af05540ab8151c15f804b⟩,
⟨115,0x700244082030,42,0x20007890626103c6098c0805ea0c9419402a40654157c39b054602da13242a183320a7a30e06830358057e012c137806f0f4a14f801b8d241a3e1bf40118d1e0ac0344c688095e0aa815702a38018⟩,
⟨35,0x380122041,46,0x68a059205641e783980bae17c830203be055b14761e0423c807304de01bc060004b0f4a28ac2a1853e02da0d6029e80370dfa008c2af8547000634786148c581a48347c2b00d131a2025782aa055c0c0800486830018⟩,
⟨55,0x548244082019,29,0x2d315d417b82c7859205a22f4039b05461a3e243448a06a00d621bf448b0023002434782b00d131a2025782aa055c1456157c3d28547⟩,
⟨75,0xce883a01c20ba05802a4110041,12,0xefe2ba82a38bd00e6c151868f85600d401ac4515855f⟩,
⟨55,0x2a4122041,45,0x4090fd003d855b85d0122e32586010bfe147e29300258d0c0992340c14a829c05020a7801b87a50a8e000c6920d0600302f4039b05461a3e157c48906a00d621bf448b0023002434782b00d131a2025782aa055c⟩,
⟨111,0x4881a0082018,35,0x12b806e872c0798174404003a80b24340c144029e000630d86920d1f0a8c24344890b89122811d0267803700301bf448b0023002434782b00d131a2025782aa055c⟩,
⟨111,0x2440d0041,59,0x2ed81cc0698008626dc0b1099e061c1f5c66a8c83191433b86778ac8156e12b834f0c0806500d4c5850d03075002d415f809700de151c0018c29186c34905e807360a8c347c2af890d122423c435006b11712245023a00370dfa245801180121a3c15806898d1012bc15502ae0018⟩,
⟨67,0x19d0cd10244082019,54,0x5db03980d30010c4db8162133c0c383eb8c8319142b2c0538ab7095c1a785dd832806a62c282a38c291a482f4039b05461a3e157c486891211e21a803588b89122811d001b86fd122c008c0090d1e0ac0344c688095e0aa8157000c06e100de025c00182bf⟩,
⟨35,0x244082029,21,0xd140b240f800738003186c349068f890d0dfa245801180121a3c15806898d1012bc15502ae006f⟩,
⟨35,0x122041,8,0x53c010c68183a8004600dc2aa0018⟩,
⟨33,0x150041,69,0x5530aba2c881f28b1214e433d46758cea0d3a30204db849b19402b28568042a0e600be413b0adf0952105c27182ff09cc055c15782ad004201a81628097053a07f8370838002aa1ce401780d507820f301a683a80a6806982af8003184230a461b0d2412bc157039b05461a3e158030200121a080d4468300180d401abc0118554⟩,
⟨47,0x3f41d00e105b8258082036,30,0x4db899e14c8271452c0497093623586500c8315be28ac568082d0042151c6750cf519d62b2835006af004615505e807360a8c347c2b0055f⟩,
⟨47,0x33a20e802080d8060019,37,0x4880efc1e9c01783280dfa33ac6750a25159412a42a38d1e1a2634404af055c11ac0d446830018057e2ba856f8bd0058a1cd82a30d1f0ac01a8035780230aa828ac010855f⟩,
⟨55,0xfc83c81d00a604401c4082019,22,0x2ae8bd6173a27c017688800ab82ba85e802c50e6c151868f8560145600842af86a00d5e008c2aa0cea⟩,
⟨67,0x7e83c81d00e106402c414e041,26,0x59e89e417042f585318a6514c820b850309eb0a8e158046b0cea195a33d4675855b18101a8035780230aa828ac010855f⟩,
⟨106,0x10e83c81d00e106a031812c041,12,0x129a2e7435006af004615505e807360a8c347c2b0055f⟩,
⟨111,0x67442000f207402c0112041,26,0x5400a5314002fb04f709fc17ac20a441f07360a8c347c2b0001811ac2ba851580210abe1a8035780230aa81eac3d68547⟩,
⟨106,0x67441e40e80640224082019,78,0x1b885ea0b241ad41398270171c1744127832416e4236007b040f14f22dfc364840914a62f58531855d00d433ac675055b1810343019404c90dfa03300178322144211e40378cf6198232fc65c8ae51a3c30e06898d1012bc157000908d615be2f4016287360a8c1a803578a2b0042157c3d387ad0f46151c0ab81a5057e0d440118d060030155004b80031852349068f8560⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨36,0x33a20e80640224082019,37,0x5c003b8006c02e822703fc19542680648059c1628601006a00481eac0d28547000630846148d241a3e15806898d1012bc1570302001206a2341800c06a0058a1abc0118554⟩,
⟨106,0x3f41e60f007403840f8041,23,0x27b852d895a0aac1cb45ff001817a01cd82a30d1f0ac033d4675855b18101a8035780230aa828ac010855f⟩,
⟨36,0x19d10740320082019,40,0x6e010c035055b18100ca02a106fd064200bc51084790096009056f8d1e187034906898d1012bc157046b03511a0c00603500a2b00420afc5e802c50d5e008c2aa07360a8c347c2b0055f⟩,
⟨36,0xce88320082019,42,0x53d8a53163a2f105340cfb171c03c457102d1065011985ff0bfd1488290c2c686f6149800906898d1012bc157046b03511a0c00603500a2b00420afc5e802c50d5e008c2aa07360a8c347c2b0055f⟩,
⟨36,0x6744082019,45,0x54814842adc2f68b78065011981698b891940012c37e8aea16ac2d6056c07ac16b428d00120bd0058a0afc2a38d1e1a2634404af055c0e6c151868f8560002423581a88d0600301a8035780230aa828ac010855f⟩,
⟨47,0x67441fa0f00740384192041,32,0x10a205045ce8ab70096155c34e87ac0ab8151c001801211ac2b7c5750bd00e6c151868f856000d41ccc675055b18101a8035780230aa828ac010855f⟩,
⟨47,0x33a20fd07403840e2041,53,0xb1b14f229605298a64176c2ee80258bb3056234502c9002f19f633d86750ae50ab601a80340c080e6630ac4af055c11ac1a803578a2b0042192014681fe053a34105e807360a8c157c38500a0000609f01408d060aa8006001180241842349068f8560⟩,
⟨47,0x19d107403840e2041,31,0x9e002801df03500ca81b5854206501cc0017855c187001740ff029d1a0830846920d1f0ac009f014080240c0800481a880231a0c00602aa0003⟩,
⟨47,0xce883a01c2041,32,0x17fc01bc5cc077f156e28885128701005e2ba856f8bd00ab8151c39b05461a3e158000906a00d5e28ac010855f09920a0401205541a0c23580118018⟩,
⟨55,0xce883c41d0041,29,0x6f0efe2ba85110bf90a8e1cd82a30d1f0ac01a8051580210abe132414080241a0c235800c06a2005e1abc0118d131a2025782aa055c⟩,
⟨67,0xd7a04001e00e80700324082030,35,0x1ffc4028865110033a8660855508682b945760aea0d4028ac35106af00462ee82af87360a8c1eb001088510a8e05080018d131a2025782aa055c1852349068f8560⟩,
⟨47,0x67441d0041,57,0xc9f093604f82788806105a0ca819082120e72010c42887ac0b24028037e80371774050868a06460d4e00bc2af85471a3c30a461c0d131a2025782ae07360a8c1abc010828d03cc01740ff029d1a0830846920d1f0ac009f014080240c0800481a880231a0c00602aa0003⟩,
⟨36,0x33a2041,22,0x50058f0dec00bc13e02810048157c0018c211a48347c2b00d131a2025782aa055c1a0c00600118021⟩,
⟨47,0x1d2041,12,0x1961bd82af8d131a2025782aa055c0030008c0108024⟩,
⟨3,0xe2041,27,0xbd40ed802600bc11986108c380c08004801f01fe1a04027415f829e1852349068f85600006340c01203510046341800c0554⟩,
⟨3,0x41,47,0x28446750a5c1082156c5ff09ee13f82ddc5bc0ab7105220f86718cdd171228945108af017162df4380800315d42b7c0178bd0058a0a7868180241456008435006af11ac008c00c00120e6c15182aa0d1f0ac0151c2af855c⟩,
⟨18,0x69bb3a011004e82400e005e02800e006002e010007c02c008,55,0x25e4370863c0e7208840bf8ba4067c0d101c109af19de197c51685d0123a014c35309931a34349049b850c12fe25f437e07010dfa1bf804e88d71864309c62b852b07f40ff02008d1300a40144688014902a2341432b04da000a1d4068088db03fc34086818003⟩,
⟨24,0x6b1f4dd9d011883e41e00a804c82400e003801800b8038008,23,0x1af40bb007c01a40ea42008d0b0a1830d817c0d2413201bf437f00050ea0340446d81fe1a04340c4be8003⟩,
⟨33,0xd916b1f4db9d008804001f20e804c825012005102700c0040008,23,0x1e483d485920ba008c401406a612422bb02f68d141326346858500050ea034040ff0d021a0625f4688099d⟩,
⟨35,0xd63e9bb4db9d008804001f20e8054026412007002881380700300170080038008,40,0xff62adc2c905c3046200a03328d140e26248435e06b50d701ad80bb007c186c349068f802101a40ea42008d0b0a56235c00c099d161400143a80d0103fc34082f8097d126e0be86818003⟩,
⟨36,0x3537a6ece8066022010107c83a01b80d806803241800bc05602a013209404800c0040008,22,0x5d009281304174065a8cb619662ecc4470802100e00a043906990f52342000287501a023408681897d⟩,
⟨38,0xd6480e006002d0148044010005,12,0x2ec1af803e0c361a4434903870d1f0e34300868d00d2⟩,
⟨36,0xd63e9bb4db9d011884402020f9074036015009904801440700300170080038008,37,0xc3602ee34901e98d1f0cca1a9811885921a28009801200d2082a0ea42008d0b0a18269c4d4092112440be063f0b0a000a1d4068081fe1a0418104be893705f4340c6880003⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨47,0x3647a6e13f07e82020f905402400e005e01f00e006002d0088030010005,27,0x1c4c27706b506fe05d810a05d308260ea407a81b11a161cc039b0c140a56319861b0bf817f2235c69207011a3e1ce40690003⟩,
⟨55,0x3645ac7d4e69bb4db9d011804402020f907402a01320900380144060020,23,0xed41d484ae1a1603382958bcc179c1a6c35302310b24209060000050ea034040ff0d021a06181067a0003⟩,
⟨47,0x3647a6e13f07e82020f905402400e005e01f00e006002e0088030010005,6,0x295840111ae00bc3808003⟩,
⟨47,0x6b1f4dda6dce809f846011008083e41d00a804c82400e005e02880f80700300170080018008,11,0x345001b8d1a005e33d000287501a0207f86810d03⟩,
⟨35,0x358fa6ed36e7402200f907402a013209003801780a204e01f00e006002e0100070018008,10,0x11885880d400090017802303fc340868185f0⟩,
⟨24,0x1ac7d3767402200f907402a013209003801780a204e01f00e006002e0100070018008,25,0x5cf095c00a04ce807d1a4819d400c06fd0dfc25fc46b83aa0a4e008c58500050ea0340446d81fe1a04340c2f80003⟩,
⟨24,0xd63e9bb3a011007c83a0150090038017809c03e01c00c005c02000e0058018008,16,0x1a481bf861488d7013a140800c00050ea03404681001205f4340c17a8003⟩,
⟨24,0x69bb3a011007c83a0150090038017809c03e01c00c005c02000e0058018008,38,0x40905940d720f504bf850d02ec05dc04e807c186c30a469207040e021c0006888d707fe0ea82938d101a26006058504da000a1d4068088db03fc3408302001205f4340c17a8003⟩,
⟨24,0x34dd9d008803a0150090038017809c03e01c00c005c02000e0058018008,29,0x3ce06f805dc10a007c0e3003481d48d130802342c688052b0a5a30d846b8d240df830386078018000a1d4068088db03fc34086818003⟩,
⟨35,0x69bb3a00f807403401520900380138070030017008002c00c,34,0x39801b117e81b9454d0a9d0f0029f406905ed0f5025d820d04011a200274295852d1852148046b8d241a341bf06070c0f161400143a80d011a04340c46d8003⟩,
⟨36,0xdd5e7404fc0f907883a01600a9053027412003801800b4040016,30,0x43909921002148455b85d301ea1cc060a0bf817f226746780c961922220c3be87a8126e02746148d24161400143a80d011a04340c5158003⟩,
⟨47,0x6df3645a6dce803e41e20b00548264120051,16,0x4621a982c10817103c264c3a80d0111b607f86810d030c0830006898d10⟩,
⟨36,0x34dd9d013f03e41e20e806002a413a09002880e006002e0100058018008,34,0x2c90108108000403500097024c0274357829e005e34503238d1a1a30347c01205200cac136800287501a023408681860408020e2829583f11a2634402968003⟩,
⟨47,0x3645a6dce803e41d00b005482640a2011,19,0x8c4353059210fa21003be8b0a0c0828ac68a0d1a0f501d406808d021a06264c6898d10⟩,
⟨36,0x34dd9d013f03e41d00c0054827412007002880e006002e0100058018008,34,0x43a858210040044315860e0c7000bc4c987a8013a30a43238d240e021bf801200d21a260e282008d100a5614b432b00050ea034040ff0d021a0618101f88003⟩,
⟨24,0x1a6ece804401d0090038017809c03e01c00c005c02000e0058018008,17,0x58704621abc516869c11ae0090011801803fc34082f8060400240be868182f5⟩,
⟨35,0x7c83a41740a904801c0060020,7,0x1a70293832e1a20344c37b0003⟩,
⟨35,0xce804401d20a904801c0060020,18,0x55b80ce0a422ff82c70a451a441bf06088023161400143a80d011a04340c46d8003⟩,
⟨36,0x34dc0f805402400e006801c00c0022005,11,0xea4685807e0a5630d846b8d240df8303846d8003⟩,
⟨55,0x34dc0e906002a012007001c00c0022005,13,0xc361a4801f837803a91a26342c688052b0a5a00903708003⟩,
⟨18,0x69bb3a011004801c0070030010007001e008,37,0x2310b2419d437c0d131a200ea84bf807e013a30d86148d241a281c0041a88d7006e008c3708018037a004800287501a02236c17d01d903b007f86810d0303b6077c0f002f5⟩,
⟨24,0xd3767402200a804801c00a004e01800b8040009,43,0x3d439805d016561e485b600491a4830006778cb71a281bf038087000bda344c3b8897c106a235c2c48d100a1814ac1c203aa041e2c2868388db034a00fc020029e007c00143a80d0103fc34086818003⟩,
⟨67,0x3757a9bce809f84600f907803a01b00cf06482e013c09904702200e005e02800c005a020,41,0xbea11861ba856a89be18262d045d706390e60186430700f506781a985b905d00e722230411878f133a33406600cba196e001468d06470cac31606920c000e30344c38088500ea034046810d03⟩,
⟨67,0x6c874dd9d007803a015209e04c823811007002f014009c04801800b8050020,27,0x27c037d088012f032580218c000bda344c1c504011a201648295852d1a2828b43238d1a0b0e1bf038087000cac17c04bb0003⟩,
⟨18,0x34dd9d008802400e0038018008003800f,52,0x16b220a82c905850bda345065b0cad176632546490802100e220c439038a0b1234403be852b0a5a148046b804312ec008c00c0937053c066801f0040007e069400901e003b0076418f82fa05ea2c2868400050ea0340446d81fe1a04340c0f30003⟩,
⟨67,0x6b241c003c0100074012005,2,0x2206a7⟩,
⟨67,0x69bb3a00f107402a412008e017008003a009,41,0x646104008fc2c90d14008604ec185838a080219581f8852b1a26344043e8c91105224f0439077d161406942c4852d11ae0100400030e05f614804bb029e007c00143a80d0103fc34086818003⟩,
⟨68,0x3591a6d0e403c41d00d8044021c09c048,7,0x22385ac88500b2417b468a0d10⟩,
⟨67,0xd3767402200f107402a4120030010007401e009,41,0x13517f0303c68f8a420d4e34680220078008632d864a8829127821c843e87810efa16244bb0800053c066801f0040034a2c2800287501a0207f86810d0303cc0c2818702fb0a4014b446b8003⟩,
⟨75,0x1ac9ce807e01e20b00548270132090,15,0x4d43538bf8102e303c68f8a421328300868d00050ea034046810d03⟩,
⟨94,0x6b234db9d008803c41d00d805802a41320300100074022008,44,0x60a005c39801081a482fe030c8d1f1508191835206a60ba008c400d8044196c324c64a8829127024f0439087d0cac0260689814b10000c3817d877d12ec2c283d405ed1a20052802800050ea034046810d03⟩,
⟨94,0xce804401e20e805802a4132090018008003a008,19,0x3ec2c486a000bc012c3c089760f502c2800287501a0207f86810d03061414b446b8003⟩,
⟨104,0x6b1f3a00e004c018009201d,12,0x1a48347c05086a60248195800287501a02340814f0d03⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨106,0xdebeb1f3a01f007883a01c20cf06682c013004901c008003a008,16,0x17982a4060782ce0c2e00b00508c290cac342000287501a02340814f0d03⟩,
⟨106,0x6b233a01f008803c41d00b004c0240092038018008003a008,26,0x5e60a8f181c349003500680ba010d846d8d130c08052c35785ed1a2014b446b814a00a000143a80d0103fc34086818003⟩,
⟨111,0x6b233a011007883a01700b00548240110038018008003a008,25,0x5e61080164803507801614236c688052d11ae0528302014b00a000143a80d0103fc340868186a00d5e017868a0003⟩,
⟨44,0x1b21d63e8fb3a00b905482600c00380100050018008,20,0xace00b00070c29014634900930647095830386078a241456195800287501a02340814f0d03⟩,
⟨104,0x35919d008803c41d00b805802a4120038018008003a008,36,0x14fa29542f289fe197c32586708ce6139201a803405920f581eac03785ed1a280c3817d8d131a2014b446b814a0c08052c02800050ea034040ff0d021a061abc02f0003⟩,
⟨104,0xd3767402200f107402a4120038018008003a00f,38,0x5e98ced107c252051c8aea1798201060786a71766300868d006800581a80357805e0086344c688052b0a5a148046b8d0811b6026002800050ea034040ff0d021a060c3817d8003⟩,
⟨106,0x6f5f6459d007c83c015209804800e004001d,23,0x5c2b381610250344c688052d0d3800f804486af053c07f804c00050ea034046810d030c8e19586148003⟩,
⟨111,0xd646a6f3a00f907903c01d00e106b83401620a904f826411c04e,24,0x14ee281c5dc0c0a0bd61d5c514882819c033004b40977161428ac3d409901a26272042987501a02340868185ed⟩,
⟨111,0xd4de7402200f0054827c13809904802380e005102700c0040008,37,0x6fa143825e02e805820b2400a007d86a600de214c3158638005e14b45168c00132017b46898b0a000a1d4068081fe1a04340c01186fc11b6191c32b0d141a341c043020003⟩,
⟨115,0x334411007c83c01820a904e0264120030,8,0xb0e03ec516869c000a1d406808d02⟩,
⟨111,0x33a011007802a413e09c04c824011c0700180080018008,12,0xde052c0a501fe1a04344029680730df8236c6818003⟩,
⟨121,0x6c8b58f9d013f03f41f20f0074033c1920b0054827c13208e,35,0x282446088c302762ee05b90c131744330065d09c019222b9c43b0b550f1225d04b4877c0f021df44200b0a000a28ac3d408001320300060408500ea034046810d03⟩,
⟨128,0x6b235379d00a603d01d80e506c03241700a903e01c00b8050027011005800c,14,0x62d0c43080e16ec0dd01b80ba0211436486560ea034046810d03⟩,
⟨121,0x35379fcce805302380fd07c83c01d00c9054826411c07c03801840a004e022008003a00c,34,0x4bc06ea0f3e0200532840a05fc06a4182062b0c1c18e003c85ed0be00260002830e05f63468323865614561ea03a80d011a04340c4c80c000e30344c3808c08⟩,
⟨120,0x34dd9d008803c015209904802380e006102800c004001d,47,0x208830c85d00608197c103006e0616100403c00790b2401c809a80fb0130008c32386561856312869207001a2834683808d0b0a56344c688052d00e61bf046d804800de0c3817d805003fc0c2800287501a0234086818003⟩,
⟨104,0x34dd9d008802a412007001c00c004000f,42,0x31c062b12d216044b409770d4c010003c019a00de30004c80d131a2014b403987a800d4191c69206fc0e021c0003400231614195846d81e60614014000287501a0207f86810d03061c0bec0090003⟩,
⟨111,0x1ac7d4e69bb3a012808803e41e40f007082a013e09901c00c0040011,19,0x16481ea881200fc18101d4820f1a1614ac296897f12d02c2800287501a0234086818003⟩,
⟨115,0x3645a9bd3767401f20f0074032415009f04c81840a2011,25,0x3ee075232c8685879218fc14302e80795102408e811a8604161434684be89901800344c3d487501a0234086818003⟩,
⟨115,0x6a6f4dd9d008803f41e00c9054027c1320900380184060020,21,0x78e16720a50295820f00e61be03d487501a0207f86810d0305de1c044be89901a261bf046d8003⟩,
⟨111,0xd4de9bb3a0110078026412007001c00c004000f,38,0x2b486bd001c05d803f00d1075416480248073026a03ec353006f18001bf4689830a0130014000287501a0207f86810d03061c0bec00900680df830d8692070011b6345068d0701⟩,
⟨111,0x69bb3a0110078026412007001c00c004000f,41,0x80f0d7216502c3856907a81b84007060402ec01f801f80d112fe083c28683aa0a4e3438688006f186c25f469206fc0e081c043800b0a11b602600280012000a1d4068081fe1a04340c0340003⟩,
⟨115,0x6eab645b21d6383c41d00d806803241880b804f826410e029,8,0x19640fb863f084f101e1e643d48c00⟩,
⟨25,0x6c8b3a011007c83c41d00990480144070030014808003a00f,44,0x12fc1864353010804621648039856b003234906188c36042807840038c19009434504c987180c8e3468585065611b60260028030e05f6344c688052d11ae18100cd01fe01a200143a80d011a04340c4be8003⟩,
⟨7,0x37ae1100380144070030014808003c014008803c018005,14,0x60d0c59000e16000f085690ac808500bb007e001c30d80cd00d1⟩,
⟨25,0x34dd9d0088026412007001c00c004000f,25,0x19181c347c69200070752083c68580370a56235c03788db05f602600280012000a1d4068081fe1a04340c0340003⟩,
⟨7,0x1a6ece8044012007001c00c004000f,36,0x2e159c0b081281a2634401d50089000e30a43238d240e021c000a588d7034c140814f001900d0014004c02fb002419586820d05000a1d4068088db03fc34086818003⟩,
⟨18,0xd3767401a00a804801c0050009,31,0x203c37c02a00b1201240d3003e00803410682800503fc345041a87501a0234086818c000e02344c68803aa15fa1bf046b88db0a56342c1d48003⟩,
⟨25,0x3645a9cd3769b747f9d007c82640a2011,17,0x2310b241a98409097f0a182c283a80d011a04340c302052b1800344c6880003⟩,
⟨18,0x34dd9d008802a012007001800a004000e,37,0x6960c0626c04ee06a005ce0b98357829e0032174017d005200a005100090d140df81c0441a88d70a56344c6858d1007520ea846d860400ba07f800287501a0234086818003⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨64,0x3591a6dce807802000c104e8180098048,13,0x9dc0d0419d42e80d130b2434403a80d011a04340c3500d14⟩,
⟨64,0x1babd37674015009804801c00a203801800a404000d,82,0x17b8c4e0e6215e02e985f8178c29d8500094c10aa0d845ce8cf019be12005590cea09322ef056106cb0c4e1b24381857b0afe1c3818a073609383280565858b095a010057682e715fa10a837e00d804ec167c350083511ae0ab403b04be013a07283578502053c2c2832b04da11b6014402902f505f401406148c6602ec00fc370807e0700085006880050ea0340461b0d2403fc34086818003⟩,
⟨74,0x3645a6cce804a01f20c1054026412006902880c005200d,33,0x23b16062ce8147899d19e8248802984ae0b0e08541ea03ff1a0a2c2826d08db01a2014437082ef126e0be802800050ea034040ff0d021a06235c4bf8971⟩,
⟨74,0xce804a01820a804c82400e006902880c005200d,20,0xb2420481ea8c001a2634400250d140df81c044b8883511ae2c283a80d011a04340c46d8604⟩,
⟨104,0x3645a6d074034017009904b025010e048,11,0x31f843908240f52164868a0c001a34344c6880589⟩,
⟨111,0x3e41e20e806c03401920b804c8258128087,9,0xbfd15ce209467707a218fc31f443907a9⟩,
⟨115,0x6b244600f907883a01ce0d806b82e014c09e04c825810e029,10,0x4de8bcc128a20b057783f319de33401fa8855⟩,
⟨115,0x69b73a00f9074034016e0a604f0264128070033012006c029,26,0x5618cea156425182490921194001cc42a83f50d942ecc68a059200de1c040340589161434204bd08010ea034046810d03⟩,
⟨115,0x6eaf4db9d008803e416e0a604f026412809003801a40cc05101b00c0052020,21,0x2107a61ca43898233019c0f5403d00730c0800fc00287501a0207f86810d030dc2344c68804ae⟩,
⟨64,0x3757a6ece8044015009003800e0060020,45,0x3d81a4201a06068c0f00e620044bd04ac042a344c2008d100a5614b4025093700800e00370821402ec01f861b0d2411b6181002e80d100a20be818f82f500a0051001f8012000e00143a80d0103fc34086818003⟩,
⟨33,0x36459d008803e41e20e804c825012005102480c0040008,16,0x17981a98010823100f400143a80d0103fc34086818d131a2014b446b8003⟩,
⟨18,0x1a6ece8044015009003800e0060020,40,0x104e2eb85d208020b2401a001089930ba0344c4be89371a2000dc281052d1a28235c68d06f1181c347c02002fa00a401400a2003f0024236c302005d000e07f800287501a0234086818003⟩,
⟨33,0x3755a6ed36e7401d00a904c82400e0051,10,0x290002f0de2303868f88db03fc34086818003⟩,
⟨64,0x6c8b4dda6dce803a015209904801c00a2048,34,0x50e05d00df41bf011a83950d4c1df02c90978103825dc64b0d14180016083238d1a1614195846d81fe0c080fc43d407501a02340868189761a2634402c48003⟩,
⟨64,0x34dda6dce803a015209904801c00a2048,25,0x872126e20080258bb31a2816483c0877d108014803808c0f008016245850d080c081ea03a80d011a04340c4bb0003⟩,
⟨74,0x6c8f4dda6dce803a01900a904e826411807003000b004802000a004401c008,30,0x53508a5192600544f7077c0d4e269c2050a3b10fa21e868587810efa14ac2900a2d0e02303c58500050f501d406808d021a0625d83500003⟩,
⟨21,0x34dda6dce8044013209003800e0060020,38,0x685840a0a56248c48f097f12cc00543530c001a34012849b82fa00a0014402c8054039c0510118819b0b7201006898d1000ba001c0ff00050ea034046810d03004625d80090003⟩,
⟨21,0x1a6ece8044013209003800e0060020,26,0x11885870d381dec37e077d11ae0eb4293801512ec1ea058508db00ba001c0ff00050ea034046810d0307e2008c0090003⟩,
⟨74,0xc105482400e0060,4,0xdf81a7046b88db⟩,
⟨75,0x1a6ece803e01a00bc05682a413009004601c0098038,32,0xb040b28453808914d430a42e806170a40349068d06a40df830386078656000a1d4068088db03fc340814f0d030d40344c688052d00941abc4f70003⟩,
⟨115,0xd4de9b81f20f107402f015a0a9046021c0c004c,13,0x5d00d4e29a85e608a415d4324841485200d4027b85158003⟩,
⟨7,0xd37674022009003800e0060020,54,0x44007ac192c20b42c9058209580b2802780891a2830a468d0d2402521c0438000731456012c4d589ee0814344c6858d100a5614b402502fa00a4014002881ce02881a8001f06af053c005401180120c0801740038656000a1d4068088db03fc34086818003⟩,
⟨18,0x6eaf591a6dce809982200f907b03c81d00e106c035c1520900448144060020,19,0x2d2c39405ed0be008cc067007a0b241eb03d680050ea034040ff0d021a06344068a0604⟩,
⟨21,0xdd5eb2347d9d008803e41d00e106b83501800b8054827412006001b00c0058020,35,0x26e824e8ca11938324444000120d0a181002e89ee03b010a82050401161400140ff06a0095c14b46858521105a20183a80d011a04340c56304ac134c0bd41850003⟩,
⟨18,0x1babd6469b747d9d013304401f20f607903a01c20d806b82c41520a604b02400aa0300168090040008,22,0xa000120b2417b4465814b0022052820d0051081634502e8001c1a4807f800287501a0234086818d10⟩,
⟨18,0xd1f67402200f907802a413009003800e4060020,45,0x568002601b802802fa002a004824b0ac6100c2e9061586270d4c346869201290e021c0032b08db097e0dac2610023007c00140ff06a0095c344c688052d00941abc290882d09580af414f07501a0234086818003⟩,
⟨21,0xf907883a01c20d806002dc152087,3,0x2b2c4210bcc⟩,
⟨18,0x34dd9d008803e415209804801c0060020,29,0x496100c2e8c31386460248005429000120cac001401186a01a263440296882d095814ac02506af057a0a7800387501a0234086818003⟩,
⟨18,0x1a6ece8044015209804801c0060020,54,0x54409fe0e4e10282e200510be00044067007a0b2420e05be85d00038345030b85201a48346835206fc181c303c009082d0a42344c2560d0b1a2014ac29684ae00941a8001f02bd0d5e0a785850656000a1d4068088db03fc3408681836b0984001c0118003⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨75,0x1b21d63e7401f00e805482640e0060,9,0x81d18001a9037e0c0f0ea034046810d03⟩,
⟨115,0xd7a6b1c3f019807c83a01b00b805b8264110087,6,0x5d18ac3127025044390801⟩,
⟨41,0x34dd9d008803c41520900380180060020,47,0xbd40218074005201740220040019c2adc0398c1417f02fe465b0cf015d43254648877c0c8c1a9c51d887d0f021df42900b0a0cac00140ff04c2000e1ea03a80d011a04340c350004b1a263440296804a0024008c46d8003⟩,
⟨41,0x1a6ece804401520900380180060020,46,0x4a6085317182adc2f680ce00f41604401062b0c702f3863c8969133a33d043e897312ee300035306471a341c04014804b1a263440296804a0d402c2832b000511b607f8261000700461ea000907501a0234086818003⟩,
⟨128,0x1ac7d3767401f20e807003601700b705882a4132070,24,0x110032504fe0c7c158601cc5d206470c4e1c0430683950c7019581f887a8105a33bc40c87501a0234086818003⟩,
⟨128,0xd63e9bb3a00f907403801b00b805b82a4132070,20,0x17422b0c49c0941192a21c83be077d010033bc40c88010a422c283d407501a0234086818003⟩,
⟨131,0x68fb3a00f907403601ac0b805b02c0152099,38,0x4f7092414ae269c45e89bb133c2fa83e00800100a2acc605087215ce24e05d90ba2145a21e83be8c92192c2ba863f8ca119ce2aac648877c14761e043d407501a0234086818b0a⟩,
⟨64,0xd3767402200f906c02d81600a904801c0060020,39,0x10c03c014b034e0100464805001f6234817d093710e420080418c8c192a1df051d887a0f021df4585000503fc130800380230f5000483a80d011a04340c35880290a5a14ac5168003⟩,
⟨67,0x8e01840aa03c0100074022005,2,0x370304⟩,
⟨120,0x11603e41ca0bc05c02c8152094,3,0x24984f80be4⟩,
⟨132,0x1bd7d9169b73a00c803a01840b8055,11,0x44431e05920cac00143a80d011a04340c68a0d1a⟩,
⟨120,0x1a6e0cc83e41e40f007403801b00d706482e01640a904f0250110087,18,0x593850f181401e056a87a00f4428b463e8a4118f431e463f0cb518f833f863d8003⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0xa20140027804e009a01300248048008e01180228042008200fc01f003d007800ec01d0039007000d801a8034006600c80188030005c00b4015802a0050009c01280220040007c00f001d004c007000d801a002e005800a001300220040007800e001a0030005800a001200200030005000800080008000 else 0x13c027404e009b0134026404c0097012c024c04900910120023c047008d0116022401b80240110021c043008200fe01f803e807c00f601e803b807600ea01d0039007100e001b8021806d00d801ac034806700cc0194032006300c40184030005f00ba017002d805a00b2016002b805600aa01500298052) else (if page<3 then 0x1e403c007780ee01da03b007580ea01d2039807280e401c6038806f80de01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033806480c7018c031406200c30184030405f80be017a02ec05d00b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a60148028c05100a1 else (if page<4 then 0x27804ec09d0139027004dc09b0135026804cc0990131026004bc097012d025804ac0950129024e04980928124024604880908120023c047408e011b0234046408c0117022c045408a011202220440087810d021804280848108020e041808201020202040007f80fe01fa03f007d80fa01ee03d407a00f3 else 0x318062c0c501890310061c0c30185030606080c0017f02fc05f40be017b02f405dc0bb017502e805cc0b9017002de05b80b6016b00bc05a80b4816802ce05980b2816302c0057c0ae815c02b605680ac815802ae05580aa015302a0053c0a7014d005805300a58148028e05180a28143028404fc09f013d))) else (if page<8 then (if page<6 then 0x3b407640ec01d703ac07540ea01d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c2038207000df81be037806e80dc81b7036c06d40da01b2035e06b803c81ad035606a40d301a5034400600d081a0033e06780ce819c033606640cc0196032a06500c901910320063c0c7018d else (if page<7 then 0x45208a01128224044608881108220043e087810e821c0436086810c8218042e085810982110420083c106820c041608281040207040a080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807c40f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207780ee81db else 0x4f009d813a827404e409c4137026c04d609a8134826804ce0998132826104c0097c12e825c04b6096412b825604aa0950129825204a20940127824e049a09301240246048a09101218242048008fc11f0019005e08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4115822a)) else (if page<9 then 0x5a40b4416802cf059c0b3416602cb05940b2416402c7058c0b0816082c0057c0af415d82ba05720ae015b82b605680ac015702ad05580aac15502a705460a8414f829e053a0a7014d829a05320a6014b829605280a4c149029105200a3c147028d05160a28143028505080a0c141028104fc09f413d8279 else (if page<10 then 0x6320c6018b831606240c44188030f061c0c34186030b06140c241838306060a0c10181830206020c0017f02fd05f801a817d82fa05f20be017b02f505e80bcc17902f105de0bb817602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d3 else 0x6e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836006be0d781ae835c06b60d681ac835806ae0d581aa8354069c0d301a5834a06920d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19c8338066e0cd8198802300800048014832d0658001c18f831e063a0c7018d831a)))) else (if page<16 then (if page<13 then (if page<12 then 0x7840efc1df03bd07760ee81dc83b8076e0ed81da03b307640eb81d683ac07560ea81d483a8074e0e981d283a407440e841d0039f073c0e741ce039b07340e641cb8396072a0e501c9839207220e401c7038d07180e281c48388070e0e101c1038006fc0df41be037b06f20de01bb837606ea0dd01b98372 else 0x8241044208040d0818102c2050409080c101420083ff07fc0fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ed83da07b20f601eb83d607aa0f4c1e903d107a00f3c1e703cb07940f241e403c7078c0f141e203c3) else (if page<14 then 0x8f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08ba1170229845108a0113c227044d0898112c22504490890111c2228444088611082208440087e10f821e843c087610e021b842e085a10b021504290850109c21304220842107c20f041c0836106820c8418082c105420a0413 else (if page<15 then 0x9a0020426704cd0998132426384c50988130c26104c1097e12f825e04bb097412e425b04b5096812cc25904b1096012b825684ac095412a425284a40946128825084a0093e127824e849b0934126424c0496092a125024904910920123c247048d0918122c2448487090a1210241848108fe11f423e047a else 0xa2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884ef09dc13b427604eb09d413a427404e709cc139427204e109c0137426e04da09b2136026b84d609aa135026984d1))) else (if page<19 then (if page<17 then 0xb2216402c7858d0b18162c2c505890b0e16182c205830b0401a02c0857e0afa15f0022057a0af215dc2bb05750ae615c82b8856f0adc15b42b6056b0ad415a42b405670acc15942b185620ac2000c296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c8518 else (if page<18 then 0xba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b4e16982d285a40b4616842d0059e0b3a16702cd859a0b3216602cb85960b2a16502c98592 else 0xc38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181830286040c06180801086010c0017fc2ff05fc0bf617e82fc85f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd217a02f385e40bc617802ef85de0bb8176c2ed05d90bb0175c2eb05d5)) else (if page<20 then 0xcc0197c32e065b0cb4196432c06560caa195032986520ca2193c327064c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200108187c30f061d else (if page<21 then 0xd4a1a9035186a20d421a8034f869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1c1a34346068b0d141a2434406870d0c1a1434206830d041a0033f867e0cfa19f033d867a0cf019dc33a86740ce619c833886700cde19b8336866c0cd619a833486670ccc1994332004b0094198c3310661 else 0xdda1bb037586ea0dd21ba037386e60dca1b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da61b4836886cf0d9c1b3436606cb0d941b2436406c50d881b0c36106c10d801afc35e86bc0d761ae835c86b80d6e1ad435a06b30d621ac035786ae0d5a1ab035586aa0d521aa035386a6))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xe681cc8398072f0e5c1cb039507290e501c9c39307250e481c8c39107210e401c7c38f071c0e361c6838c87180e2e1c5838a87140e261c48388070f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be037b86f60dea1bd004006f20de21bc037786ee else 0xee81dcc3b907710ee01dbc3b700780eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a987520ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b0735) else (if page<25 then 0xf721ee03db87b60f6a1ed03d987b20f621ec03d7810e0f5a1eb03d587a90f501e9c3d307a50f481e8c3d107a10f3e1e783ce879c0f361e683cc07970f2c1e543ca07930f241e443c8078f0f1c1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf077d0ef81de803987790ef01ddc3bb0775 else (if page<26 then 0xff81fec3fd07f90ff001bc3fb87f60fea03803fa07f30fe21fc03f787ed048e1fb03f587ea0fd21fa03f287e40fc61f883f007df0fbc1f743ee07db0fb41f643ec07d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba else 0x108c211042180151082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20ac4140826104a209041108211040207c40f081d1036206840c0816102a2050409881210222040407880e101a2030405880a1012202040308051008200c401080110001ffc3ff07fd))) else (if page<30 then (if page<28 then 0x111c2234446088b111422244440887110c221444208821102220043f887e10fa21f043d887a10f221e043b887410e621c8438887010de21b8436886c10d621a8434886810cc2190431886210c2218042f885e10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c4250849 else (if page<29 then 0x11b8236c46d08d711ac235046988d111a0233846608cb1194232446408c7118c231446208c1117e22f845e08bb117422e445a88b4116622c845888b0115e22b845688ac115622a845488a8114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f else 0x124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120c241448189021202240047f88fe11fa23f047d08f911ea23cc47908f011de23b847608eb11d423a447388e611c8238c47108e111c0237c46f08dd)) else (if page<31 then 0x12f825ec4bd097612ea020c4b9897212e225c04b7896e12da25b04b5896a12d2259c4b2896412c625884b0896012be25704ac895812ae25504a9895212a225404a7894e129a25304a5894a128a25104a18942128224fc49f093d127824ec49d0938126e24d849a0933126424c4498092f125c24b44950929 else (if page<32 then 0x138e27184e209c2138227004de89bc137426e44db89b6136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18981130025fc4bf097d else 0x1428284c5090a111420283c5070a0d141828285040a07140c28145020a03140428044ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f909f113e027bc4f709ec030827a44f409e713c827884f009df13bc27704ed89da13b2275c4eb09d513a8274c4e909d113a0273c4e709cd139827284e489c8)))) else (if page<38 then (if page<35 then (if page<34 then 0x14c0297852e0a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a42148228f451e0a3b147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05130a24144628885100a1e143a287050d8a1a1432286050b0a15 else 0x156c2ad455a0ab315642ac45580aaf155a2ab05558aaa15522aa05538aa6154a2a905518aa115402a7854e8a9c15322a6054b8a9415262a445470a8d15162a1c5430a8515082a0c5410a7f14fc29f453e0a7b14f429e453c0a7714e829cc5390a7114e029bc5370a6d14d629a85348a6814ce29945320a62) else (if page<36 then 0x15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d02b9c5730ae515c82b885708ae015be2b7856e8adc15b42b6456c0ad715ac2b5456a0ad315a42b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe15742ae455c0ab7 else (if page<37 then 0x16a02d3c5a70b4d16982d285a48b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516442c845900b1f16322c6058b8b16162a2c4c5888b10161e2c2c5850b0916102c1c5828b0416062c085808afe else 0x17342e645cb8b96172a2e505c90b90171e2e385c68b8c17142e245c40b87170c2e145c10b8117002df85be8b7c16f42de45bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b51))) else (if page<41 then (if page<39 then 0x17d82fac5f50be817ce2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd217a22f405e78bce179a2f305e50bc9178a2f005df8bbc17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60baa17522ea05d38ba6174a2e905d18ba2173e2e785ce8b9b else (if page<40 then 0x186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60c8c18182e305860a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ea2fcc5f90bf117e02fbc5f70bed else 0x18f431e463c0c7718ec31d463a0c7318e431c06378c6e18d831ac6350c6918d0319c6330c6518c8318c6308c6018be317862e8c5c18b6316062b0c5518a8314c6290c5118a0313c6260c4b189431246240c47188c31146220c421882310061f8c3e187a30f061d8c3a187230dc61b0c35186830cc6190c31)) else (if page<42 then 0x197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46578cae195a32ac6550ca91950329c6530ca5194832886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b else (if page<43 then 0x1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67c8cf819ec33d467a0cf319e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce019be337866e8cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660cca199233206638cc6198a33106618cc0 else 0xd241a4634886908d201a3e347868e8d1c1a36346868c0d171a2c345468a0d131a2434446880d0e)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 21, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank83645]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<2773) : wantedMask i=outRhs i := by
  by_cases hh22 : i<1408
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
    · by_cases hh38 : i<2432
      · by_cases hh35 : i<2240
        · by_cases hh34 : i<2176
          · have h := outPg2112 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := outPg2176 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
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
      · by_cases hh41 : i<2624
        · by_cases hh39 : i<2496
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
        · by_cases hh42 : i<2688
          · have h := outPg2624 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases hh43 : i<2752
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := outPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<3365, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank83101) j)) : ∀ i<2773, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
