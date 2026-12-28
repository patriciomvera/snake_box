import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x1af143c031e0502318a018040200404318a0180411f1805032eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b0131cc201805057a041408011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,543) else (0x3801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0402022eea1b02d101e9020208070103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010132c70401dd3d6e0c092e0208071f0c0202a101a9163201071003130902318c7c043718082512080233847a1702080730070301b718082804037131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c1025050230ff01f00708063b582008043485120807110f060304872f8603b24028070603048631d0090e29018406053383224f132910042103050a00,499)) else (if page<3 then (0x2d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907032f8501eb440c0190031c0908200a033192743b18191f060236da0c44030336da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c300a170a0301c30419100403600197080c04320f070333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef100807290f0309050900,586) else (if page<4 then (0x33ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c14300c050900,600) else (0x338d03ca0f0a0e2906035b30fc02cd027c071f020f090430a403e10207070a071908035623018703045b34b8020634a83d01a2030501c01f0811040302eb30c202850e2a41030c091818080c030187029032d57a3a050434a83d6b030c091807052e01e232d56b0708170208190707240d0134a7110b1f1019081817390a0202bd32f2030e13171019081f101128230e0130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f090102a62efb01e01f120a2060410902319179261811082107022d01f931866f1c042c251c0902318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f050301b530a402df7218112007090902328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060201895b33c9021c601f0938090336da250335040301bb140c21040332a55940241b091803080232e14e01fc024201810301170102180c01039538040612030315080133b10b184f180741070231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e14050a00,633)))) else (if page<8 then (if page<6 then (0x31d802da062a240441070301b52d33d0040194050401e12d33f25a1c0906032d32bb14020268144c0102150707020f0f02028e33bc0408550f15010b070a0201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f0601318a1f0e124137060331865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f0719070202a72ed802d10e0b0a020c2f410a03318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f180503030c0903150719070232c62f08060201a008112b0901029031d048023b7a101127090232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca074907032f8502a318166a2807310724050b00,618) else (if page<7 then (0x38b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e01070204142007051c0b023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f0611110818220182090101e132f6040b0f23180712166c0b01018701e132f6106c0c0b610801019f2f8502cf026227105c0801123c05385b050102ba33bd14532450060133a31812025a18040849090136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060202a531e66e1c071144050800,566) else (0x32ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030132c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d101070393402010080601070800,374))) else (if page<9 then (0x318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f100f0504080700,615) else (if page<10 then (0x1e0100807040301bd01d60107120906033e090132d20180610f080c06021b02834e019207090f070333fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f78040201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330a402a301be0230050402a301c0012f0807060202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601338e610f070918190f190901318a0180370c14210602318a7b083d2018060204e12fda01bc241c030904101f030e20100e0235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f03070707050418080b00,544) else (0x3a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108071f0801594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f008070302130602379903041701020c070236fb1b0a17030408070a0900018001011010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100f077d0502400103200402020202040301201f020231e8470204300103610104100f0109040061480c0305073507420f0f41080d00,375))))) else (if page<16 then (if page<13 then (if page<12 then (0x1807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7300c02220a0600,448) else (0x3a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f00c030306380c0800,420)) else (if page<14 then (0x2a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a014001021001020220020108180201038131a2070e2a60111808010f110c01103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab300e0109180e0700,397) else (if page<15 then (0x180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090103812ebc1c02df331820070802070f090f2907100101bd12111f09050236cc4d031c0207050701018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb019619312801770901019f5a2eab02ca080e2b1007093f510c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f030204380601500a26262a050104872f8603a9096127060101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a10206905023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f030204180601328f200183030234ae03100f040230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea4009018008100700,570) else (0x5b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040231860553281817060232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f02047032d63737040334ab0104019d339007092005010397702f8502e06e0c101120090201f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee030704031807014337400917050136f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea030331d9023b03032eef03b337400402103002022f85048a020330b801c03f0355050320200202200103101010030101f82eac028a183d0b603f08062f34b80183180f090807080330b61801a83f0a0806090f09010180403f0a07110e110800,457)))) else (if page<19 then (if page<17 then (0x40020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c110400,522) else (if page<18 then (0x2d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404150300,448) else (0x2d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c050901400103200103020404170400,468))) else (if page<20 then (0x20010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b70723180502018040350a040401804f26030705130702081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e10180180300,468) else (if page<21 then (0x1c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101e333dd030718081107180a260b0201fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e133c190600,422) else (0x1f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe0102071823060201fc03091821050240200202042002010818020103da31d511501b01242a080233846b01020c10071f0a160a0131df403a20200606014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023285432d020f05023c04021b0400,422)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae010433a5018903100f1e06000180010102bb01f830f603040e0f02053604021b610e012d33ad01fc0c0344060433af01fc0c0f384c06031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc03030608301c0700,502) else (0x2e5901e232f002117a090711190b030b61020c10110118080332ac0180403f04043191552b400f30060401e231fe30556b030c09180f0a0b0335aa08380180040501c10e300505050301c03f0604040303db30b701a00e0a206029080432e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b570503702f85028b556b3f18070232d4018018071110200f080201c10e3005050e060235ad7c07122603070707090a0132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e3847040333dd2219100f09012608031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030535ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070101091b1d02010913080132ee10317f050c11070140010302100202080810030120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604781e0900,537)) else (if page<25 then (0x1b5328d01800f4011072039090131cc01ff120a204811070909025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f06040332e14c02850e0b601f05010b0a0203db30b201a01e221e060c0e1f0a0401f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e06032d01f92fd6026a740c061633111f0c050729100132e90180630c10090809270901019e2f85028b5543283f070201e232ae552b0f0818110f02022c0c02348a1b120b1708180908400a0331d702da063a1918060431d702e053081028060334b70b170818111807091817210c010180400b34031e060135ec10102638051c070135f760011e040735f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c1009031403060902713191552b400f060432ac018047083505030180403f0302041807013191552b400f3002080802018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0102d331e5223012261120080230e701a52024291320401f09080f110d020180403f030401c7041c18030e060232c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c0905032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b0306048931a2070e0327602003060a030180403f05040401807f020601c03f0302040503028a606045030810200800,656) else (if page<26 then (0x1b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e07022fd30282030e2a410f2120090334a908067211050501b70a020501c0013003045601a801180920070707050a0101c030080703022407000180010101f83197053d027b06016a0101432eac03b3030302e053370302328a010453082f030231e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea03032e2ed802df0b0a023b3808033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b01a90c0102a62fa601e01f120a206008020189338901a10d0a18080902051811270d022fd302850e0b1f440c1041090102860180600f10063b200800,452) else (0x380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c09012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918240900,359)))) else (if page<30 then (if page<28 then (0x31ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c12040132d7350e72040233b80e6e040e050132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050230d61001c02008040c0711015b0b023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780810270400,472) else (if page<29 then (0x4001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a4004020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b07490602029031d001856b030c2120080230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff102069280500,443) else (0x19d3390020432fa02080b040132857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285018008022c0500018001015b34b377030334e57202032f34bd026b10050234dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a050431d0172945040e01033d090110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f08012d33a901f807051c1718080130cb01f00f0504181611290900,438))) else (if page<31 then (0x3e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab02080b2c0500,413) else (if page<32 then (0x33b301866a0906031e070201f00f03021c05027131e60207029031d00185030702eb32c21303075b01e332c4116b03060531d001856b01020c06040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff030204040332f37c010e070218070235af7c0f090315060201b4019f020801e37031e52230122611080234b872081004047c1172080907090820090135ad7e0f0918011f07017131e66b0f0918060301f00f090315050301b433846e1c11031d070101f00f06220402702f8502bb255b2f181908011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f040201ff030607110f060201ff060a030401ff050407180811070102bd2f32fe050408010906121d0504181010100132f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e09012f86028a019f08191f29070202bc32f3116b0708020718180a025a2eac028b55018a2009070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a0802018041023c04032d33ab0801f10608210f0a090201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe012602081806024001030208082f0400,550) else (0x36da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f08012fa0018801a708380a0e07052ee902e73f110709071256090131de01f00708061a40070110023e03011004020202023c03011008020202060202040438030102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d2806032f8602e05b1f04031030020231f201d429020c0c24070231d802ca0f063b381720080234ac0c2905051748070335aa1030030534a217294821171007010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a033406022f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080201f831ce184f040333fb0104019d32e0020433c637300709050101800103400808030103db2fa002ef0a0e092007111020070c012fa002f40517090c54070234a217092048380a063109002d2e31d902d10e340e2851090101f00f03020438060130a3028b5535550502702f85028b557218310701338509104011070f112909015b33b301866a0708031e20300a00,546))))) else (if page<38 then (if page<35 then (if page<34 then (0x1c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e02050231a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b4b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a3503020505121908030a350307170b0e070332ee08080511191107090f0a470a0d01712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c0309191d020109320900,507) else (0x34b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a0601612601a61a1905020201070c040759090f017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe0111170811060235ab02116b0f040f110f070a0134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f050336d703041e1d050434a6116c061107091a08045934d202116b0708161a030201040d01067e7b06110703041c04030b01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063360800,536)) else (if page<36 then (0x8010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070234a20f0e23482106032d33a901ff03052f33ab018d720819060334a20f31480f050401990707010712060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8070f0210170a370a00,509) else (if page<37 then (0x33ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020032c502ec0e0b090f080a080a35ac1f1f050507070907120707110d0235af7c07030e050201f80703020c30060132fe20044d07142d070134c907050c070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705035b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06090101b630871c0382480304110f1d0103380d0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b01402060370400,519) else (0x5b31d902c91771030c2d080132df02ce0183030e2b0601404002023c040201702f8502e001aa0403018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d0208260620070101cd01fe01020c13070b1109015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060201fe011110031d03070102010132e102ca20081c0c1007110107071e0d032f33ff01840672031111080301fc03041d011f060201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180063a0500,520)))) else (if page<41 then (if page<39 then (0x2a4161019070208070306051c170a050426019a2619070201071009020301050a0e1b07070401fd16290502110960080134a2070e221917060233cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c060232ee152a18100851070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e101148060102e608080511190a0707090f0b0330a202d308030619030b0a470a0101ff030204083006013291552b0301018a21020101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e303d0400,506) else (if page<40 then (0x1010020202ca0709053a18290f20090135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c120818060134a70c066a04042ed802d906221907030e1809042f31bc02e70f063b0721010707210c02318b2a1008112818070201b533a97c018304045c32fc01857304052f34a3152d023c0707042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c070232fb02b00f060a3137180803018d7206120917060101ff05030911050201a00f02070a050234ad01800184010b100716080103880c11030d13060135af018912140c050101b430a402e07218050333d85101930418050233846e041f11050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204081060400800,532) else (0xc0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a0a020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a0601463e7b122a0901060b10160711270e0101ff03050c2405016a200202021e0202041c0202081820410400,407))) else (if page<42 then (0x2001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050133950140030201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c08402130050101f0080703040602060103021c0701124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c0408450400,359) else (if page<43 then (0x181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e030201cb2f8501bb01c00719100f090139024c0d0001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080120050133c8160a08711f060110010308021e030110010308041c03011010020231d101fb073509570603180802022eea01ce7c73222c02070233d4130186030334d001045b34ce1f0303348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081802021b02d101990303101002021001030808080301200103100206490400,382) else (0x101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06010f0c031d100f0505080230e21b018301dd03100f41013b4c0b00,432))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x1800103200802020206020204040851040001f00f030204180601222048030202e022422611050130a302e0720701100603120b1f180907110f090f090b020180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e01054102060233bc061103080e01050416100f0901390a0101f00e010918050101e01e010504084e070003b20102039a010202fd01804d0300,388) else (0x1c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f030231cf01e322380a260602602002021b02d1018903035b31dd01e0100f0a060431d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c510400,380)) else (if page<47 then (0x2d43328f0629110709070f0307070f09071001349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e10050102bd32f2110a1819070908110e180c0235c00a1808181020090f090a012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e01011010020135aa0838560a0c06011808550300,399) else (if page<48 then (0x34f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c020208081003016020020201cd30b201e01e0a050a080803021e020202d331e52a02083b0417025f0a0001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c02025d070032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c5a0700,416) else (0x2d2101ff120a410109082d0a0132a601ff120a1808091f11270a012a01b607090f05061f090f260b012d018834a5047720060102021c030101b531d702e0221907090720090235ab027b08040202060202040418030130a402d11e1b050408101f100a02020e0202040c02022f85028b55720403080810030134b87b020202cb1502040f06730303060a204904032a10081021080f0701048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f090102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d13600400,530)))) else (if page<52 then (if page<50 then (0x1e333dd01403113060133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003016c01d00b08090304020734330b0131d802d9060a31170830610900,370) else (if page<51 then (0x4b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022d35aa02032d35a8020334e57202032f34bd026b040308080803011002060301100402020202040301038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b20701206306010d6e08030234ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180650200,388) else (0x18001012f34b8780301018933e17303012e35a267030103dd2ed803914604010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a030232cd02b00e0a0707041e4009022d34ba40310402338101fc0608064f21070334fd0106050911033c021d0a0301f92f8502cb0309093b0710090633e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e122049050202202031040202df130f0811070907120f0a02052a0a39020408070101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e0301040802020206080301040c040301100103029032d56c0e02026d07003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e81b6b0300,430))) else (if page<53 then (0x35ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001011c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a3030a03181c040c34090134a301021211051e1b01230a01338701f80d124821060134a30e08120f12070721100a0101e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc730200,448) else (if page<54 then (0xa01b60a20030d050a08031612170307071007080401d12804030904030808031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0380601210501038215020101c0201807040201c0201e030301c038020401e01806011105013f0505071001091008011c110803052d34da1207070906031e190703060f0b070102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a111024070133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8027e027c0500,507) else (0x202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e0050631bc1b018301dd0310060530e31b018301dd030e060601c1030b020807060301e01008010641060201b728080a04045001a807210f11010e08037501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e1007035b02a52ed701b3019f1f06052ed7019a01b807183a06045b32af01b707231706043e0107060707090705030703021a040803020c0e021e1a070502840e1122040602d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e019060533050330e21b01833801a503100f29090430a201b101dc1d04040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05051b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a2010050a090101870a00,521))))) else (if page<60 then (if page<57 then (if page<56 then (0x28809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040301f931d709050b17091710090302d9082003050f06130f19050508060a201110060402e120020602e0030e020f1108070602ca03050e111a0907080601b2019b1311190b060709070a0302ca3f0502030710010609030185019f07180439060401d70a1a03040802a9092a190b04070302ca460307110303070331e80e0209060f021d080401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a0101c9040b18090f03010609013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102c9100f110807100f080207090f1907090f070302e2100f200907080703090102b30806015e05023e0102221ab60203221ab5200201870500,533) else (0x2fa010602ee0106100f12030633941702080406380707070404121e0307020509070301b718240507050201b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f020610090603060d0b041907090f070201c31a0a18040301c0200709010e0a01870800,476)) else (if page<58 then (0x2af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e01051307010708061b073006025b319702bc0c0c02020f080401ff0a0e0a07052b0702019f180c1428050207080622081117070202d108061230050301cd01db070707050301f107030410050201f10707050b050201c80718013905036001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a2013707170603070806030e2a10070301b00718310404019801a618022f050402c931020502fe07180b070e06041809020802bf0611020f0811070502d0090f11080709071201870a00,508) else (if page<59 then (0x31f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707110901321404030a04100701050304030e1f060301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c070202cb07111017110709160902318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b605090121172801870800,524) else (0x40020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705012002060301400103200402020202040301019710102026020189070002b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070264019b120a0917091f080201e1061206031d06035001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c02018071101880a00,488)))) else (if page<63 then (if page<61 then (0x1c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050202be1e190303028918070514050301e130be02e81108071f070107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205080403210406090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0102bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c0301103002022010020238081001890400,463) else (if page<62 then (0x43c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080103121e2d040401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020100f06018b0600,403) else (0x2008380301400102100102022002010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e030140080202020608018d0400,345))) else (if page<64 then (0x1f0030c091f1c060240010310041c030107140d0f0818060240010310080202071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050231f20197019b050e03080105020f0b06011c0f0301c020190602080601328302ec12020705060101b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c018f0400,456) else (if page<65 then (0x1e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006016a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b070120010310080202020602020404380301050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f030607341c01910800,361) else (0x400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401950200,400)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x1b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e410701349101031808020233d01f020302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f0622190710070101c01f1907030d060131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110401990c00,389) else (0x40838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202019b0400,390)) else (if page<69 then (0x18b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f06032704060306071808030204080902060e13170a07100701040708012805053e01c1060e03072007052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418050201e31c09080f210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200838019d0400,451) else (if page<70 then (0x801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003061801a00800,352) else (0x6f31e0400302083802026f329002033010020233ab0104019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001a50200,379)))) else (if page<74 then (if page<72 then (0x703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e01a90300,418) else (if page<73 then (0x1f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c1507190301ad0800,384) else (0x31d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c2001b00700,383))) else (if page<75 then (0x21e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e0220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f807070802102101b70900,481) else (if page<76 then (0x1e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e030201fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402030106040e031017050101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e3001bd0400,376) else (0x2ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c040801c50400,309))))) else (if page<83 then (if page<80 then (if page<78 then (0x101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be0107012001c90600,337) else (if page<79 then (0x1e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041801d10400,324) else (0xc01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020401db0400,324))) else (if page<81 then (0x284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04003381010132d3010132960101019d31e6020131d0010104b630de02011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021001e70400,317) else (if page<82 then (0x1eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c028d0200,278) else (0x1c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f002a90200,278)))) else (if page<86 then (if page<84 then (0x1940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c902cf0200,280) else (if page<85 then (0x1940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b0101019702f90200,278) else (0x6001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b0200019803990200,244))) else (if page<87 then (0x3c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016403c50200,216) else (if page<88 then (0x2b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014003e90200,230) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a30200,174)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5670 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5670, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5670,0x1b230ff06781f20eb06082dc14009f04b023810007d03880f807803b,20,0x19ec31706490cf912ec263c4a9895f17ee35347d0927a223a33189f9140e2a20545cb12961f⟩,
⟨5671,0x1b23d3709283fc1fc0cf03e41d609f04b02380c203b01800a4048021,30,0x62e0cf612e027f4335067827b4220c93496261a324b986970cc6242448b495713f2281c280c61894812a205894b0f86740c9e19444d392db⟩,
⟨1558,0x1b23ce803ac19209904381840a0030,64,0x115043d0448065427b4198c3330db40ecc1fb48d48d282c4e25243f701230e061fbcaa695f22bd85708ac7153b1e3438a46ec84b5206e06403ea85c30746162832606510c9e17181e305950ce818586750c312c3e3318909122d255c3d589f913fc281c280c4d38b3a002257f8b00051d1b7a424496d8b39⟩,
⟨2030,0x6d401d607103081400740300148080022005,17,0x2bd00dc0d8c3f0820100fa53c8a25947d28fe51ec0598768198c269c0308050⟩,
⟨2031,0x1f20f107583040e0061,3,0x4b9c6178d2e⟩,
⟨5671,0x67401d60c904c821c0c205001d00c0040011,62,0x7d695a01d0c3c6858b1327206e06401a98ad90b140af4037806d00dc0dcc3ed020100fa525ca25947d28fe51ec0580d270fde337c3f71621284658940520050198c3d58a07140d26a25854b09160d282a280c03080112bf0580084892db16721cf8381960f2c26585c30b12ae245a484859d09a7⟩,
⟨5672,0x37579d00cc83e41d60c904c821c0e206102800e8060020,50,0x43d92631ce638c094b88831d5a4b882fb93da195418484d0813812f8181c6a492e62bbe5630af415ed2ad654fca9f153c2a76280c0088dbd21224b6c59c873e0e0648b49090b3a134e2524b0796132c2e185895703a32c4e57f8b00109e⟩,
⟨5672,0x1babce803e41d60c904c821c0e206102800e8060020,34,0x2e805970b8616287148883096a3ae07249628213c14746de909125b62ce439f07032c1e584cb0b8616255c48b49090b3a134e3f841d196272bfc5800a4d9625⟩,
⟨5673,0xdebed434800eb03901c40c205001d00c0052005,21,0x7a318ac066036286b828ec1fcc3f08675029e1da009b8cc61406005003081230e7c269ca4094f6⟩,
⟨5672,0xdd5e7401d60c904c821c0e206102800e8060020,65,0x2e20ba023682c501ab15a051d88048c5615b2352430087a30f401e9c3cd078a0f701b1435c004e00a41fcc3f0867504aa19f03b30d262c4258a4b140cc6281c280c00a0b391a045848b0694150246004439f0703245a484859d09a71292583cb0996170c2c4ab81d196272bfc5800a339481293653d8a819625⟩,
⟨5674,0xdd5e9bb3a024a0ff06401f20eb0648264122087038018407e036,18,0x6ec85c31ba6176c4ff0d4d25c449e89ed08831120484891692ae134e3f843f792db⟩,
⟨5674,0xdd5e9bb3a024a0cc83e41d60c904c824410e07003080e0060020,17,0x126924f44f686a685f7116058a830392e62a6657a0af6953e2a7854ec4d392db⟩,
⟨5674,0x6eaf4dd9d012503e41d60c904c824410e07003080e0060020,24,0xb1a17402e1858a1c52220c25a8eb81c9258a884f1212245a4ab850189a72c0014746de909125b63f84a4d9625⟩,
⟨5675,0x1babd91668849419907c03ac1920a80500264122087038018406c020,47,0x24b43b58d261a2a3390670087d200828907398e091d5a190c7fa909d1c544f6844188902c2a280c96d8dbd19ec3408b09160d282a503839f07032c1e584cb0b92ae245a48484d394672c4a55aca9d95e82a7854ccac6153e⟩,
⟨5676,0x1babce807c03200f107583241820a0048822010e06101c00dc060020,12,0xba0181c2e192e81bb24900753900c20085030a0689a7⟩,
⟨1602,0x6eaf6459d012506641d60c905402641220870380184060020,50,0x704864227b41c5c0a48c52119a1c583b58d2623523390670162c2c565748ae0158c2a6654f866313f227f8585450180112c0036f484892db19ec3408b09160d282a50387f094812a065894b15073e0e064ab89169212134e583cb099617⟩,
⟨5675,0x1a6e12506601d60c9050026410e036,7,0x392c9ed08831120484891692ae⟩,
⟨5676,0x6eac1f00eb06081e00e006101c00dc060020,14,0x4580d4d0c0e4ba49740c2f19c03498a0716152c245834a0a89a7⟩,
⟨5677,0x1babce803ac1920b704c824410e0700308140060020,47,0x170c2f38dec0c6a23ac8021041177831486c90e491c961c5c66313f22c2a280c6de8cf61a045848b069415281c537438b162c2c541cf896d9503134e1c0c957122d242458ac3210b3a1fc2583cb0996170c2c2ce4a409625⟩,
⟨5672,0x6eaf3a00eb064826410e06102800e8060020,36,0xb1a17402c505c3096a38e084e93da24d258b4b1586422c50526cb128a030a3a424496d8b390e7c1c0cb0796132c2e1858957122d24242ce84d38fe10746589caff1600⟩,
⟨96,0xda869001d608003e81c40a003a01c00c0052005,8,0x28fa0180a7914f129e01c7c0308768⟩,
⟨1823,0x6c884940fd07c83ac1920a80500264122087,31,0x42d89df13c0217c4f689330e2924d24b7c9d28eb81c9837a4aee95d51d7e5518aa015e92bce57b0a1892e6213c4ab89fe140f26a236f484892db⟩,
⟨5677,0x4ce07903881a809e04101f00f4074030014809003e00a,10,0x19e06ac06b61f2015e867b0f3426044481269⟩,
⟨335,0x1b50d2005041d60710308140052005,7,0x53ca79947d28ea5260a4b9495⟩,
⟨5677,0xd6467404ce1990a003f41d60e806482f01700a0048822010e079038818407c03a01800a4040018,30,0xb1685bc162c12d070b0db421e806402c505970c0233189f9140e2c1a505450180612c00048c008873e134e5534a9d95e82a785630a9f1269⟩,
⟨5677,0x6f5b6459d012506642800fd0758324150099048821c0f207103080e8060020,46,0x95a0fa01bb24bb02e18d4c0ba022c04d0962d1c5449a444813da235230f8ae015e82a9a54f8a9e153b27e44ff0a0709a70a3a36f48488cf71a045848b0694150e06583cb099617255c48b49090cea257c4b6c38f8fe1⟩,
⟨309,0x6d43645a40075836419209904001e40e205001b80c0052005,5,0xbd4026a42685de1415⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨309,0x67401d60c904c821c0e206102800e8060020,50,0x2e805970b86162871484b51d7004d4b15962d029e349c38f8d4800c058a4b0a8a03002214746de909125b62ce467b8d020e7c1c0c91692121674269c4a4960f2c26585c30b12ae1fc20e8cb1395fe2c005884a1196282c245834a0a940e⟩,
⟨335,0x3753b50ce8099c4520f107583241820a0048822010e07903080c0052020,33,0x8f21a9824b00a48c7c18c617bc30305d00b864ba49740dd924803a9cae9153327e44ff0a06140d2c2a5848b0694151406004439f09a7200840303b58890⟩,
⟨309,0x33a00eb064826410e06102800e8060020,54,0x300949a0ba01670a8105bc0b14233484d0dea1c9254f8aa8014f24d222403b593da1a4e31003f7900419be04d4b1094232c503f841d19627281c585450192db167257f8b000dbd19ee3408b09160d282a1cf8381960f2c26585c30b12ae245a484859d09a7⟩,
⟨1519,0x1babd3767404940eb064826410e06101d80e0060020,23,0x4b20af6913025c854ec2e18d4d2c5617544aa09a10bf0180030087da29365894a06940f1406269c96d8951⟩,
⟨5671,0x1ac8cd103ac19209904381a00c205001d80c0040011,39,0x2b38acb132621f854f056c858a2c5601bc036832e0bf00804a4b944b28fa51fc84300aa01620140a0613512c1a505450192db1672048c008873e0e06583cb0992ae245a484859d09a7⟩,
⟨5672,0xd9103f81f80eb03881a00c205001f00ec06c0300148090040006,28,0x35232483f08675129853cca3e950b2a2251d46a60d482930525ca4b1495293618045018cf71a045848b0694150e7c269c3e18951⟩,
⟨5672,0xda86c883fc0fc07c83ac182071030814007603601800a4040005,33,0x6c50fc219d463194f62902055c69f8d4c10a02550b14127a1106484891692ae27e44ff0b0a801419ee3408b09160d282a583cb09961702461cf84d38768⟩,
⟨5672,0xda86c883fc0f90758324140099048821c0e206102800ec060020,27,0x4d8a3e8d48292e526c2fc16280e3e280c4d3801125b62ce467b8d022c245834a0a87680e06583cb099617255c48b49090b3a⟩,
⟨5677,0x1b2212506641f00eb0740324140099048821c0c2036,47,0x38c475010c825ec31349e0113025864b209d0887d1ce637885120a251d0836d07568e092016427471513da11062240909122d255c4fc89fe140d281e269c96d8dbd2c1e584cb0b953d2ad65504aea95ed2a7654ccac6153e⟩,
⟨5672,0x6eab6441990758324140099048821c0e206102800ec060020,45,0x41f18f8014863182550e3251f4a4b884a114a17e0b1691a91a4e58a0ae015ed2a7c54ec9f913fc2c2a280c59c812300221cf84d3895119d41da0b1094232c245834a0a940e0e06583cb099617255c48b49090b3a⟩,
⟨5672,0x33a00eb064826410e0710308140060020,49,0xc78083e318c02907f30cf00954a79947d2930525c42508a50bf058acb140fe10746589c3b413f227f8585450195fe2c00048c00889512c42508c2f781350e7c1c0c957122d24242ce84d3960f2c26585c30b0b392c245834a0a940e⟩,
⟨309,0x19d007583241320870308140060020,49,0x8cd1d7053fca9f0e2a292e053c93488900c004f6862010041fc20e8cb13876b1a4e1fbc66f96282c42508c2f78135281c585450192db167257f8b000dbd19ee3408b09160d282a1cf8381960f2c26585c30b12ae245a484859d09a7⟩,
⟨3134,0x1babd9107f033c0eb064828013e099047021c0e2061028013406c030,26,0x57887fe1a92335061f0dd8223a4f684418890242448b4957160d282a280c4d38dbd21224b6c59c960f2c26585ca7b1625⟩,
⟨312,0x6eaf645a40cd1088443a0f907583601920bc050026412c094048821c0e2061028013406e030,38,0x4841255252c408068909fc19542bc45f081381a921c7cb069415140600446de873e0e06583cb099617255c48b44d395e02be43c687ab109125b62ce48b3921216744fc8a881625⟩,
⟨312,0x3757b22cd1088443a0f007583601920bc050027c132094048821c0e20610280134074030,53,0x2c20f401f2062d07f30fc22c580c387661c2c34988d481380cf030f8b10962929ec5204b128cc627e44ff0a070a03134e018468116122c1a50540918703245a484859d00111c523764ac715c22bd83c687ab109125b62ce4aa689492c1e584cb0b92ae⟩,
⟨1620,0x6c8b3a024a07e83ac1920a804c821c0c2021,38,0x6da0654235243d061f871f27e44ff087a8e292a765638ae115ec1e3440dc7ab0ea72a6654f825a819000221474848858a0b2a36f433a0dd90b8617181d183c6134e57f8b0012db⟩,
⟨312,0x36459a211088741f80f007583601920bc050027c132094048821c0e20610280134074030,25,0xd4800c058a4b10942302705038501801119ee3408b09160d282a1cf8381922d24242ce84d389492c1e584cb0b92ae⟩,
⟨3135,0x6c884941e80cc83ac1920a8050027c13209104381c00c2036,27,0x58b48d489fe189e374c6ec111d27b4220c4481212245a4ab89f913fc134e583cb0996172a9a54ec75395332a7c36f46ec92db⟩,
⟨1654,0x1babda86c8b3a00f907583241820b704c821c0fa06101b80c0052021,54,0xc30c63195419d87ed0d4d17ee19b4628927a1bb016f088e890b27e44ff0b0a96121406048c32895f21e3440dc7ab154d2a762b6475115332a7c12d40c800110a3a42442c505950ce837642e185c607460f184d395fe2c0036f4b0694152c2e5204a8b9625⟩,
⟨1654,0x6c8b3a024a07c83ac19209904381f40e006101b80c0052021,35,0x27f89710dd327b449a433b0cdf19c83a9ca99953e096a0640008851d212216282ca8dbd0ce837642e185c607460f184d395fe2c004b6c67b0d022c245834a0a940e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1654,0xd9167404940eb06482a01320870380184060021,59,0x318c0c307180ed6349833b0c3f2a0652046a4962519c8338066f93f227f858545018cf61a045848a0707032c1e584c957122d2424570878d10371eac3a9c56c8ea22a6654f825a81900022147484892db0b14165433a0dd90b8617181d183c6134e57f8b000dbd2c1a5054b0b8654⟩,
⟨3134,0x1babd9166883f81f80cf03f01d60d8064828013e099048821c0e20610280134076030,39,0x4bac94b8d4d190c34484af8caa13f82f683f98af117c219e0a8814f62902352461f16252c1a505450189a71b7a424496d8b3902461c0cb0796132c2e4ab89169212167400447148dd9⟩,
⟨3206,0x88443a1f808003e41b80d806a83241780b805b829014009904b025011c087,11,0x6c8978919e204e40809cf128d1c3800500088dbd⟩,
⟨3206,0x1b22ce809283320eb06c03241780a80500264128091043818406c01e,41,0x162d235232189c68c4f225631346ec05bc223a4f684418890245a4ab89fe16122c1a5054b0796132c2e38a4ae115e01e343d58848954d2a76459ca9e121227e43a9ca99953e1b7a37642e192db⟩,
⟨2217,0xdd488743fc0fc07c83ac1920b7050027c13a096047022010e07103401840a004d01f00dc060029,21,0x148029ea19d43f986ca115235d85fb8c5124f4376088e890b14064b6c59c812300221cf84d3954d⟩,
⟨2217,0x19d007c83ac19209904381840a0030,77,0x5ba096828909cf0dd31bac408c9ed119124aa49a445493fc19ee34083288e292a7e57c8aac916727e41da0b109423187c04e0753953c0ca82b6475115332a7c37646de954d2a7657b0af00f1a1eac170cb09160d282a5038381960f2c26585c957122d242419d864304b50a3a424481b90f525b606402c5059500220e8c1e315fe2c0017184d38674026a185859c8b3a⟩,
⟨4058,0x1bd7da86c841cc0e404001e40e204d01b80c0052005,3,0x318c38d0187⟩,
⟨309,0xce803ac19209904381840a0030,70,0xa7a94800fe604d85788d481fb4349c4548c860ed05884a118c3e027019d832a0ad91d443a9ca99954d2bd85780a9f153c2a763c6825a8dd9206e43d40c805c3074616282e303c60b2a19d009a87032c1e33dcb098d022c2e1858909122d255c3d589f913fc281c5854b09160d282a280c4d38b3a002257f8b00051d1b7a424496d8b39⟩,
⟨310,0xeb0540184062011,11,0x584cb0796170e0630c41ec03ec242448b495709a7⟩,
⟨312,0xce809283320eb06482a0132087038818406c031,53,0x54f1a9a346419b05e0226a34b82e18ff512b437641b98e091ba642749ed07af1120280c325081a25b625283dc86d70f261ef4b0b961328dc5894b0895e82a78563058b8d882a6654f86de8fe110760e8c09b15fe2c00583c381872a134e4ab89169212⟩,
⟨1359,0x69bc3200c9058028012208e044021c10007d03081780a0020,9,0xaeb15b418e87518dd32c1e5374b129611⟩,
⟨1359,0x34df9d00c803241600a004f024411008704001f40c205001f00ec06e020,19,0x15505c28b8716c00cd819d895a06e6153c2f005c32c2651b8a8816252c222c5c6c4160f⟩,
⟨1359,0x33a019907c83ac19209904381c40c2050,46,0x9ed12691ba658986ec8e290a9e34646970a031b7a20ec40b064a10344b6c7f083a3026c57f8b00094a0f721b5c3c987bd2c2e584cb0787030e54269c957122d24245534af6953b2bd054f0a99953e027004d459c8b3a⟩,
⟨312,0x19d00cc83ac19209904381c40c2050,49,0x63015b42ea07048d86118c233465011a91a50153c09c0b171b105700ac615332a7c4fc89fe0a031b7a20ec32512db16723f841d181362bfc580067516222c20585cb09960f29ba540cb1296110e061ca809a89a7255c48b49090b3a⟩,
⟨1359,0xd4ee74049419808f03e41940c9058026412208703080f8076020,25,0x4560a78178058305c3271c4f687180e291c5612742c512691d7012d47280e4c213c580028e8dbd21224b6c7f09613⟩,
⟨1558,0x33fe24a0cc032415c0a004c821c06c02e,4,0x1c964f683d78890⟩,
⟨312,0xce803ac19209904381c40c2050,52,0x16cc40e47158b791d603ae046308da119a18586500d280a9e04e0a81946e2c2e2528b1116252c261ee4b0816112c1e1b5c38187bd0f261ca8909122d255c4fc89fe1351140636f4848883b0c94206896d8b39134e3f841d18136026a2ce8aff1600⟩,
⟨1359,0x19d012506641f20eb06482c0150099048821c0e006101f00f0076036,42,0x6890974215a257c2ea0d4d17c24b882e191351c544f6861f88831120484891692ae1406269cb000dbd2c1e584cb0b95c02a7c577ca9f909e1a921c7c7f08c312a20589466f87ef25b65848b069415⟩,
⟨1620,0x3645ac7ce8047813c091047821c0c205401f00ec06e020,4,0x16be0cec4ad0373⟩,
⟨2217,0x33a01900b004781d60c904f026410e07d03081500a0037,37,0xaeb15b218e87518dd30ca8179c2e196122c1a50545018dbd1076192840d12db16723f841d181362bfc58004a4872d0e0648b49090b3a134e04d4b0796132c2e30c409c12ae⟩,
⟨2217,0x19d00cc83e41d60c904c821c0c2050,55,0x2d7c31c06311ba62f846ec8e2911520480425054f29ba51b8b128d4919be1c7c3f796122c1a50545018dbd10762058325081a10144b6c59c8fe1074604d8aff1600024600444a4872d0e0648b49090b3a134e04d4b0796132c2e30c409c12ae2bda54eca99953e⟩,
⟨3134,0x1b2212506641f00eb06482a0140099048821c0c2036,6,0x7fa93da2c5a224096d953e⟩,
⟨3135,0x11483e01d60e106483041600a80500264122087,5,0xe091fea4274a99958c⟩,
⟨3206,0x37af9d00cc83ac19209e04c821c0c2050,53,0xd260c7e33807528ea70ca819f831a94dd28dc5038b0a96122c1a505450188160c9420684050123002254cc4250c3e12921cb4381922d2424269cb079613255c30fc454953e25b62ce42f385c3107636f4b0b8c3102703f841d18136026a2ce8aff1600⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2204,0x6f583e00f807583241820b004881c00c203e01e00ec06e029,26,0x44e0d4c10784ba4974076b24804030b108d2719be508cb12940e2818503465d1615198c33dc6810c312c245834a0a884a⟩,
⟨2108,0xce806641d60c904c821c0c2050,64,0x107818d4693113817ee338087a8fa11d4e37e88910dd9190c537444e0e2a24d24f6861f884a187c22a4abd95d22a665534a9f953e2a76503865d16152c245834a0a8cc6140636f4848883b102c192840d12db16723f841d181362bfc58004a4872d0e0648b49090b3a134e04d4b0796132c2e30c409c12ae⟩,
⟨2217,0x67403300f907583241820b004c824410e07003080f8076020,24,0x8ac14f02f3946e0b865894714849d0b14337c75c04b50fde4278b09160d282a580028e8dbd21223f84b0b8c31⟩,
⟨3134,0x364424a0cc03e01d60e106482c01500a004c824410e061,13,0x11a91dd25708ac70e301be63ae08058c40213a4fc89fe0dbd⟩,
⟨3206,0x1b210b083e010006a02c00f007003701900a4028005,6,0x69380c82c4a536ca6b94dd⟩,
⟨309,0x67401d60c904c821c0c2050,53,0xe9f1bf437642e185e70c6a32182280bbc1b2439246f5126927b430f8454884a2c5620f04a4872d0e06583cb099617186204e07f083a3026c202840d064a102c20ec09a8dbd198c484891692ae2c2a5848b0694151406269c59d001125b62ce4aff1600⟩,
⟨312,0x69b81d607103081400740300148080022005,15,0x508cb1096250fdc02906631212245a4ab8a0716122c1a505450189a7⟩,
⟨1511,0xd9183e01d60710308140060019,3,0x14383f68d28⟩,
⟨2030,0x1baa07c03ac0d2029,9,0x76b2c42349ca11940e2c2a5848b069415⟩,
⟨2108,0x1b23cff89282000f907583600c205901c00c005c020,25,0xd1224f025d06a68d1712aa25503d78bad0c0217e0300095112941ee491692ae1406269c96d8d2e29365440b12961f⟩,
⟨3206,0x1b23cd109281f20eb05402600e20610280080022005,37,0xcf613fa317096e875c19542eb812e813f01d21b5c41e007600dc0d7c0b58222040201f4a40945a289a023cb12961f198c48489f9140e14064b6c27489a701a4013c2608136⟩,
⟨5670,0x1bd7d37674334824a05d02b815809804802000e4071035014008203001700a4040005,17,0xc5628ec1d700d4825d025e00c009f80422902005002783a32bfc1304b000123⟩,
⟨3206,0x67404940f907582a013009003881840a0005,50,0x2ea81a20c0217e0a4b944e00680884a3e947b04c602a83b4162128465894b1309510f86048c09c07032c1e584c6811617190c33a86631212245a4ab8a07160128225848b0694151406005026d04e9134e034802784c1026c0e8caff1600⟩,
⟨1015,0x33a024a07c83ac15009804801840a0005,46,0x6a489fa25ba31c45d68caa18a40f0c05980fa0e065440a4d94812c1e58945de0cf62c26337c1fb8d022c2e1fbc6188c86198c484891692ae27e45038b0a96122c1a505450192db09b413a426089a7026c0e8caff1600⟩,
⟨3206,0x33a024a07582a013009003881840a0005,34,0xb1287ee2c4c09743e180eb024604e0381960f2c263408b0b85e7198c484891692ae2c025044b0a96122c1a505450189a709b4013c2608136074657f8b0003f7⟩,
⟨1015,0x19d012503ac15009804801840a0005,38,0x6700d26185c14381e18042293658943f7025d01d6048c381960f2c26585c6188c8607ee04d802783a3242448b4957140e2c2a5848b06941514064b6caff04da09d21304b0009a7⟩,
⟨3206,0x1babd2166882000f9075830416e0a803881840a003e01c00c0050020,22,0x3e687b90fc2345836b8caa12f81e6830206011406269c697149b29ec5894b09960f0e064ab89169212⟩,
⟨5670,0x37579d012503e41d60e106c034019a0b70580280122088043813008203f,11,0x2b0487e0f7b1b04170c2ed8d4d226a4ab897112db⟩,
⟨5671,0x37afa9dcd103ac1d00e106c03341920a0048821c0fa07101e00c005a024,10,0x2c510fc00e80c9017c87a728184d44008900b⟩,
⟨5672,0xdd5e7402000fa07c83a01c20d805b810407e02f,8,0x258a44c094285c31a9a17203e209a1⟩,
⟨2024,0x6c8f4859d007c83ac1d00c9050021c0e206102800d8060028,38,0xb1381240d9c58a0b130ada0fd0352496e940f1b7005aca2d16252c1e1c0c957122d2424402c1fb801112f4321897113da11201b80b0f84e909b4130409a960016744b6c59c89a7⟩,
⟨2024,0x3647a42ce803e41d60c9050021c0e206102800d8060028,42,0x6488d16084a1e9c09206d70f721f143f987e119541fa064312e227b41b804480cc627e4503850192db1672136827489a701a4130409a9600002234b8a7b16252c3e584cb078703255c48b49090b3a⟩,
⟨5670,0x3757a42cd103e41d60e106c030415009803881840a003e01b80c0050020,30,0x68a86a225be1ae0aee87b90fc257a436b8caa21ee1e6842986040c0e18043eb9212245a280c27484c1134e5238a4d94f62c4a4b884858c51⟩,
⟨5670,0x3647a42ce803e41d60e1064828010e0710308140060028,46,0x17c87a7065c346474c15e82a6a57b8af9012425901b5c6ec91300f72170c6a687c00ba022c04bd09a12c4c4b888059212245a5034a0792db09b413046dc03f716722ce8697016b28b45894b0f96000022269c09a87e8⟩,
⟨3206,0xdd5e90b3440f9075830416e0a803881840a003e01c00c0050020,4,0x25d4321830389a7⟩,
⟨2024,0x1b23d2167401f20eb064828010e0710308140060028,40,0x1f404a34aee95521bb238b094295ee2bde57c82e18d4d0bf418482e808b012f42684643126927b458983f4140e09b413a426083f716744a7896d8b3902d65168b12961f2c0000444d38135⟩,
⟨2108,0x364624a07c83ac1b00a803080ec060028010006402800a,27,0x344893c042d1a9a0adc42809540f5e20f097106010dae17e030009510f861e64909122d14064b6c27489a728b4526cb12961f⟩,
⟨3206,0x37af9d01250284130091,5,0x89027b40e547f9840a⟩,
⟨2024,0x6c8f3a00f9075832410e0710308140060028,20,0x12941fa041e12ae00c2136806904c102d65168b0009a7190c5894b0f83f700222ce809a8b39⟩,
⟨2024,0x36479d007c83ac19208703881840a0030,34,0x67b09fd18b84b743ae0caa175c095409f80e900840a0809187e802d65204a2d16252c3e33187ab13f2281c280c030801125b62ce426d04e9098204d4b0009a7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨319,0xdd5e7404940f907582600e407103080c0052005,32,0x35251d824486b718ac1810971075c19544f6812a8248006804fc074804229025168b128cc61406005096d84da09d2269c09182821eac01842609600⟩,
⟨96,0x6ea76a1a6ece809281f20eb06d02a013008003881bc0a004101d00c0040005,50,0x81e91292048170c2c5125a22d608a402f95e72bd8220ca1892ea25cc4af86a60d181a9033300300949198c4fc80690d2e253c4b6c13196122c1a505467514810fe653c8a3e8255024613a41410f5600c21304b0007680e064ab89169212⟩,
⟨96,0x19d007c83ac19208703881840a0030,54,0x2ea81a20c0217e04a880600fc22f50a79149716b2513801a0272044251f4a3d826304aa1da0b109423027e0a0809187032c1e33dcb098d022c2e1fa06751212245a4ab87ab140e2c245834a0a8a03167400500308b3909b413a44d380d2098204d4b000011⟩,
⟨96,0xce803e41d60c904381840a0030,51,0x352496e89fa195431c45d7025518a403a4141012301f404540b587032a205204a2d160f2c4a33d8b098cdf1a04585c3f78c3100c03318909122d255c3d589f9140e2c2a5848b06941514062ce8030801125b62ce426d04e9098204d4b0009a7⟩,
⟨319,0x66881f00eb05401c40c20500180080032005,25,0x16211a4c1da03b3025501d60a0809187032c1e584cb0b85e7242448b49570f56281c5854b09160d282a018427489a7⟩,
⟨96,0x67401d60c904381840a0030,40,0x19c030b869313da0a1c03a402116250fdc0954075828202461c0cb0796132c2e30c409f8060242448b49570f56281c5854b09160d282a2ce8030801125b62ce426d04e9098204d4b0009a7⟩,
⟨319,0x1b52d64899849417e0be03ac0fe07d0388184076031,18,0x5c28b6012e82f305ef8b96131e2648409095f27e44ff0501881610344b6c4d39617⟩,
⟨2024,0x1babda96a773ff9d012503e41d60d80648280122087038818406c031,41,0x98e165234545f70b1725be44e06c415dd2af854d495f15e92bd8352468c813f1a9a4b8889a93da0f5e22405018db810762068697129e25b625283dc922d0f7a269c95716172c265440a8b9625⟩,
⟨2108,0x1a6fce809282000eb070832414009104381f40e206101d80dc062019,35,0x57b4a9812c81ba644c08908dd90b8613346328d4d019c04fca06940f09d20348008883b102c206896d89a72c26583cb111610291c5440a8b96252c2221284858c51⟩,
⟨3276,0xd64e74023c11804c024411e0870308104076037,7,0x14200ac095a1bb200442609600⟩,
⟨2108,0x1a6fce809281f20eb0708324140091047021c0e206101d80dc062019,12,0x2bd03464a98883c1ba64b8896d883b1a5c585cb09960f⟩,
⟨2024,0xce803e41d60c904381c40c2050,52,0x16c02e0007700c70c6814203118d4d226a49a49ed083c19981fa00b58c8629ba51b8a2d094a2c445894b0987b92c205844b0786d70e061ef43c9872a242448b49570a0309b413a406904c12c000fdc09a8011167420ec40b081a00c04b6c59c89a7⟩,
⟨2108,0x4940f907583601920b0050024411c08703801840b605901f00f0076036,44,0x18f025d06290bda1a92324897309902bd025704a915311a9a2ec06e99135175c4f684418890198c484891692ae27e4585450189a719ec3408a07160f2c26585c61895102a2e589466f87ef25b65848b069415⟩,
⟨5670,0x3e41d60e106483041600a004e824411c08703a81c00c203e01b80c8052008,31,0x31f46770c522bd00978a98890b1ba64b886288cc627e45030a078d2e19c0585467b0d0218625038a40948e2c4a337c3f796122c1a50540918011⟩,
⟨1015,0x67401f20eb064821c0c2050,59,0x336493486230c444f68b13058a083610b4425083c12b42d7c4a4850109fc0a083968123022a05ac3818c8628dc5168b0796252c26337cb0b87ef18621fa06971212245a4ab87ab16122c1a5054501806109b413a406904c12c000fdc09a8011167420ec40b081a00c04b6c59c89a7⟩,
⟨2024,0x24a07c03ac1500710308140062019,38,0x4f7127625c64af83d78d4d1052352446005050a0627a8650050e1a50540ca6e96172c445894b0996102c22583c36b87030f7a1e4c3950cc6242448b495713f227f8280c4d392db⟩,
⟨2108,0xdd5e7404940f807582600e006102800c4052005,40,0x1a9218889740c2e103c33806930b5f0a1c09c8110811528b45894a0716152c245834a0a8a0309b413a4069083b102c206896d82821eac0184260960012921cb44d3960f2c26585c61892ae⟩,
⟨96,0x33a00eb064821c0c2050,41,0xba204c254044f39458007c14383f70d27107803ac14101230e06583cb09961718621fa01fb806009d2136826081352c003318909122d255c3d58b0a96122c1a505450189a7167401840088b39⟩,
⟨96,0xeb064821c0c2050,74,0x7bd84a70cdc2b3830b15982a8019d0af515ec0b2e18049b19361264c4b8c428084a10a410b44a8894a15b41de43c48c780fe01fa42128c5c00a6014836286b804aa1fcc3f086750e541d9c61894f629365204b0b96252c261cf809196102c22583c38394122c0e018096d8b3900223318909122d255c4fc89fe140e2818503c9a896012822280c4d38b3a⟩,
⟨309,0xce887f83f80f907583041000710340140060029,28,0x3dc00004439269059e49e8975894a18ca353409186960ffa1fc03f8867a1a324b986970cc6255c5034a0796112c2e584cb079412⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨96,0x7583240c2050,52,0x7440f0877b06661d8a42449ed0bbc097e1f6439007ed0bce34a009a92db0fb01f843950767186253d8a4d96172c4a584c39f16112c1e1c1ca0916002c4457f8a9d95f12bd65040afe8d581ab835780300b3a1eac4fc89fe15ff2c02504450189a7⟩,
⟨494,0x67403301900a004701f20d00648304132091047022010e07d0308104060005,15,0xba02d4032e08a0162874c0e190c8a12d40b5109e0a3a580094f097c⟩,
⟨962,0x1a6fce809281f20eb06481c40c2030,45,0x2e80b500cb82c50e981d44034826d0c86098207b84be0d192bd054d4aa0149b28ce5670ad00ddb2c2e58945a58ada162e584cb08960f134e2d580090d5e2bfa2c7457103a01eac0e8c20280602bfc580096d8d2e⟩,
⟨1015,0xce809281f20c9054826412208a,8,0x1b883f8484f0d5e2bfa57f8b0011d4⟩,
⟨1511,0x37579d012503e41d60c905481c40c2030,30,0x309097a27b457bc3038dc51cfa4b74643016b28b458945ab00121abc57f47fd12db23a8136827484c107ee0e8c20280602bfc3d58b0009a7⟩,
⟨1511,0x19d012503e41d60c905481c40c2030,34,0x93491521cd62d2073e8f252a6a5674ad00fad1bb63a1858b16172c3e179c8ea0ffa281a4d44b06941516ac3578afe8f5616322c741d1840500c057f8b0012db⟩,
⟨1558,0x3757b7ed91e9001d607d03881a00c205c01c00c004e020,20,0xf4e1e2840207b80d8a1adc62e060712e025f06a58cc6242448b49f90a03134e53d8a881625⟩,
⟨1558,0xdd5edfb647a40cd109281f20eb07082640e20680308144070030013808002800c,11,0xba02ce058a2102352430b0b42134e4b6ca339625⟩,
⟨1558,0x6eaf6fdb23d2066884940f907582640e206102880c0052020,31,0x1e683c506010f701b00356126911204f6830b004e00a4095409607672c44484891693f227f8280c39f09a702460048afe95fe1eac5204a4d9625⟩,
⟨1658,0xdebec8f3a00f9075833c1920c104c81c40c2030,29,0xd1903dc57a0a9a95402b3856807d68ddb1d0c50349a889a716ac00486af15fd16322c741d00f560746101403015fe2c0034b8a33949b⟩,
⟨1519,0xdd5ec8f3a024a07c83ac1920990388184060020,27,0x252430b05ef1abc57f4aff16001eac1cf838185e7255c48b490903c2134e33d86820b160cf4589496d8b1d00c05834a0a940e⟩,
⟨1519,0x6eaf6479d012503e41d60c904c81c40c2030,34,0x74c15331bb23deca9f05c30b1419142e305950bde2ae433d160d282a269c5ab0d5e2bfa2c7457103a01eac4a7896d949b2c4a42787f083a3080a0180aff1600⟩,
⟨494,0x37579d012503e41d60c904c81c40c2030,36,0x3dc54d4aa015a01f5a376c7430d49162c1c7cb0b85ef1fc250349a8960d282a269c5ab00121abc57f458c8b1d07403d581d1840500c057f8b0012db0bce519ca4d9625⟩,
⟨494,0x1babce809281f20eb06481c40c2030,21,0xb3f27b403a807484da098207b8a2d162500c00048afe95fe2c003d5838185e7255c48b490903c2⟩,
⟨1519,0x1b22ce809284621f80fb07803900f9075834019e0cd0648264082010,31,0x4dc88a093da24cc3e4c934929a144a4e9474c0ee21c923c7478a8ebf1fc242789fe03a0253c4b6c7430ddb07463578afe95fe2c003d58aa01535⟩,
⟨494,0xce809281f20eb06481c40c2030,68,0x6c4f684be0b3f1a9003a8a40826304aa0a0826d04c10bde4b98adb95e82bba575cac5959b2b385674ad00fad1bb63a183b40ad9162c5884b0b961c2846587c0f701230e7c1c0c2f383c2242448b4957140e281a4d44b0a96122c1a505450189a716ac0b500090d5e2bfa3d586750ae216322c741d1840500c057f8b0012db⟩,
⟨962,0x1b2307c03ac1920c1054028012208804381c40c2028,31,0x2ef04f70b471446289051291a91b1056fcac5953519405674ad0162216962c5cb08160f0e06484891692ae27e44ff050189a719d42c740300d28⟩,
⟨1511,0xdd5ed4b647a6e07583841920c105802a414009904381e40e2061,20,0x11062318497909d167e3144909122d255c5030a078a0300c0540cb128932134e32809f913fc⟩,
⟨1511,0x3757b23d64e6884940eb06482a414009903c81c40c2020,52,0xb140ba87bd832e1572112474d8d88125c54c85b00b791b3038f846d08c624d222409ed05e71940588867b0d0427e44ff0a07160d282a280c58e8ae20740519ca8196251264269cb078b4b2b4037c05ab0ffa25b60e8c20280601abc57f4aff0f56⟩,
⟨1519,0x6eaf6479d012503ac1920a904c81e40e2061,27,0x2c306ed8e86162c179cad006531be03fe8a0693512c1a50544d38b561abc57f47ab0b1d21224b6c7f083a3080a0180aff1600⟩,
⟨1658,0x1b52d9189281d60790308144060029,6,0x9ed0b3f0e401c7050189a7⟩,
⟨962,0x3757b23ce809281d60c904c81c40c2030,28,0x125833e467c0cf62c4419e83b303c20bde24c8694140e1406269c6af15fd07403d5896d81ee2a0658947f083a3080a0180aff1600⟩,
⟨962,0x1babce809281d60c904c81c40c2030,61,0x102e0b74386884d05d01c2c165c8d487030b1428907fd08981d442d20b1595bf2b165548a9a95402b3a56807d68ddb1d0c583c56c8b162c26585c1e10fe1242448b495713f227f850349a8960d282a269c5ab0d5e2bfa33a85710b19163a0e807ab03a3080a0180aff160025b607b8a4d9625⟩,
⟨1519,0x6eaf6479a212503e01d60980388184060020,37,0x9a113dc180497193da1302352444809220a322318650162205de33d802709e4007c143869413f227f8503850192db28b4526ca81962509d2269c06904c1002457f4aff0f56⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨962,0xdd5e7404940eb06481c40c2030,59,0x2eb807500e805d0167038187d70b140cb87fd0ea21d302d20a9a95a01f5a376c743160f15b22c58b0996170bde034827484da190c13041e1149b28ce5168b129212245a4ab8a0693512c1a505450189a716ac00486af15fd15c42c6458e83a01eac0e8c20280602bfc580096d81ee⟩,
⟨1519,0xd6469bb3a024a07c03ac19209903881a00c2038,48,0x205c38680db8e160d9446a40990ffa1d442d20b158fe1242448b49f913fc0028004867503a025b62b6457115402a6a5680ac595bf2b3a3eb47430b561bb60e8c2028d5e2bfa57f8b000f561632503458b0b1d00c05834a0a9351⟩,
⟨2009,0x19a207c03ac0d006101800a4040019,14,0x12e828201d6048cb0a96122c1a50544d382d4002457f4aff0f56⟩,
⟨494,0x67404940eb06481c40c2030,58,0x44813da11883fcc15a8b481ff41c0c3ec850e01a4136826085ef2a6a56807d68ddb1d0c328458b09322c42585c69394231a06587cb0883c203dc4b6c6631212245a4ab8a07140d26a25854b09160d282a280c4d38b5605a800486af15fd1eac2c6458e83a3080a0180aff1600⟩,
⟨962,0x67404960f907803ac1c00d0064830016e099048822009c04c,28,0x162c38586fa11d423482ae0a99953e2b1c366c7248d941fc24278909122d255c5038b0694151abc57f4aff16001eac42f09e3126e⟩,
⟨2024,0x67401d60c904c01c40c2030,57,0x1581c5814600db8bc609c4587ca2b147d2c4a525ca4d95a00c1a3eb44a48ddb1d0c583c58b161302b4130490912ae281a4d44b09160d282a280c5ab0d5e00280048afe8b19163a0e807ab03a3080a57f8b000c50278c2f584b5865624d222604480b4903dc0180a0789a7⟩,
⟨2108,0xce8092c28008002080dc060020,7,0x15d02e8059c0c28180c5160898⟩,
⟨494,0x33a00eb06481c40c2030,41,0x8ba19362ea46938d032c3e53fcb129497292a526c41e03c20fd049a44480b490cac2f586280a2c03dc0e8c1d0040515c42c746750cc61eac503cb0a96122c1a505450189a716ac0180aff1600⟩,
⟨962,0x65d84940f9075836019207003080c0052011,39,0x35244fd12de25c42d086388a711954094c1e180b300a0048c39f0cc614062aa403000122bfa3d58681160f2c26585c6188d2e2902526ca88162519be1fbc96d96122c1a50541e309a7⟩,
⟨2024,0x32ec24a07c83ac1920990380184060011,28,0x2b1c37186d60c2d23a81c0c1e10b160806484891692ae2c1a50545ab00602c1e584cb0b8c311a5c4a7896d8dbd1abc57f47ab109e⟩,
⟨2024,0xce809281f20eb06482640c2030,27,0x58a839f06760e060fdc1d187e8242448b495709a71abc57f4aff16001eac583cb0996171862337c3f792db2c245834a0a81ee⟩,
⟨962,0x66884940f907583241300900380184060020,36,0x25ba181c8ea049627b41c0c01a0b3f0784013c0b283a3242448b495700602c1e584cb0b8c3102d65168b128cdf0fde4b6cb09160d282a0048afe95fe1eac13a426089a7⟩,
⟨2351,0x6f5f34424a04c01840a203801800a4040005,6,0x9ed0b3f01d20454a2d04c1⟩,
⟨962,0x67404940f907583240c2030,46,0x2e185d01120380030393da2a644b746e28e7d23a83fe8381892f190c0f0827484da02d613043f4145a2c4a337c3f79212245a4ab8b09160d282a269c5ab006000243578afe95fe2c003d58b0796132c2e30c40f712db⟩,
⟨963,0x1bd7d6466884940eb064828013206101800a4040011,33,0x10371e341628ac7009a1b5842745a10caa162c0f0c05984032c1a50545018b5600c00048b0796131b7a3578afe95fe1eac424496d94672902526c39f09a7⟩,
⟨2024,0x674049419808e03e01d60e106482a014009904881e40e0061,27,0x1d4880204aa187c427459f8c511406269c030051d1b7a3578afe95fe2c003d5884892db0e064ab891692122c1e584cb0b8c31⟩,
⟨963,0x1babce809281d60c905402640c2030,62,0x4d08601226e167065508eb2008162882088cd177831486f50d921c92052493493da0fd01c68b16162b0c840e8c1e187da0e7c19d83818cc6242448b495713f22c2a280c4d3801219ec3408b09160d282a5038b0796132c2e30c40f703c21b7a3578afe95fe2c003d5884892db28ce526ca819625⟩,
⟨1602,0x1f00eb064830415209904381c00c2039,23,0x39ac8c30ce0110630b469308981264484891692ae281c5854b09160d282a269c5ab00602c1e584cb0b8c31⟩,
⟨2024,0x6eac4940eb07083241520a004c821c0e0061,7,0x30b466d0ba0213a2cfc03012db⟩,
⟨2873,0x19d0125050023c0eb06c034019e0c905b8298140099048020009c04101c00dc060020,28,0x1d5015a02c503360b1a17402e18bf71bbc0dcc58a81b22b3654ec724940d26a2005000912db1b7a38a87430d5e2bfa57f8b000f56⟩,
⟨2874,0x1babce809281d60c904c82400c2030,55,0x35349b888b021762fb03008e4405b8026803680d30b3832a82c508cd2134064059c962c162c100c1e303a3281e4d44b06941516ac018000916171862519ca371503112039ac93493da0fd01f6832103c225b6526cb128a03134e07b81e18d5e2bfa57f8b000f56⟩,
⟨963,0xdd5e7404940eb06482640c2030,41,0x58a1ef6163456c85d015ba170c58b0e9b1c003620a990e3e1ff42ce8934889027b41fa03ed06420786526cb12960d282a280c4d38b5600c0585c61881ee25b60f086de8d5e2bfa57f8b000f56⟩,
⟨1602,0xdeb6b2334417808e03ac1c20c906082801320790340184040011,23,0x550025a95ec0b14190c04d09f0213a2d0859f96152c245834a0a89a700c000486af15fd2bfc3d5828e9091⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1602,0x19d012503ac1920a804c82400c2030,59,0x3eb4acd8ddf2a762ce472488cd24d222409ed06420fb45400a4b946228d03a18a3f147d28f851eca408b160166100c1d1940d26a2280c5ab0060002457e096d89321a4e5854b09160d282a269c33b0d5e2bfa57f8b000f560fdc1c0c957122d2424583cb099617186207b81e103c3⟩,
⟨335,0xce809281d60c905402640c2030,55,0x1804a4d05d00b3854082de058a119a42686f50e492a7c55400a7926911204f6862010041fc219083f706760e06484891692ae140633dc681160f2c26585c61892db1b7a3578afe95fe2c003d5866f81ee2c42508ca0709321a4e0f0cb0a96122c1a50541e109a7⟩,
⟨335,0x67404940eb06482640c2030,22,0x9ed126925c239ac84591862378053c66f83c32c245834a0a8b5600c03578afe95fe2c003d580f712db⟩,
⟨963,0x6eac4940f807581c00c205902880c0040019,8,0x11204f68b160b3f0a1c4b6c27489a7⟩,
⟨1602,0x37579a207583841920c105482801300700308160060020,38,0x89c157c134257b030092e30c8626045d0892219b632a828d0a031abc583cb0996171862519ca4d9503238627c40b282ef009c00f8a2d162509d2269c06904c1002457f4aff0f56⟩,
⟨963,0x6eaf3a024a07583240c2030,35,0x181c24b062927b4190815a840c07861c0c497945a2c4a484891692ae00c00b50b0796132c2e30c40f712db0784136827489a701a413040a780122bfa57f8b000f56⟩,
⟨1577,0x1baacd103e01d606101800a4040019,2,0x3ec87ee⟩,
⟨335,0x33a024a07583240c2030,65,0xace16003dd07528c431894064097f13062b2c55fca948da71cfc3ca0ae815d12ba84b846ef923b0c4c27cc8de11d31b7e1c0c314850e1a4e337c1e184da0982053c1e112db242448b495713f2281c5030a06940f26a25854b09160d282a280c4d38b5600c000486af15fd2bfc58007ab160f2c26585c61881ee⟩,
⟨962,0x67402800eb06482640c2030,33,0x158e1b3e36bc66d88902118200841e08030c56280c5ab00600cac269c4a4896b2c1e584cb0b92ae1b7a3578afe95fe2c003d5884d0c3103dc4f180a79415⟩,
⟨963,0xce8092c2820fe07581f40e006102880c0052011,38,0x2ec87b2116015d036486ac04a6224004b00ab05281018201940f14061958a75149528c45258a3e94970e7c269c09180122bfa57f8b000f561a9833dc6810c312c245834a0a949b⟩,
⟨963,0xce803e41d60c904c8184060029,46,0x9c692f615b236d07420add2b1c2c586ca0d9c1bce3f841d183c31a905084a1013421cb8424895713f216ac0180b0b8cf71a0442f06de8d5e2bfa57f8b000f56213430c49e3014f19be5894a4d83c22c245834a0a81ee⟩,
⟨963,0x67401d60c904c8184060029,37,0xc6318f81b184910ba202582ea43f70d2707861cf89f913fc2c2a280c4d380122bfa57f8b000f56186207b85eb014f28fa53fca4b962128465894a4d83c22c245834a0a940e⟩,
⟨1577,0x6c884960eb07403601a00c9054826410e036,13,0x158e1b3e36bc4418890242448b4957160f2c26585c6de908c⟩,
⟨1602,0x6b204960eb07403601920a904c821c0c2011,14,0xac70d9f1b5849a458b04060806503cb06941516ac01806de908c⟩,
⟨962,0x33a00eb06482640c2030,30,0x7030fe1074619088e987030786337cb12949b07844268909122d255c5848b0694151abc57f4aff16001eac583cb099617186207b89e3014f⟩,
⟨335,0x19d007583240c2030,51,0x574473e923b2672474c6f207030c5003f866f94562c4a525ca4d86270c1a146027484c1078425245e3065612d62f589e30c50029e583cb099617186207b8909122d255c5030a0696122c1a505450189a716ac01800090d5e2bfa57f8b000f56⟩,
⟨494,0xce803ac1920a805002200e2061,23,0x54d4ad00d8816962c5cb0787030e542c74909122d255c269c0300d5e2bfa3d5841d83a3026c053caff1600⟩,
⟨962,0x1babce809281f20eb06482a0132061,48,0xca837640900ea5109454cc2a7953e1a9222a438f96122c1a50545ab006010762058325081a10144b6c091801212921cb4381922d2424269cb0796132c2e30c40f70fe1074604d80a78dbd1abc57f4aff16001eac4ab8a371625⟩,
⟨963,0x19d012503e01d60e106482a0132061,17,0x153e187e30f841d92db186207b87f083a3026c053c6de8d5e2bfa57f8b000f56⟩,
⟨1359,0x6f5f6459d00c803ac1c00c9060828012208803080ec06e024,32,0xc7819f808f8b1a0ca82c586ec8d881d4a5848b06941514062d5803000121abc57f4aff16001eac20ec40b064a103420280a789a72c2e51b8a6e8852⟩,
⟨962,0xdd5e7404940eb06482a0132061,60,0x17d82b0420a0ad9065c14f008682ee0b7837e82c50450213437a86c90e492a7a5534a9915300a9e49a444813da07860f08a3396252c1a50545ab00601076205832512db024600484a4872d0e0648b490909a72c1e584cb0b8c3103dc3f841d18136029e36f46af15fd2bfc58007ab12ae⟩,
⟨963,0xdebec8b3a00eb07003241820b704c82440f206803080ec06e024,15,0x54f47249532119a153ca818a03134e36f46af15fd2bfc58007ab0fe1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨962,0x67404940eb06482a0132061,64,0x28c40b94a7f05bc065c162822808cd21343a6c6f50d921be65548a9a95402ba822701e1926911204f683f70d2718801fbc66f83c21292048c39687032c1e584cb0b8c3103dc3f841d18136242448b495716152c245834a0a8a0316ac0180009083b1b7a3578afe95fe2c003d5840b064a10344b6c0a789a7⟩,
⟨963,0xdd5e7404940eb06482640e2061,27,0x34a02f396170bde583c5a595a01be00fdc7f083a3105610145ab00601abc57f4aff16001eac20ec325080a25b6053c4d383c2⟩,
⟨1359,0xdd5e7404940f90758324132061,21,0xd4902d44b7466d11d4213c34b84d380121abc57f4aff16001eac20ec0a792db0784519cb1283c3⟩,
⟨1359,0x1babce809281d60c905002640c204e,35,0x4f489eb8b1510725768ad00d981c7e20dc93493da0fd04ff0a06935116ac018041d814f1b7a4b6c1e1054f1d0c2c58b0b8c3107865834a0a8d5e2bfa57f8b000f56⟩,
⟨1511,0xdd5e7404940eb06482640c2011,30,0x6982ee0b14420883f054f12920fbc18a8403242448b49570060002457f4aff16001eac192896d89a7029e519cb12960f2c26585c61883c3⟩,
⟨963,0x6eaf3a024a0758324132061,53,0x5a216be0bb4069853d0b140cd87bd832e0676170c1b98e9b1c003a94a990e3e15b249a44480b1a15ba4f682a787e81fc20e8c2f3961718620f0ca3714672c4a5848b06941516ac0180009083b1b7a3578afe95fe2c003d58325081a25b6053c4d383c2⟩,
⟨1359,0x67404940eb06482640e2061,18,0x1fb83a30bde20ac2028f5600c057f8b00080a25b6053c4d383c22c22585cb0f83c3⟩,
⟨962,0x33a024a0758324132061,23,0x4f6893492e11cd6422c8c30cdf0a9e0f0c1e112db2c245834a0a8b5600c03578afe95fe2c003d5841d814f⟩,
⟨963,0x33a00eb06482a0132061,24,0xe5a2524381960f2c26585c61881ee1fc20e8c09b1212245a4ab84d3814f1b7a3578afe95fe2c003d584b583c2⟩,
⟨1359,0x33a00eb06482640e2061,25,0xb4b2b40583c6f80fe112920e8c4128405242448b495709a716ac01806af15fd2bfc58007ab083b029e25ac1e103c3⟩,
⟨962,0x19d00758324132061,35,0x30e8b128cdb19be37bc7020fe107460fbc4a4960f2c264268b0b8c310a9e42301e1896b278c0f08909122d255c5848b069415134e3578afe95fe2c003d5841d814f⟩,
⟨494,0x33a00eb06482a00e2061,24,0x12d632184a516250f72584436b870303dc1ef43c9872a242448b495709a707840e807ab03a3026c053caff1600⟩,
⟨963,0x37579d00758324150061,87,0x352496e095b1d0e14a489c0e161dd215846ec0f9c223a55ecac595b22a9a32a82e190f52a6854c8a98022624da08a42c50ea524d2224020d895a17a84f68429049d16be2cfc5de003404e4088408a8c86290251b8a2d16252c245834a0a8b5600c0357841d84da09d203481d003a3026c048c00902821eac0b50afe95fe09820f08b00095110344b6c4b589490e5a1c0c91692122c1e584cb0b8c3103dc4ab80a789a7⟩,
⟨494,0x19d00758324150061,46,0x5d102612a02279ca2c00ea0a1c03ac3f70d270fde337c1e192db12d6252414101230e5a1c0cb0796132c2e30c40f70cc6242448b495716152c245834a0a8a0305a80048afe95fe1eac053c26d04e909820f08b0009a7⟩,
⟨963,0x6a773a00eb06482800e2061,18,0xa9a95a01b102d2c58b883b029e36fc0f70d5e2bfa3d5858e83a3080a0180aff1600⟩,
⟨1359,0xdebe7404940f907583240e2061,40,0x199822407528b1627b454c87018dc51cfa05ac8ea160d282a2d58009083b1b7e07b86af15fd1eac2c74a2d146e1292583c1e18c8607840e8c20280602bfc58004129212245a053c4d392ae⟩,
⟨1511,0x3757b23d3703e01d60c103881a00c2019,28,0x110649d845e89ee25d8588895f0d4d19ec352428289e40a321438693161e198c484891692ae281c5848b0694151406269ca819625⟩,
⟨963,0x6eaf3a024a07583240e2061,35,0x566ca980fad1bb63a185a40b162c2e179c2a7960f07863218b12940d26a25834a0a8b561abc57f47ab083b09820f08afc12db163a20ac0a783a3080a0180aff1600⟩,
⟨904,0x33a024a07583240e2061,47,0x36c23d089027b40e201c28ff3169054d4ad00fad1bb63a1858b16171292587cb0883c3074620942028b1d242448b4957140d26a25834a0a8b5600c000486af15fd2bfc3d5841d814f09b413a426083c22c00269cafc12db⟩,
⟨963,0x67404941180758324120061,34,0x7928e6b2b1c49a46d613da19b62c5859f850e1778100c0b283a32c1a50544d38b5600c0004841d814f09820f086df81ee1abc57f4aff16001eac585c6188388⟩,
⟨1359,0x6eaf3a024a07c83ac192061,41,0x3350b860dcc58d08901c00374858b13da2a64380c28d0e7d02d64750b069415134e2d5803000121abc57f4aff0f561076053c26d04c12c0007b896d961718620e20a370c86078651681e11625⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1306,0x6eaf3a024a0758384192061,67,0x49d889c0d4d110655f064b08df2bd8314897190f718f80bbc5d08922174416280270cdb23a632a8072003e0a342d0859f8cc6242448b495713f22c2a280c0300d5e1076053c26d04e9134e034826080122bfa57f8b000f5623864b6c0f70cf61a045848b069415281c583cb09961718620e20a818c86078651681e11625⟩,
⟨963,0x37579d012503ac192061,34,0x313050e1a4c33807020a1b27b414682a78c8607865168b12940e2c2a5848b0694151406269c6af15fd2bfc3d5841d814f09b413041e1160003dc4b6c6188388⟩,
⟨904,0x19d012503ac192061,61,0xace1600312897f0f731d4e45483130190260c5658abf8f222a5254d4934850e1cfc3ca0ae815d12ba839ac6ef8d27247646188e987ef19be0f0c618838823864b6c9f9140c281a503c9a896152c245834a0a8a03134e2d5803000121076053c26d04c1078436fc0f70d5e2bfa57f8b000f56⟩,
⟨963,0xce8092c1d609803881840a2031,18,0xb09815a2c1e22404a48b49104a484891692ae281e269c00915fd2bfc58007ab096b⟩,
⟨1306,0x1bd7ce803ac192061,72,0x20e8432c7bc8fab159c5554ad0159a036806dc0d80ddb1d0c4da456c8adc15be2fb031e0e6b01bc12744418890081803bca6e945a242448b4957140c281a503c9a88b56002820ec27480d2002436fc0f70d5e2bfa57f87ab10bc1458583cb0996170c4e14605e30bd6278c5848b06941518a01368260960018620f0c0a780601406269c1e10388⟩,
⟨335,0xce803ac192061,38,0x73e95d1267248ec6f211d319be589428d06270a302f1861883c317ac4f18628038803dc136826083c21076053c6af15fd2bfc58007ab140c281a5848b0694151406269c5ab0060⟩,
⟨494,0xd6483ac1c20d006783341920b805b8298140099048021c09c006,18,0x9c713700372377858a81b22b3654a8a9f153b1d74392c715122d281a4d447430dbd⟩,
⟨904,0xeb07083241700a004c82400c2029,53,0x2f9084a1e683bc894a0d5817e033b888703dc198866312ae281c280c5ab149b162e2c7456d0ae21abc005036506750e7c0148027025d0ece581c9f913fc0e54048c4d394812c4a584400903a2080a30c4b0b96132c1e50480a780602bfe5804a088f56⟩,
⟨904,0x12503ac1920a004c82400c2029,49,0xd192bd0055ca9e0c651c9219dc35f126911204f681c4109125b6357833a876727e44ff0a4096252c221cf8091801207441014aff960128223d5884f0d260cf41ca861889a72c0e0180b0f16172c26583ca09014f281c5848b069415⟩,
⟨904,0x9281d60c904c82400c2029,28,0xba022402cb85c127b41620841108620fc0e2039f16012822269ca4d96252c224b6caff03a3080a30c4b0b96132c1e50480a78060⟩,
⟨285,0xcbb83ac1c20c906082c01520a004c821c0c2005,27,0x35244f50ca0023a34a0af60e421c804fc89fe09a72c0e519ca8196252c2230c4b0b96132c1e50480a79091167e1988030109d⟩,
⟨494,0xd6483ac1c20d006783341920b805b82a4140099048021c09c006,2,0xf70e6b⟩,
⟨285,0xeb07083241820a90500264120061,49,0xe4e2bbe5500ac6958e168e475069308c6110e07b8512811d213a2cfca0716122c1a50544d38b562c0e540cb1296112c3c2c5c58e8ada15c442441d18014002436f46af03a2080a30c4b0b96132c1e50480a780602bfe5804a088f56⟩,
⟨494,0x65dc3f80f4075832417806101f00e006001f,24,0x21fa4adc2c406070b1a5030a0796012822280ca4d96252c222b685710c312c2e584c030160f2824053c2e309a7⟩,
⟨494,0x197707583801920c105b82c01520a004c821c0c2037,40,0x1a5024b893d0338105620b40f705d00b8c17046ef03731f5a57c8af615a01b32366071f940d26a250445018b562c222c64aff0e86162e2c7461896172c260180b079412029e36f444c09a7⟩,
⟨962,0x6a741f20c905b82a414009904381c40c2051,7,0x5630a9f0b471c98475084f0dbd⟩,
⟨285,0x9281d60c90500264120061,62,0x47812c4140a57a0af6956b2a7854ec5b30e4916f2233446d08c0194034a01e10a24144a07b875d0e6b1c5449a444813da023a33189f913fc1406269c5ab16072a065894b088ada15c4424496d83a31d0c2c5c58e8dbd1abc0e882028c312c2e584cb07941200c057fcb0094111eac1c1c1c4014f⟩,
⟨285,0x4940eb0648264120061,50,0x5b0011f00ec148020a02e50a7821484a508260c02226020c85d01120034c2ce05c127b41620841108620fc19d008e95fe00240e8c1d112ae1eac57fcb0094111406269ca33946e29365894b0884051862585cb09960f2824053c03012db⟩,
⟨494,0x9281d60c904c821c0c2029,71,0x4dc493310b91f264e28771129a144a42f874c0ea21ca039246eb0d782bba575cac58f1d1be65518a9a95400d945678ace95a00258376c5a58e8600224ab87ab140f26a22d58a4096252c222c5c58e8ada15c4424477b0fdf023a4b6c39f076727e44ff084f0d260cf41ca861889a72c0e0180b0f16172c26583ca09014f281c5848b069415⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨494,0x4940eb06482640c2029,68,0x27144d7c8398ace25340cb84878b3f05d019042d405950b1040dc81c904508a025f07580eb81a325654a9d95f12bd6577cafe8d5b1ab035706af01ee213c349833d072a0e7c3d589f9140e28184d44b0094112c245834a0a89a716ac581ca3396252c22587856d0ae21862585cb0980602c1e50480a790911dec3f7c08e92db⟩,
⟨904,0x4940eb064826410e061,14,0xad00df016962d58030160f28243f7c7fd070703dc053c08e92db⟩,
⟨962,0x33011c07083241700a004c82440c205101e008003a00c,4,0x8a00ba07eb8b42⟩,
⟨285,0x24a0758324132061,60,0x16800cd8178053c1294209830085d0113022409ed03c20b38162032e85c11ef60cb87d883731d363a8caff153b2a6057f46ac0d5e07103fe838381ee1fbe3bd808e909125b64ab87ab16012822280c4d38b5628ce51b8a4d96252c222c5c58e8ada15c430c4b0b961300c0583ca09014f⟩,
⟨494,0x24b0758324120061,19,0x1f601d1882129365894b088405113022405a480601862585cb09960f2824053ca0789a7⟩,
⟨904,0x1d60c9050026410e061,33,0x11a41b1039acab51535036e568000a0e2a1bb62d2c7430011242448b46750b17163a28b04d392691692018061896172c26583ca09014f281e3bd80f7011d⟩,
⟨494,0xeb0648280132061,24,0x21363b009e2153b2bfa35606af03881eac504484712691692018061896172c26583ca09014f281e3bd80f7011d⟩,
⟨285,0x758324132061,27,0x25444a5061c104c186c2fe067403dc22604480b4914580474957140f1406269c030149b2c4a584461896172c26583ca09014f⟩,
⟨494,0xda96c8c2500e607202280e20410148064014005,5,0x25d02461ca81410767⟩,
⟨904,0x6d4b6461780a004001d60bc04001e40e205802080e0060020,8,0xc0226844c089ee124432809f913fc⟩,
⟨963,0x3ac1c20c906082400c2030,71,0x4e409b811cc15ae2c54aef95962b365630ac6958a2b122d1c8ea0d26071043f087a81900b1003904878b42167e5038a0693512c245834a0a8a0316ac526ca81961e15b42b883370e86162e2c742748dbf0e0e07b825f83a3023a004816a14812c4a5844b0389a727f84fc86af03a2080a30c4b0b96132c1e50480a780602bfe5804a088f56⟩,
⟨1306,0xf907583801920c10580298120061,35,0x190468c95f22bd83c948ea0d2e0cdc1c1c0f704bf0746047400902d40744101403015ff2c02504461894812c4a5844b0b96132c1e5048b0389a727f84fc87ab014f⟩,
⟨1359,0x33a20eb03c818406e019,16,0x117a14386500cc627e44ff04d396072a065894b088c312c2e584cb079412⟩,
⟨308,0x4940eb06482400c2030,53,0x59c0b1017e40c80d1625ba352c09a051a23a834982a78e6b24d222409ed03c3281c5848b0694152936587896d866e1abc1c1c0f704bf0746047400902d40744101403015ff2c02504461894812c4a5844b0b96132c1e5048b0389a727f84fc87ab014f⟩,
⟨963,0x10007c83ac1b00c905802a410e061,24,0x1bbe3c947d6958e2b3a2d1c76e11d41eac50349a88b5616323a1858b8b1d1862585cb0980602c1e50480a78dbf⟩,
⟨963,0x65dc1d60e106483041600a904381a00c2005,36,0x24ec221c6a689ee117a141469403c321ea06402c400e4121e2d0859f8cc627e4503850180602c0e540cb1296111862585cb09960f2824053c27484bf023a5804a0889a7⟩,
⟨308,0x24a0758324120061,45,0x51a1a4c39ac2a7926911204f681e1882b107604d038381ee097e357800902d407460e887ab13f227f85038b09160d282a57fcb009411134e581ca4096252c2258782028c312c2e584cb079412029e018008e92db⟩,
⟨963,0x4940eb064828010e061,51,0x16a017405950b383464253867a03dc1c1c19700d61ff420ec74c0ea21b1057a0a9a959c2b4001846ed8b4b1b7000447ab13f227f85804a0889a716ac581ca3394812c4a584458b8b1d15b42b8861896172c260180b079412029e047496d8134⟩,
⟨1306,0x6eac1f80eb030816003a019,7,0xad81650f5628ce589426b09a7⟩,
⟨1306,0x4940eb06482180f0061,44,0x159c43f07bd85880a342cfc32092e61a323498a07140c26a25848b06941516ac5844b0f0ada15c430c4b0b961300c0583ca09014f25b604d0af595f11ab856546ac04d6097e57f46af0f56023a5804a0889a7⟩,
⟨1306,0x24a075832410c061,40,0x25784bb095f0d4d1a24352428289220a3214386500d2e0a3413a425f95eb2bfa35706af0f5627e44ff0a06140f2c02504450189a72c0e540cb1296111862585cb09960f2824053c08e92db⟩,
⟨1359,0x24a07583240c2029,37,0x5970d80129c09601ee0e541d9c7ab13f227f85804a0896072902526cb1296111862585cb09960f2824053c08e806100223fa0934889811204f687f803c30a3404d096d89a7⟩,
⟨308,0x12503ac192061,55,0x23bc95e12ca1a50460048011d419543b240db8f251cd61c1c2a7926911204f68af895e82ac828785108a1f14403fc050e959f2b38568000a03c31bb62d2c6dc0e860022146809a12db1eac5030a06940f1406269cb088b17163a30c4b0b961300c0583ca09014f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨96,0x3ac192061,27,0x25444a5061c104c186c2fe089811202d243380a2c02680474618949b2c2e5894b0996112c1e50480a78060255c503c50189a7⟩,
⟨285,0x69bf34411007583841b00c104c82400e2061,24,0x1ec40cb887e0f1804062b6881b90f500a2029c0a90a7b2c1e018000915fd1eac42441e303ec074657f84d39086⟩,
⟨308,0x69b42500e607203200e206a02080a4022005,13,0x75f2c26094c53d00b300a0048c39f01482c24583467503ec⟩,
⟨335,0x1b23cd109281d60a804c82400e2061,48,0xc702f24af902441a4c3c6078d011d152c2a4481b907e21ea2ef005e805102a429ec381813429025134b12961f2c3c3318909122d255c4fc89fe140e2c245834a0a8a0300c00048afe8f5621224b6c1e3040507d80e8caff09a7⟩,
⟨312,0xce809281d60a804c82400e2061,38,0x56c90fc014e0548059144b0c001f68a3f813c02701cf80a407490e0629e8b0796132c2e053c909122d255c5834a0a8a0300c04b6c00915fd1eac0f1820283ec074657f8b0009a7⟩,
⟨335,0x1b7ed9183f01d607f03881a00c2011,13,0xc5c19221fc03f08cc627e4280c20283ec134e53d8b12961f⟩,
⟨963,0x7e03500f907403841b00c105b82a4110087,2,0x8bd0da3⟩,
⟨285,0xd91e6884940f9075838415209d04c82400e2061,56,0xa5221504aa095f19ec25240a787fb19540f0c6a6856824f4161c441897c2ac45494af915e001523524a9f153c1e303c6884084b5206e43d42d61212245a4ab8a070a030024147484883c6080a0fb01d189a71b783578afe95fe1eac421808e90a9289a5894b0f92db⟩,
⟨285,0x6c8f34424a07c83ac1c20a904c82400e2061,46,0x56412f41ee83940abf95292a804c8caf495ec25ba2fb068c8d4915b4026804b010d14f4162805b811d215234b890913f228184d44a0a806019d400486af15fd1eac0f181f603a32bfc269c84312db289a519cb12961f⟩,
⟨285,0x36479a212503ac1c20a904c82400e2061,21,0x3aa0fc21fb46520d28023a53d8b12961f1406018028e9091080a0fb01d195fe134e314484312db⟩,
⟨938,0x6b2334411007583841b00c104c82400e2061,26,0x7b110fc1e300cb856c903721ea080c05381522c1a42441e303ec134e42180288a7a2c26505403003a3002457f4aff0f56⟩,
⟨963,0xd64668846011107c83ac1c20c103901c40c2011,36,0x24f4353044187f80bf6352032195f22bd8484891692ae14060f1820283ec134e33dcb07946228905264a7a144b15465884a119625289a5848b06940e14f4584ca0a8060⟩,
⟨963,0xd6467401f20eb070830413209004401c80e2061,35,0x180444c05d00b38220c2e1858a1c5438a425a8eb82a800f0ca4c944b075442a4909122d255c280c6af15fd1eac147484883c607d80e8caff1600134e4218b079613⟩,
⟨938,0x35919a208803ac1c20c104c82400e2061,14,0xc803aa02a40048afe8f5607d80e8caff09a714f4584ca0a8060⟩,
⟨938,0xce809281d60e104c82400e2061,45,0xa6518c609fc0268a962c421f84693942329e852a4b12944b289251341d50ca40786014453d16131a04585c08e93f227f85038b0a96122c1a505403012db002410141f603a3134e36f009c0d5e2bfa57f8b000f56⟩,
⟨963,0x364626711803e41d60c10388104060020,7,0x25f03090d192be457b0b0f8d2e⟩,
⟨1306,0x1b2313383e41d60c105482801320870388104060020,17,0x1050276c289081f8eb81c8838fc78b95702a800f0c7ab10911b7838a87359269⟩,
⟨1359,0xd91e7404940eb04c82400e2061,54,0x7691324140a5700ab115e82ad602a4a9f153c2a7629ec75c0a9617781fb46520d280a341f68a81949b2c4a587c909122d255c4fc89fe0a0300c033a8009109125b60f1820283ec074636f044c0890134e38a8735926927b40ea86af15fd2bfc58007ab0138⟩,
⟨1519,0x6eaf4dd9a207c83ac182071030812406e011,25,0x60419540d88107007d25d400c0a7b144d01525894909122d255c280c1e3040507d822604d38051002457f4aff0f56⟩,
⟨1563,0xdd4ed434dc19907c83ac1820b703881840a004901b80c0040005,28,0xfc253cc648949818c618040a8897c116035206a605ff25cc49e8af415ed2a7854ec9f913fc2c2a5848b069415140622604d38aa3⟩,
⟨1519,0x3753a6ecd103e41d60c105b8264110071030812406e011,31,0x25868c05f9293251882ce144b289051342c500b71d66186cb1094230bde34b8a0716122c1a505400903c6080a0fb04d38e2a1abc57f4aff0f56⟩,
⟨1574,0x6f5f4dc0ba05702b0100071034014009204101b8080022005,6,0x107003029ec51341f60051⟩,
⟨312,0x67404940eb04c82400e2061,55,0x2994631827f009a1f84a5514f32a00234454b16211a4e508cb128626194817bc0288a7a2c1e33dcb098d022c2e153c934889027b40ea86de013807d810141e303a3242448b495713f227f85038b0a96122c1a505450189a700c04b6c0090d5e2bfa57f8b000f56⟩,
⟨938,0x6d4b6460e607203201740ae05602a00e2069,4,0x14f61c0c5510767⟩,
⟨1359,0xdd5e9bc1f20eb06c030416e0a004c822010e08003881a00a0030,11,0x1fc46a692e624f457a0af6953c2a763ae07150cc6⟩,
⟨1519,0x6dfb647a6fca403e41d60d806403041500a004c8220100071028010406c030,20,0xf5e1b5c3e1879912941b802a7813b14f600486af0f562c3e0ea8b1113fc27e44ab89169212⟩,
⟨1519,0xdbf6c8f2900f907583601820a80500264110071030814006c030,32,0x25cc57a03f8153c18b83ae03628e2a02581cf844187030bde1f841d51622198c484891692ae27e44ff050189a700c000486af0f56290253d8b12961f⟩,
⟨1575,0xdbfe9b42500f206402e815c0ac05401c4082005,7,0x29e8b0981481a081c0c67b1610⟩,
⟨1527,0x1babce803e41d60e1060828013208803080dc060020,22,0x2e806010b861670714858a1d7012d42fb88981406269c6af15fd2bfc58007ab051d212242a4a4d9625⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1558,0xd91e7404940f907583841500990388184060020,56,0x1ef63a602c5153305d054f84a8804e00a43ae04a4825d1c5418580918ddb11061c0c58b8ada14f629e85a10a8415c42c745ab05ef0bee4b6c6db0d5e1fc204e085494670754588831394812c4a587c00915fd2bfc58007ab09a7282a503803013fc27e44ab89169212⟩,
⟨1519,0x6c8f3a024a07c83ac1c20a804c81c40c2030,57,0x12c82242448c933131c1af04eb88d291912bbe5700af695d52b0655646ec890b2a7e54f8a9d85c30bde19142e306620c2c189ca4d94812c4a587c909122d255c4fc89fe140e281a503ca0a89a700c033a800910911b6c3578afe95fe2c003d587f0813818a242a497112db⟩,
⟨1558,0x6f5b29020507c83ac1b00c105b828013208804001c80e206f0340140092030,19,0x5446358d481a984b9893d15e82bda54f0a9d8eb81c5400486af0f5619ee5848b069415⟩,
⟨1531,0x6ea74dd9a212505002520f907582a013209104001c40d005002080dc060020,32,0x1bd257a4af3943125cc16286a4005f0bf6331896d82d400243578afe95fe1eac1cf838192ae245a4848a79147d2c42508cb1294812c245834a0a940e⟩,
⟨1519,0x33a024a07c83ac1c20a804c81c40c2030,54,0x6318a65029405e033305fb11061858b1087e1284653c8a55962528fa51fca3d94810e9204f00a40a840e0629e8b078cf72c263408b0b85ef242448b495713f227f85038b0a96122c1a505450189a700c04b6c0090db61abc57f4aff16001eac3f8409c10a9⟩,
⟨1602,0x36fdb23d4e86641f20eb0708304160099048821c10007103781a00a0030,13,0xb2718b82c5c3f80df525cc54ccaf4153e2a7833189f9161f⟩,
⟨1603,0x66883300d805c02c01580a90500264122087,9,0xec9207c38b86be8eb01d7012d428e8db6⟩,
⟨1602,0x1b23d3786641f20eb0708304160099048821c10007103781a00a0030,3,0x1908b08160f⟩,
⟨1620,0xd91e9bb3a026612504001f20eb06c02a4132071030814006c030,39,0x17504a489a10b861fec72b086b1bd844d46cc0883245a4ab850189a719543b6caef953f2ac454f86db161f1a3257a0a9e06431ff43f8409c10911abc57f4aff0f562c00484869712db⟩,
⟨1602,0x6c8f3a024a07c83ac1c209903881840a0030,50,0x55c87eb201e15c432985c60b2a17dc32a064215e21fcc3f0960d282a280c4d38c512af637d4a998caa1db6577ca9f95622a7c4b886db14f62c4a587c68c95e82a78190c7fd05ef21523f8409c10911abc57f4aff0f562c00484869712db⟩,
⟨1620,0xeb06701c40c2051,6,0x53d0b1715082c74a0a8060⟩,
⟨1654,0x3757ac8ce807f83980fc07c83ac1c20c104c82440e2068030814009e030,26,0x2c5059515a417dc57888830fe649e8a7b07eb1a925894909122d255c280c4d38db61abc57f4aff16001eac3f84b079613⟩,
⟨1823,0xdd4ed436420fe07e03981c808003881bc0d00500278124060005,5,0x15118c634fc5938b29⟩,
⟨1823,0xdd4ed435eda6ece8099849410007c83ac1b00ce05482640e2061027812406c030,53,0x98e2a223530a7814f60fc21c7c2f489a11a2a170c8478e5610d637b089a8d991b30220c91692ae27e44ff0b0a96122c1a505450189a700244b98af4153c19543b6caef953f2ac454f83218ffa1fc2424496d92121b6c04e06af15fd2bfc58007ab0654⟩,
⟨2008,0x6f5f6a1ac8cd107301d60e104881c40d0061028013c06e030,29,0x5f8129216543dc058a0f142b483d187e918c61f2059387f30fc253d8a4d9212245a4ab89f913fc2c2a5848b0694151406269cb079613⟩,
⟨1519,0x19d012503e41d60e104c81c40c2030,79,0x2b4874e0aac06e629401a48b5915142ec05468178295252eca7914f00fc2294c5938c6302a235203ec071f2c42508c33b0a7a2c1e33dc58b16131a04585cb0d06420ca832a876d8df525cc577cab115332bd05658af6953d2a7e54f8a9e153b0c863fe82f792e2215248489f913fc281c5854b09160d282a280c4d380600024424496d8db61abc57f4aff16001eac3f8409c0c51⟩,
⟨276,0x6c8c4940eb07082a00f20710308140060005,10,0x381811414f6199854b07ed242448b49570060⟩,
⟨276,0x364624a07c03ac1c20a80388184060005,18,0x3818a7b0cf42a1008a16220c4e5204b128d282c3e484891692ae281c50544d38060⟩,
⟨276,0x24a07c03ac1c20a80388184060005,38,0x6318c9212202e8854b16210fc2349ca11950029e45894a3f147d29021cf80a40a840e0629e8b0796132c2e0450909122d255c4fc89fe140e2c2a5848b0694151406269c6520060⟩,
⟨1602,0x36479a207c03ac1c20c1054828013209103881840a0030,48,0xfe04b9462e12e423002c9c3f58ecb162e33d89920df51a085700ab115332bd0584ca9f153c14f4190c54b0bbc0fc21fb4663121227e44ff0a0714151406269c67510911b6c3578afe95fe1eac32900300ffa1a5053d8b12961f⟩,
⟨1602,0x1b23cd103e01d60e106082a414009904881c40c2030,31,0x4d8c6a48ada2bd827a84878a7a1be02cfc5420ae216ac1908a8189322c4a34a0b0f93f2281c5030a079415134e3578afe95fe1eac32900300ffa⟩,
⟨1654,0x3757ac80cc83e01d60e106403041520a004c824410e08003881b40a0030,29,0xaf115b2352475192e525c8377c8c007eb1da43b2c58b13241bea5700ab115332bd054f8a9e13f227f85834a0a8cea212236d86520ffa⟩,
⟨1654,0xdd5e7401f00eb070830415209904881c40c2030,37,0xad615b204346f806530b14312862310a10320190c33b07df29ec519cb1292122c1a280c4d380121abc57f4aff0f56212232907fd0a8414f4584cb0b86421fc25800a0a8060⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1658,0x1baadd4eb2334419907c03ac1c20b805802a414009904881c40c2030,62,0x4fe150b17c62bc468794fe1a8e23443ec0c4915b2220c6e90ea31cd6377c81f117923003b487658b16264837d4ae015622a6657a0acb15482a7c54f0909122d255c4fc89fe0cba198c280c4d38cea1b6c3578afe95fe1eac3290b078a842c42508ca070a961a4e5854b09160d14f4584ca0a8060⟩,
⟨276,0xce809281d60e104c81c40c2030,58,0xa31010d29fc2b543f612f421b857b0acd1582217637c0329858a1898312862590a6188c42840c806430cf42a586938676150829e867b96131a04585c3210ffa022832902f7921227e45030a0793512c2a5848b069415134e01800090d5e2bfa57f8b000f5621224b6c7f08138⟩,
⟨1519,0xd91e6881f20eb06082dc1500a004c82440e2061028012006e030,41,0xf631ef640dc9750ada0b141fc03f4859718b81b0033c012c02461c0c53d8a7a198c280c44c149b29ec0ea8b11062729025894b0f80122bfa57f87ab09a7282a503803013fc27e44ab89169212⟩,
⟨1519,0x36479a212503e41d60e0054028013209103881840a0030,36,0x2cc42908510bbc2c26153cb078703027617bc1d516220c4e5204b12961f242448b495713f227f85038a0a8a03134e018096d80121b6c3578afe95fe1eac224093493da⟩,
⟨1519,0x19a212503e41d60e0054028013209103881840a0030,40,0x32018582c507e10b2a53c82fd947d28f652043a4813c02901c0c53d160f19ee584c68116170bde484891692ae2c245834a0a8a03134e018096d80121b6c3578afe95fe1eac224093493da⟩,
⟨1531,0x334426707582a013209103881840a2030,45,0xad01a9216280ab859718b81b0035f067802580ea8a4096222c4a33d8b0f813c02463410b0b870315b4584c53d8a7a15082b885ab0cc6242448b495713f227f85038a0a8060002457f4aff0f5624d2226044809a7⟩,
⟨1558,0x364626707c03ac1500710308140060005,19,0x1c80381962214f6189c54b14810fda5894694161f242448b4957140e282a280c4d38060⟩,
⟨1519,0x66884940eb07002a014009904881c40c2030,33,0x142152c588469394232c4a52040a4070314f4583cb0996170c2c17bc2fd9212245a4ab8a0716152c245834a0a8a03134e018000915fd2bfc3d5844813da⟩,
⟨1531,0x19d0075830416e0a904c82440c2021,32,0x26184c589d38e3b1af0376088e8dd90320170c2c506530b8c16549fe09a700c000488488db61cd6562071f954f1c7c3fe86af15fd2bfc58007ab0fe1⟩,
⟨1558,0x6eac4ce1fe07e03e41d60c10388104060020,3,0x25f06a48612⟩,
⟨1534,0x329026707c83ac1c00c105482801320910388184060020,42,0x58b0ddb0bfc3a706a60d481bd417fc30d8aa32c42508c30b0a7a2c1e33dc5a416131a04585c1e1927a25cc4848a0716122c1a50544d38060002436d844815ec2be438fca990e3e1ff449a46af0f56⟩,
⟨276,0x67404940eb04c81c40c2030,55,0x22e820c94ff28c45894a4b9496293616342e8059c08a016e42c50bbc1c3037a8321953f2ac63b489920ca40bfc17ecae10e3f1cd63fe82f7889824d222409ed011424244fc89fe16122c1a505450189a700c033a884892db1b6c3578afe95fe2c003d587f08138⟩,
⟨1519,0x34df9d00cc83ac1c20c1058026412207803881a00c203b,38,0x548817812b4294c7518c5c162e06040c18df51a3254ccaf4153e2a7833189f90a03134e00486db0d5e2bfa57f8b000f561fc258405420a7b00c0585cb09960f28dc52b4b129611⟩,
⟨1519,0x69bf3a00f907583841820b004c82440e206803080f8076020,34,0x22b05e0160c14f02e18e511d3e16287180ddc1c5238ac24e84b51d7017bc8549212281c4d4428e90911b6c3578afe95fe2c003d587f0960f28dc5894b088d2e⟩,
⟨1534,0xd3783e41d60e006c030416e0b0050026412c08803881a00c203e01e00ec040005,23,0x18b00bc0d19152257a0311953c1a9a3ae089a8a03134e2a1053d80602c2e584cb0794ad29ba5894b088d2e⟩,
⟨358,0xce809281f20eb05402640e2061,44,0x2cc42908510bbc0bfc38a893493da0bde00486db0d5e2bfa57f8b000f561fc204e041d88160c94206896d894a0f721b5c3c987bd07545888b0816172c26583c381872a0228269c03013fc27e44ab89169212⟩,
⟨358,0x67404940eb05402640e2061,33,0x17813b42a586940166075452b4b0b8a842c445894b098a7b2c205844b078703198c484891692ae27e44ff05018060002457f4aff16001eac1ca808a09a7⟩,
⟨1519,0x6c8f4df9d00c803ac1c20ce05802a414009104401f40e2061,31,0x17801a485c314a62c9c1b98e0018b83a8c8078183162e060453d96102c1e33189f90a03134e01800090d5e2bfa57f8b000f560ca85304b12961f⟩,
⟨1534,0x33a019008e038419a0b0054828012208804380ec040005,9,0xd30b140bb87bd832e1c003a6c8079600⟩,
⟨1535,0x1b23d4e83c81c80ce06602000fa07103501a00a0005,13,0xb2718b82cec67b018615e2341056d0b172c2653d8b12961f⟩,
⟨1563,0xdebe74038010007f83041700b005002000fa05b01f00f0076032,5,0x5490a5215c44ad859b⟩,
⟨1575,0x1ac903081680b2049,3,0x2d805450a8d⟩,
⟨1563,0x3647ac9ce809281f20eb07082640e2061,77,0x6a20d8629980bc06270c362128441927a1a9a04fc62e162219ec341040b081a10143144af6953b2af65238a5695102a2e060c53d05ff0bfc25242f78825245a4ab8a33864a19543b6cab112e22bbe54fc6db06541bea54cca9f0a03134e50389f90cc6282a018000916252c3e3464af4153c0c8642a40b3083b02283f8409c10911abc57f4aff0f562c00484869712db⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1519,0x1b23ce809281f20eb07082640e2061,63,0x2c9c62e0b3b19ec2bc44ef8ad9162c186c0c18a7a0bfe17f84a485ef29ec519cb128d192c3e331895713f2281c5834a0a8a0300c000483250825245a269c69712e62bd054f032a0df52a6632a876d95622a7c4b88aef953f0c8620ec08a0fe121224b6c9090db602703578afe95fe2c003d580b310a9⟩,
⟨1563,0x2e014c0a4033010007d03881a00c20500278134092005,9,0x27614b40138518030616762bac578816f⟩,
⟨1602,0x1b22d63e74032014c08f03841980b0050024411008703081640a004f026812408803b,9,0x32e05fe3a5c556095a16be2a285d68a8d⟩,
⟨1563,0x1bd7d9167403f819008003ac1c20b0054828012208803c01c40d0061028013c076020,45,0xa5a06022cec5778c63009c28bc13c01780c845884677061b0b1404340b78ad90bfc53d8a5d14ad28dc519c9f913fc281c5030a0796151406269c0090d5e2bfa57f8b000f561a045848b068a7a2c26585ca0a8060⟩,
⟨1654,0x35919d012507303200eb07083341600a9050024411006102780f8076020,20,0x66c178029e14680b861628a3083731c002b482ff0ea3201e2c000090d5e2bfa57f8b000f56⟩,
⟨1658,0x33010007d03601700b6050027813408803b,6,0xa5b950d14602f64556095b⟩,
⟨1823,0x3645ac703081680b2049,3,0x2d7c5450a8d⟩,
⟨2008,0x10007d03881a00ca05c0268124078005,4,0x2a1a25c03458129⟩,
⟨1519,0xce809281f20eb07082640e2061,76,0x29e852ac59d8a2f164e318c3ec071f0cf42bac578816f15b219d8b1094231a90589430d894914f4583c67b8b162c263408b0b85ef1954195076d8df525cc577cab115332bd05658a9f953e2a78190c97110a9255c4fc89fe140e2c2a5848b0694151406018000910911b6c3578afe95fe2c003d587f0813810762058325081a25b6209408a1212245a269c0b30d2e⟩,
⟨1519,0x67404940f907582640e2061,26,0xa9f86432ac64ee841c08391c7e366041b926927b417bc909109125b636d86af15fd2bfc58007ab0fe1027020ec08a0166⟩,
⟨1563,0x1b23d3689984940c804001f40f206802080f0076038,5,0x90c13d4540cb12961f⟩,
⟨1620,0x4001fa0eb07083341600a90500264122087,6,0xaf60df026c6403ca06140f⟩,
⟨1654,0x3647a41cd109281d60e105802a414009904881e40d006102400f0070020,31,0x57b078d10f7206e06402c5010d15b419509718d490c36252453d8a7a255c505450189a700c000486af15fd2bfc3d5884892db18a2519cb12961f⟩,
⟨1654,0x1b23d20e6884940f807583841600a9050026412207103080f0070020,26,0x5330c5c02f02a1067b09e412202e8854b06762a0652b4b128d282c3e33189f9140e1406269c00915fd2bfc3d586520060⟩,
⟨2008,0x33a011c07c03c01cc0e407083341900b805802a413209104380ec040005,14,0x6e80e2e1bbe399476913242ac25708a990df00bfc403c6db0fe1⟩,
⟨2009,0x6c882900f807581f40f006f03601a00c806102e0140076005,23,0x5e038f8a6512b62f6863196211a4c349c9f913fc281c5854b09160d1406269c53d16132c2e50540300d4b⟩,
⟨2009,0xdebec8b3a00f807583841700b0054826412207d0388184076020,32,0x1a1a1f644fe0b3b15d62bc456c87d803065440a7b14ad28ce4fc89fe160d1406269c67500121abc57f4aff16001eac32905420a7a2c26585ca0a8060⟩,
⟨2009,0x6c8b3a00f807583841700b0054826412207d0388184076020,37,0x9fc15d62bc456c87d82a165188a7f09e9152c343c69396250fb24fc89fe140e19745854b09160d198c280c4d38cea00243578afe95fe2c003d586520a7a2c26585ca0a8060⟩,
⟨1602,0x1bd7d9167401f00f007583841820b0054826412207c0308140076020,58,0x46896211106190869394231cd62c586a48ed21bea43dc99215622a6657b0ae1153e1e3412d481b81900b1404340b78ad90fb0540ca5d146e28ce484891692ae27e44ff0a0716152c24583450189a7002414748488db61abc57f4aff16001eac3f84b078a7a2c26585ca0a8060⟩,
⟨1602,0x67404940eb07082640e2061,49,0xc460c8637c0aa015ec0c7c2a586938d482c4a19083ec8a84129229e8b078cf72c263408b0b8676255c5854b09160d282a33a86af15fd2bfc58007ab10911fc204e041d88160c94202896d88250228484891689a702cc32902f78060⟩,
⟨276,0x33a024a07582640e2061,37,0x132220724e9070c06432a7e558c76913242b8456ac41c8e6b1c7e366093493da0c8417bc0b3083b02283f846db0138212248489f913fc00c04b6c6750d5e2bfa57f8b000f56⟩,
⟨312,0x36479a208003e41d60c1058028013006102800c0040011,36,0x12a818046a68951226a252444187b800601e2853d806e06be05ac02e020100fa526ca2d144d2c4a587c909122d255c280c03002d409d2269c02780122bfa57f87ab04c1⟩,
⟨358,0x6a701d60710308064014005,7,0x2e9427b805c14f450544d38060⟩,
⟨307,0x66882000f9075830414009804801c40c2020,60,0x10f655c081f91962bd8220c7b192de25cc2b682c500300266289024e806f00da0cb81af81380068080403e83ec009e10141d18a0309d251348e1870314f6017003012ae245a48480f714812c4433d8682140e27f84fc80b589a728b45894b0f96172c26059826080121eac0b50afe95fe⟩,
⟨312,0x1babd2066881f20eb07403841b00c105802a414008803080e0060020,19,0x1eb43e208b0230a353489c11332bde55e44d08edc0c08269c6af15fd2bfc3d588e192e2⟩,
⟨863,0x1ac9d2003ac10007d03881a00a0030,6,0x3fd0d4b2c2e33d8682140e⟩,
⟨312,0x1a9dd2066881f20eb07083601820a905002440e206102800e0060020,38,0x3c5079a0f7018043e409a1162e44e06c6957c2a6a4af8af60d491a320d7c3f08caa027048489168a03134e526ca7b16252c3e585cb0991c31a5c4b886db8d5e2bfa57f87ab0ffa⟩,
⟨1519,0x3757a6e07c83ac1b00c1058028010004101d80e0060020,12,0x1a9a44d44aa08830c0217e04a89212245a4ab8a4d9625⟩,
⟨1540,0x33440eb07082c014009103881840a2019,22,0x5608f7b21f816280720ada16842cfc5710b56134e3578b12961f2c2e584c0b300121eac0b50afe95fe⟩,
⟨312,0x1a9dd3766881f20eb07083601820a905002440e206102800e0060020,10,0x4a481380bde4ab850189a72c3e585cb098ffa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1519,0x19d012503e41d60e105001c40d2061,73,0xc5c099a21284fd05c311062bac8909133226a2b686a685fe027e57bcabc95321a923b7096e8830195433185019467291c5440a8b8c511b6e357840d0949104a04e03020ffa02664b880b5870303dc5204b110cf61a0850389fe13f209d2136896d9212245a29ec02e145a2c4a587cb0b961302cc0b502608114134e0048afe95fe2c003d5803012ae⟩,
⟨1519,0x19d012503e41d60e105001f40e2061,73,0x5ac0ae23a7cabe15ed2be44b2089811210b86133462e01571094333044191351a9a04fc663140d281e51b8a4715102a2e470c6288db71abc20684a48825027018107fd013325c405ac38181ee2902588867b0d04281c4ff09f904e909b44b6c909122d14f60170a2d16252c3e585cb09816605a8130408a09a7002457f4aff16001eac018095705ef⟩,
⟨1602,0x1b23ce803ac1820bf05b81f00f0076038818409e03e,9,0x98e1652345c5f70a03134e545cb12961f⟩,
⟨312,0xce809281f20eb07082800e2061,83,0x4c7093301b4093a15c4365046b099c1a884250ccc110619080868ada162e345489c05fe1b1a4a68aee95d52af854d4a1892be2bd2579caf60d491a3217bc4a48825103404e03020ffa1b6e04cc6af001409b413a4a33946e291c470c3818a7b00b80180957122d242407b8a40962219ec3410a0713fc27e434b897112db02d6269ca2d16252c3e585cb098166098204500090f5605a857f4aff1600⟩,
⟨1230,0xdebe7404cc24a0708284032005,5,0x3a301223fccaff1600⟩,
⟨1511,0xd91e9b81f00eb06081c40c2019,4,0xbce3290030161f⟩,
⟨312,0x33a024a07583840e2061,23,0x133809c0c510bce29ec02e145a2c4a587c4d380602c2e584c0b300121eac0b50afe95fe09820450b0012db⟩,
⟨307,0x19a2075830414009804801c40c2020,20,0x11e04cc1d185e714f60170a2d16252c3e269c03016172c2605980090f5605a857f4aff04c1⟩,
⟨1519,0x6c8f34426707c83ac1b00c105c02c014007103080e0060020,18,0x96f95dd121457a489c12ea25cc55f03ea8607078622c06a6913524d2587c4d38890⟩,
⟨307,0x19a213383ac1820a004c01c40c2020,56,0x12144b7c89c15dd2af84ba895f15e92bd8352468c80cf1292209440b05ef1a9a44d47fd013309d203488e18703255c48b490901ee2902588867b0d04281c4ff09f90d2e02d6179c53d805c00c0269ca2d16252c3e585cb098166098200487ab02d42bfa57f84481269⟩,
⟨276,0x19d012503ac0e2061,32,0xfae43a44bd03ec02b605741ca8c86026622409ed013829365168b12961f2c2e584c0b304e909b4130408a001205a857f4aff16001eac280c4d392db⟩,
⟨307,0x69bc1f20eb06c030416e0b0054828013208003881a00a0030,10,0x71f8d5d2bd84b983f88d4d226a33187ab1611⟩,
⟨312,0x1a42ce889281f20eb070832013209004001c40a0030,35,0x2b2097a0f741cb25660abf8d5d2a5255009b090812bd457a4af60ada1a9234643f507fd24243d58a06135125b6584455116172c26583cb0393f227f829eca090d2e⟩,
⟨363,0x34de0eb07081c40d006101d80dc060005,26,0x63c0c65085a299402a805202f0091c333084a0bf022606630a03293652b43ef87e129ec5894b0889a7150829ec0300951⟩,
⟨583,0x69bc1f20eb06c030416e0a9050026410e08003881a00a0030,3,0x153c6de1611⟩,
⟨1359,0x9281f20eb07082801320900388184060005,46,0x6a6814f24f44b98af895eb074435706af02470f5e05ac3c487c30f32252809c1212245a4ab87ab15ff2c02504450192db2c202a1055116172c26583cb0393f227f81c1c0a409a729025894b088a7b2824018008a10a9⟩,
⟨1511,0x26612503e41d60d805b82a414009904381c40c2031,23,0x346409f95ec1a9a38fc89a92db2c0e585cb09960f2a20545cb129611282434b841d894a104c04504d392ae⟩,
⟨1519,0xdeb81f40b603e01e00ec06401f,3,0x14a42a4895b⟩,
⟨1540,0x9b02d80ce04701f00e006e032,3,0x1a883618a66⟩,
⟨1602,0x334624a08003ac1c20b6050026410e07d0388184062005,49,0x104c224238a42b405c10a5217bc4ad8a9102f0181062e0d4d030604fc663140d281e5044b080a84291c52b4a8815172c4a584455116172c26583cb0393f227f829eca09006018a2205840d080a25b62128443894a104c04504d392ae⟩,
⟨285,0x4940f9075838414009904801c40c2005,41,0xec91c5c40f875c0f1a2ac85500af60d190c84179c6de0d5e07440fb041d854f023a3d58aff96012822585cb09960f18a234b894f12e225b61c1c0a409a729025894b088a7b2824018008a10a9⟩,
⟨1359,0xce883e41d60e106082801320910388184060005,36,0x1aba1950af60ada1a9234643f507fd129405ac4438133255c3d585018a841544585cb09960f2c0e4fc89fe0d2e25c442a47fd07070290269ca4096252c2229eca090060⟩,
⟨1511,0x26612503e41d60d805b82c01520a004c81c40c2031,24,0x1a3257ac09f8d5c1a9a179c89a8f5625b6581cb0b96132c1e5440a8b96252c225048697094a104c04504d392ae⟩,
⟨1602,0x9281f20eb070828013208703e81c40c2005,56,0xb143dec2cd8e9b152254cc0bc153e0c08190c8078c5c0c8406040c18cc62424280cb080a84291c52b455116172c26583cb0393f227f84a789710ef51034202842508870bce3fe8854870702905204b12961114f650480300c51129420982a7811d25b604504d392ae⟩,
⟨1602,0x4940f9075838414009904381c40c2005,38,0x6ee0e971d703e1ca94953519d6195084094312bd8352468c864224243400b0f16172c26583c697129e25c442a47fd12db1dea04743838148134e5204b12961114f650480300114⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨285,0x24a07c83ac1c20a004c81c40c2005,32,0x207c3b247580d6e2a76558caae8d581ab819082f3854f1dea3fe808e90a9245a3d589fe0c51253c4b6c3838148134e5204b12961114f650480300114⟩,
⟨1359,0x6a772ec27e0b805202200eb07082601200710340184092005,24,0x159a3eb49ab0b1706d0299c13b0078065c2b6810183730fc2029c028807d07d80e8c337140d26a2269c0300a84⟩,
⟨1602,0xd3783f81f20eb07083041600a0048822010e08003881a00a0030,11,0x54d4af60d8d25cc2c5c3f887eb1a9a3318b079611⟩,
⟨363,0x19d107f83e41d60e106c03041400910388184060005,45,0x12cd25be44e08a095bb2bba55f09b0900f257c57acaf495ec15b4352468c87ea0ffa25280b58887226a4ab85018a841544585cb09960f2c0e4fc89fe0d2e253c4b887fd07070290269ca4096252c2229eca090060⟩,
⟨363,0xce883e41d60e106082801300910388184060005,52,0x16c029482d10b0605d016542ce0a67009c2f5002f00d602f009bc9d80190177805ac3210cc626a2280c5421467295a2a88b0b96132c1e581c9f913fc1ff436dc383814829023578afe84bf00b8018453d8060134e5168b12961128245804a088f56⟩,
⟨1602,0x4940f907583841b00a003f81c40c2005,59,0x26385948b241a2a2c5c96f8d8d2bba54d4af495ec1a92346409f8a032a20545c6288d2e1ff436dc383814829023578afe8f5610342528413016b0a9e12fc02e006128b45804a088aa22c2e584cb0393f227f853d8a56944d2c4a584453d80602c1e5048afc011d25b604504d392ae⟩,
⟨1654,0x9281fe0f9075838416c09803e81c40c203e01e00ec070005,55,0x42b889811210ad01704294805e0bde256c2cd8a9102f0181062e0183198c280cb080a84291c4a7897104c11ff4153c25f805c00c25168b0094111544585cb09960727e44ff0a7b14ad289a583cafc07070290269ca4096252c2229eca09006025b621284438114⟩,
⟨1602,0x24a07c83ac1c20d805001c40c2005,97,0x11f0c642d805488549066c0dcc34f01b71d92121436505e008d61a8882d85c11a2a44849860b1725204b7c89c0d8d2bba560cabe153a2ac854d4a1892be2bd2579caf60d491a3219d84250887226a35343210a03150851b8a4714dd1a5c4a78971001409823fe86db8707029052046af15fd1eac2058325081a10142528413016b0a9e12fc02e006128b45804a088aa22c2e584cb0393f227f853d8a56944d2c4a584453d80602c1e5048afc011d25b604504d392ae⟩,
⟨285,0x12503e41d60e105001c40c2005,61,0x5a205d02d980270a2e04f62c180b70a6717a8017806b017827464ec09cb819017781908325081602d636dc7fd054f1abc57f425f811d0e0e052002e0061198c3d589a896012822269cafc12db15085134a2d1467290252b4a7b16252c222a88b0b96132c1e581c9f913fc14f6504808a0060⟩,
⟨312,0x65244941fe07e03e41d60e104c82400e2061,33,0x8870bf049e84a50d4d0270053c1f603c607444ab8aff96012822280c4d392db2c202a10a4d96252c222a88b0b96132c1e581c9f913fc14f6504808a0060⟩,
⟨335,0xce883e41d60d8060828013209104301c40c2030,44,0x1d9240f86b70eb024f43bd436a8d4d0e0e1e9c3f881350fbe331891694131406269c54214f62c4a5844551160727e44ff053d8060253c5574ab195f12a7635609730d192bd635707ab16172c26583ca090d2e⟩,
⟨312,0x12503e41d60e105002640e2061,31,0x40f87648eb01adc3bd42f387070e5420ec0a78138215248b49fe09a70228314494f00122aba558caf8953b1ab04b98af58d5c002204747ab12db⟩,
⟨335,0x69bc10007103501600a00490208080032011,6,0x16382b807d85134b129611⟩,
⟨363,0x33a20eb04001f40e20580280124060019,14,0x4a502cf0ffa0ae066312ae1544585cb09960f2824581c9f913fc⟩,
⟨285,0x9281f20eb07082800e2061,45,0x88724f407d46a68283027e0b3c4a5082602d613dc26b04bf02703464af895eb2bfa35700090011023a34b89570f562c02504450189a725b6581c5420a7b00c0585cb09960f28b45440a8b96252c22504808a0c51⟩,
⟨285,0x4940eb07082800e2061,37,0xd5c2bd6004497281781a2435244ed09e9121e27a854b09321a5004746630f56281c280c4d392db150852b4a8196252c222a88b0b96132c1e581c9f913fc14f6504808a0060⟩,
⟨312,0x69bc4ce0f907583041520a004c824010e0710340184060005,18,0x1d18588078c16540c8051a048e5804a088a03134e2a1053d80602c2e584cb079269⟩,
⟨312,0x34de26707c83ac1820a905002641200710340184060005,14,0x1e303c3074435746af01381eac57fcb009411134e585cb09960f⟩,
⟨307,0x1a6f13383e41d60c105482801320710340184060005,28,0x1c7e3574af60d19030631945328178177804cc7fd01380fc23d5850189a7150829ec03016172c26583ca5694f62c4a58449348d2e⟩,
⟨312,0x19d111803e41d60e006081c40c2020,9,0x6411a3257c8af616172c26583ca090d2e⟩,
⟨307,0x67444ce0f907583801820a004c81c40c2005,24,0x1c7e357409c064a107604cc38381481eac269ca4096252c222a88b0b96132c1e581c9f913fc14f650480301269⟩,
⟨319,0x19d107c83ac1c00c105b82180e2061,26,0x6a687f10c9449e897301382be257ac6ae8d5c198c3d5850189a72c222a1055116172c26583cb0393f227f829eca090060⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨363,0x24a07583801300900388184060005,40,0xdc1de410183631294014403e8600074619b89570a03289a526c44c089027b412fc02e006128b45804a0887e11544585cb09960f2c0e4fc89fe14f62c4a58444d38a8414f6504808a0060⟩,
⟨583,0x19d112503ac1c008003c01c40de0680280104060020,21,0x79a0ef217e43e68d170ffa252830012ae25b6585cb09960f29365894b08941224d2226044813da⟩,
⟨363,0x9281f20eb05001c40c2030,55,0x55f089c15ec25d44b983f88d4d226a447487a81900b82129c2e30595048e3fe80b587e1198c5804a088a03150853d855116172c26583cb0393f227f849b4697070702905204260813300b80184008813f24d24f6808e92db14f601804d3945a2c4a5844a090114⟩,
⟨1306,0x34de0e004001fc0c205002480f807803b01c0090040005,13,0xb60172a047c31a86341522188cb09960f29ba5894b088852⟩,
⟨307,0x4940f907582800e2061,50,0x89c92eb1a9a146834f11791d9236dcabe1564074604e04a503ec1034192840b0826107605ac73584bf0e0e04cc0a4005c00c2004409f92ae2c0250445018a8414f60180a2d14812c4a5844a090114113022404d3926d24d24f6808e92db⟩,
⟨285,0x24a07582800e2061,19,0x231854b0d28026622409ed011d134e581c53d80602c2e584cb0795032c4a5844a090114⟩,
⟨307,0x6a744fc1700a404602200eb07082601200710340184092005,7,0x12fc2a7805c00c25804a0889a7⟩,
⟨307,0x24a07583840e2061,38,0x27b814f097e0e88afe801202663fc08430cc61eac57fcb0094111406269cafc12db15085134a2d14ad29ec5894b088aa22c2e584cb07960727e44ff053d94120228018033a011d⟩,
⟨335,0x6d835019807c82f81700b705802a4132087,10,0x9db0eaf20a040f88bb0ed21ca838a86de0e6b⟩,
⟨363,0x4940eb03c01c40c2030,22,0x12387e11406269c54214f62c4a584455116172c26583cb0393f227f829eca09011400c019d008e8133⟩,
⟨94,0x24a07c83ac0e2061,67,0x2fa068b84140a521468216853c0d3c017806b05c11d923fa07f50db710a40e8c4a503ec10342058413016b097e13040a78e6b0e0e052002e006100225590ab81540027e04e069712ae2c0250445018a8414f60180b0b96132c1e5168a3394812c4a5844a0901140ce828745100a1e023a4b6c934889811204f6809989a7⟩,
⟨94,0x12503ac0e2061,19,0x231854b0d2800bc22409ed01332a06585cb12961314f65844b0794122c0e04504d38060⟩,
⟨276,0x12503e41d60e10308140060020,85,0x16d02e231485f30a650c6405e038f8990131c25b42f3093912f8170c3038d49223a268465512e61cac353494b95ec2bc03ae068a91351b3238fc715086b110617dc66313f22c2a280c628929e295a5374a8b90a9210c27f89710dbc0e0604e86720cf61a045038a4092ae245a4848260805c28b4589466f87ef25b65848b0682d714f4505403009a7002457f47ab0d722bfc5800a09160f2c26585c618805e⟩,
⟨276,0x9281f20eb07081840a0030,76,0x18a4294c0c30a2d195405bc76d8cee162c2b64ab115ec2bc04044807953e1e34194c25a90370746162833303c60b2a045066313f22818503c697129e19c05854a5690a9210c27f89710dbc0e0604e86720cf61a045038a4092ae245a4848260805c28b4589466f87ef25b65848b0682d714f4505403009a7002457f47ab0d722bfc5800a09160f2c26585c618805e⟩,
⟨276,0x4940f907583840c2030,51,0x54c871f0df511060e8c58b05f707f82a0033101141b781c0c09d1212245a4ab86b90ce419ec3408a071481210c27f8260805c28b4589466f96122c1a0b5c53d141500c00048afe95fe1eac5800a09160f2c26585c61889a70fde4b8896d805e⟩,
⟨285,0x9281f20eb06c02dc1600a003080d8062011,45,0xd4912984b9868a95ec10d638fc4a4813607de484891692ae1ae45440a8b84c100b85168b1282d714f4018000915fd2bfc3d58b0014122c1e584cb0b8c31102c20684d38d4d226a337c3f792db2c245834a0a805e⟩,
⟨285,0x9281f20eb07082dc0c2050,70,0x6290b2818fa26184b7871f0c642c905f08b161a9237d497315332bd054f8a9e0eb81b6c0e8c08e8d4d226a38a84858cc627e458545018cf61a0450386b90c5129ba5440a8b90a9210c27f8260805c28b4589466f96122c1a0b5c53d141500c00048afe95fe1eac5800a09160f2c26585c61887ef25c4017840b064a1034045096d89a7⟩,
⟨307,0x9282000f907583a01b00a90500184040011,41,0xedb2ac45780a9f0f1a096a40dc2c500961a924b7494f146713fc36f0260805c28b4589466f87ef25b65848b0682d714f4505403009a7002457f47ab0d722bfc5800a09160f2c26585c618805e⟩,
⟨312,0x375624a08003ac1b00b8058028012007d03401840a003e01e00ec06e020,51,0x2d7c0b8052004f415c438f8d4d12b6257c29485680b0e5494a9e0f18096a3c7081b90f50b140258b09160d25b635c8a33946e295a130402e145a2c4a0b5c4d38051074629e8a0a8060002457f4aff16002824583cb099617186201787ab084a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨307,0x9282000f90758360140090030814006e031,53,0x6d42ac85500af612e61a9204e065501331b781ee44a483d8026c0f7c1f103ef0746484891692ae2c1835c894f09fe09820170a2d162519be5848b0682d714f4505403000122bfa57f87ab16002824583cb09961718621fbc02f08160c94206896d89a7⟩,
⟨312,0x26607803ac1b00b805002440e006102800f807803801b80c4052020,59,0x127422d81b20b8654ec6bc095a0954299c38f82760d9405280b8884a049631484a48746028a048c3968056198c4ab89f9161519ec3408a07001428ce51b8a4094ad1b6c130402e145a2c4a337cb09160d05ae29e8a0a8060134e0048afe8f561ae457f8b0014122c1e584cb0b8c31⟩,
⟨319,0x7e02fc17c08003e41c209904001fc0fa05e02e016c07c03c,6,0x8568d151a2426404b78bcf⟩,
⟨363,0x1ac8125073038019c0cd05302000ff07583841700b004e826412205c02d814009e049,24,0x65c161817f90c90bd82ab0580016f227015c456910f50b580048afe95fe2c005048b0796131eac421896d8bd4⟩,
⟨363,0x9281f20eb07081840b2050,80,0xb86376420c80d31d3816280b58d4d027e1c7c5d80bad1406519ca5d15102a2e36d8a9e95412a765520acb15df2af654fc6a492e62bd054f058b0df52a6654f832187030270202840d064a102c314494f0d7213fc04cc441811d24244ab89168114210c42a497104c100b85168b128cdf0fde4b6cb0902d714f401804d380122bfa57f87ab16002824583cb09961718620178b069415⟩,
⟨276,0x4940f907583840c2050,82,0x17405a80b1401380290ad204f406180b88c5214a605e00b58caa162c352476d8df525cc577cab115332bd05658a9f953e2a78190c38181381b6c04cc441811d198c484891692ae27e4585467b0d02281c35c8628929e28ce52b4854908613fc130402e145a2c4a337cb09160d05ae29e8a0a8060002457f4aff0f562c005048b0796132c2e30c43f792e200bc2058325081a1014045096d89a7⟩,
⟨276,0x24a07c83ac1c2061,50,0x7180eb81f5a54f4ad015321e2a36d86fa8ddb07462c581fe0a8016ac04504ff10862152130402e145a2c4a337c97107ef253c50349a896122c1a269cafc12db14f4505403002d71ae40048afe95fe2c005048b0796132c2e30c402f0f56⟩,
⟨285,0x24a08803ac1c20a004c82400c2030,33,0xf6221f83c601970ad9206e43d40c80201014e0548b06909125b60f184d383fc00a20e8c53d141500c00048afe95fe2c005048b0796132c2e30c402f0f56⟩,
⟨285,0x12503ac1c20a004c82400c2030,45,0xa6618c609fc5d10a9e009a2a58b108d27284652a4a7f96252892511ca26811d00a20ff01d18cc627e44ff0a0716151406269c68116122c1a29e8a0a8060002457f4aff16002824583cb099617186201787ab0114⟩,
⟨307,0x6f5c1f00f007581c00c2050,36,0x14cc31485d1091002f02a584990aa71a4c33906700cc627e4585450189a719ec3408b09160d281c29e8a0a8060002457f4aff16002824583cb09961718623d58a569503⟩,
⟨312,0x9281e20eb0708264122061,5,0x100418804b6c618805e⟩,
⟨285,0x9281d60e105002640c2030,48,0xca84b8c7fd0ad91a921c0c53f09ea02722a58099950329022a9c693162519c8338066f8138023a484891692ae2c2a269c96d8cf61a045848b06940e14f450540300d72002457f4aff16002824583cb099617186201787ab0114⟩,
⟨363,0xdd589281d60e10500264120061,57,0xacc15b2043491f858a1ee8312862310a103201b50a9495642a80279454b0c2e25c204cca33962524244fc8a06160d002457f47ab0114212220ec32512db07f829e8a0a806007be0f603dc83e2134e48b4b060dbc026c0e8c08e8d722bfc5800a09160f2c26585c618805e⟩,
⟨583,0x1bd7da86c841cc0e404001e40d00580280124010005,7,0x29986318ba202f00134a8194ad⟩,
⟨1306,0x1baadbdec8b58e0f807903981c808003e81c00d0058028012408203c01d80b0022005,21,0xb5f129e295c0b8078318c609e80618178009a52a8a72950b2a0053f84f500511a4e5854b109423⟩,
⟨363,0x9281d60e10500264120061,69,0xc46247e1b50ae915642a8057a8af6063e1a9014681238aa7152c4b84b108d2719be508c0b58dbc0f7225241ec013600a20f7c1f103ef07f80e8c909122d255c4fc89fe140e197458546630a0319ee3408b09160d14f45054030160c1ae40048afe95fe2c005048b0796132c2e30c402f0f560228424441d88160c9404744d392db⟩,
⟨285,0x4940eb0708280132061,43,0x54d4af60df50c7c2c586a48a8013d42a580999503154e3498b128ce419c0337c09c016b0c9420ec08e9615134e4b6c67b0d022c245834a070a7a282a01806b915fe2c005048b0796132c2e30c402f0114⟩,
⟨312,0x1b2207c03ac0c2019,28,0x1a4e2448b128ba328b413dc02e04e9198c585450189a71a045848b068a7a282a018016b80122bfa57f8b0014122c1e584cb0b8f56⟩,
⟨276,0x12503ac1c2061,13,0x11d210c130409c011425b65800a09160f2c26585c618805e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨285,0x6eac4940eb05002400c2030,52,0x1ec443f478c0607065c2b6481b90f503200d8810080a700fa05480181212245a4ab8b068a0311302240936926927b4045096d944d09820170a2d162505ae0f184d383fc00a20e8c53d141500c00048afe95fe2c005048b0796132c2e30c402f0f56⟩,
⟨363,0x4940f90758280120061,53,0x94c1a2a35246a6883925d44bac6cc0e3f106e36f04a4813607de206840b083b023a0e8c909122d255c35c893493da02285440a8b84c100b85168b128cdf0fde4b6cb09160d05ae29e8a0a8060134e0048afe95fe1eac5800a09160f2c26585c618805e⟩,
⟨1306,0x4940f907582800c2030,53,0x8b01a9a181c93d12e62bde57a42fd8e3e185a1c0c09d1212245a4ab86b91269113022409ed01141a5c339067b0d02281c5204260805c28b4589466f87ef25b65848b0682d714f4505403009a7002457f4aff0f562c005048b0796132c2e30c402f016b⟩,
⟨1359,0x9281f20eb05001840b2050,46,0x6a48bca25cc18e0af415ed2a7854ec75c071f1778280c715126927b404506db016b09820170a2d162519be1fbcb09160d05ae29e8a0a8060002457f47ab0d722bfc5800a09160f2c26585c618805e0c9414684d392db⟩,
⟨1359,0x4940f907582800c2050,50,0x2e18dec0bcc4ba895f0cd91a922f8431a86340a9e4ab85018d2e29ba38a893493da022836d80b584c100b85168b128cdf0fde5848b0682d714f4505403000122bfa3d586b915fe2c005048b0796132c2e30c402f083b0c9414684d392db⟩,
⟨271,0x24a07c83ac140061,53,0x58a021e37a8973127a2a7a57a0af695322a6254c07528ddb162c2a085400b560a9e192841d851a1b6c05ac5018d7224d24f6808a04c100b85168b128cdf0fde4b6cb09160d05ae29e8a0a8060134e0048afe95fe1eac5800a09160f2c26585c618805e⟩,
⟨271,0x12503e41d6061,47,0x252404a03ef0746170c2c507da1fbe420883f0674021e130402e149b28ce5168b128cdf0fde484891692ae2c24583450192db14f4505403002d7002457f4aff16002824583cb099617186201787ab089811204f6808a09a7⟩,
⟨285,0x375624a0758280120061,49,0x94c1a9a352468a92e925d020e46cc0e3f106e36f04a48133026c0fbc40d081610760ff008e83a3242448b495716122c1a269c96d8a7a282a01806b915fe24d24f6808a04c10270043cb0014122c1e584cb0b8c3100bc5440a8b9625⟩,
⟨310,0xdd589281d60a00308140060020,44,0x1a922f8459b86340e10053854b09492c581800957160d14064b6c53d141500c00048afe8f56113022404d38e2a24d24f6808a149b29ba58946db011d098204e00878d722bfc5800a09160f2c26585c618805e⟩,
⟨363,0x37ae24a0758184060029,27,0x5884693013a029c5038b09160d1406269c53d141500c00048afe95fe2c005048b0796132c2e30c402f0f5627b404500879481⟩,
⟨310,0x375624a07582800c2030,51,0x23ac91f8ce416ac234454b01362c5857442fd8e3e1ff41c0c0b59212245a4ab89f913fc2c2a280c96d8cf61a045848b06940e14f450540300d722bfc49a444c089027b404504d384c10270043cb0014122c1e584cb0b8c3100bc540cb12811d⟩,
⟨363,0xdd589281d609103081640a0031,40,0xc742f305f08d4d1a924ba4974081e0e3e2a58b09160d140629e8a0a80601c5449a49ed011429ba36d826081381ae457f8b0014122c1e584cb0b8c31107619284d392db02665894087805e⟩,
⟨363,0x375624a07582800c2050,46,0xa70703185e20dc9740d4917c218d00b58133242448b4957160d140629e8a0a8060002457f47ab0e2a24d24f6808a14dd2c4a36d808e84c10270043c6b915fe2c005048b0796132c2e30c402f083b0c9404d84d392db⟩,
⟨285,0x1bab12503ac140061,44,0x264440e498d8eb81b242c3058995a82a7a566ca9915301d4a376c58b0a8016ac05ac41d81361b6c0474a0693512c1a29e8a0a80601c54130409c010f1ae457f8b0014122c1e584cb0b8c3100bc49a49ed0114⟩,
⟨310,0x1baa12503ac0c2011,49,0xb5902e029885e4827a02f018d431a005107f80f1868100122bfa57f8b0014122c1e3d5855394fd29545400a6d950111a25884a11940e27e44ff044813da02282a58693810f14f4584cb0b8c3100bc0180b0a96122c1a505450189a7⟩,
⟨363,0x24a07582800c2050,61,0xbe11a9018d059b85fb0e06050c6631212245a4ab896d8cf71a040048afe8f561c5449a4a8194fd28fc52a8a8014db2a022344b109423281c4fc89fe089027b4045054b0d2714f40180b0a96122c1a505450189a71b6c0e8c09b011d098204e00878d722bfc5800a09160f2c26585c618805e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨285,0x12503ac140061,46,0x91d91a62ba638f8adf95342a643a8c6ed8ad9162c29f85400b5602d640106db03a3026c337c08e93f227f85030a0696122c1a4b6c53d141500c035c8aff126927b404502608138021e5800a09160f2c26585c618805e⟩,
⟨94,0x9281d6061,42,0x1f7894902a40acca269625026c17401d185c30b143f7c841107e0ce804742608138021e22409ed0114002457f4aff160028240b5c53d160f2c26585c618805e25b6484891692ae1eac50544d38060⟩,
⟨271,0x1d60a004c82400c2048,58,0x65508731fa20d908540d9b134222406930e2a1cd636f030a083c1866200c03e870329ec526ca2680a419d458941f604051abc00484a48c312c3e58781d195fd0cac25ac9e316002c2e47c8a09161314f629e86631212245a4ab87ab140e2c245834a0a8a0300c028b002f09a7⟩,
⟨276,0x37afac907581c40c205002480c0040005,33,0x14a329d806bc3d98a62132e1f145328a5e02f01f8455116220c6a33d83138d042c2e4fc89fe140e18a052b4a7b063929ba18505018a2c00bc269ca4d8014⟩,
⟨285,0xd3704401d60900308124074030,5,0x7e612925048957005e⟩,
⟨310,0x1bd707582400e20610280124060020,27,0x7181d1000000240450b09826f1522583c08e85520c2818e46630f562bfe5804a088a031458269c165853300bc5134a4d94dd⟩,
⟨312,0x7582400c2021,6,0x1d183c60caa50444d3805e⟩,
⟨310,0x37ae0eb0480184092030,17,0x136150830c4b0b96132c1e04742a90614140614cc516005e134e04e0a26949b⟩,
⟨363,0x4960eb04801c4082031,5,0x15fe074658001f60821⟩,
⟨1306,0x7582400c2031,16,0x7de25241d1896b23e45048b0796132c2e30c40b59212245a4ab84d3805e⟩,
⟨271,0xeb0500264120061,58,0x2d58b951a4e2dd05b50d4817d818d440105a2012c0268a6d149928c4170c2ba144a2896512004f03fc0024252408e871f178c0e8cafe896b17ac4f188f90a2b28245870b0f96112c4a04d828d0138021e484891692ae1eac5854b09160d282a280c03010bc1458269c628005e⟩,
⟨312,0xeb05002640c2048,59,0x3524930835f10f632a8ab588742a763ae08540b491b2a34984480e6b1c5442384d08802107818ac4018614293636d841296251abc2524618961f2c3c57f432b096b278c585c8f90a2b2824584c53d8a7a242448b49570f56281c503cb09160d282a280c03010bc145801784d3810f⟩,
⟨1359,0x37afa6f07c83ac1400990388184060020,25,0x10a81d804f10a9d95fd1ab0004800881140562584c1378a912c1e33187ab14110c725374542013800bc280c4d39092⟩,
⟨1451,0x6eaf4801fc0cc84001f20eb05f02e016e0a90530258110080038814006c030,10,0x6a487fb24c24a1443d887d195455ac43a153b⟩,
⟨1359,0x1bab07c83ac1400990388184060020,46,0x43d956f207e4e2c6c90e50096e16ac6ca8e6b1c54357877a95fd10784f18b0009490c56200c8f90a2b2824153c8491212245a4ab87ab140e00c042f028e810f150804e04d085520c28280c51609a729365894299805e⟩,
⟨1451,0x1a6f07c03ac0c2049,7,0x34a04ef16172c26583c4d3805e⟩,
⟨1359,0xdd583ac1400990388184060020,49,0xc6314ca1e8c0bc071f2c421e280090d281a4c1ee0afe8c33129247c8a0905ab0f8a1f843ef8ca40a9e154831c8614242448b49570f5627e44ff0a0716152c245834a0a8a0300c014cc516005e134e526ca5694dd29ec58945420138⟩,
⟨1511,0x6701fa0cd0500274132091,5,0xf621ef643f487b1037⟩,
⟨1527,0x690b3a20eb03f81c40de06d,12,0xf4631703bc8c910f9a33189f916102c2e584cb079412⟩,
⟨1531,0xdd5e90b3a221d0fe06701f20eb06d028013609904882000e206f03681a00a0030,18,0x9af13c9225250d46a685f7217a179c56d0d490fd41ff4957140c281e583ca091541⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<88 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfc01f403e007b00f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c4018402f816600ba01700f7005b00b4016402c005700ac015402a005300a40144028004f009c091c026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x17802ec05d00b9017002dc05b00b5016804d005980b2016202c005780ae015a02b005580aa015202a031300a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c0214042008301040204040007f else (if page<4 then 0x1f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1018002fc05f00bd else 0x282050009f013d027804ec09d0139026e3f680990131026004bc097012d025804ac09501290250049c09301250248048c09101210240047c08f011c023617f808d01190230045c08b0114022a044c089011102200438086810c0216042826701090210041c08301050208040c0810101020003fc07f00fd))) else (if page<8 then (if page<6 then 0x308060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805a80b4816802ce05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014e029a05300a5814a029205200a38146028a05100a18142 else (if page<7 then 0x38607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c485ff0310061c0c30185 else 0x408080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4)) else (if page<9 then 0x488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c1030205 else (if page<10 then 0x50a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201230245 else 0x58a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286)))) else (if page<16 then (if page<13 then (if page<12 then 0x6080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f107840bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6 else 0x6880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c1830305) else (if page<14 then 0x70a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a30345 else (if page<15 then 0x7920f201e383c6078a0f101e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c38386 else 0x81410242040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca))) else (if page<19 then (if page<17 then 0x89411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041f083c107420e041b0834106420c0417082c105420a041308241044208040f081c1034206040b else (if page<18 then 0x91412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b else 0x994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048b)) else (if page<20 then 0xa16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133426604cb else (if page<21 then 0xa98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28c85180a2e145828a85140a26144828885100a1e1438286850c else 0xb1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e0afa15f02bd857a0af215e02bb85760aea15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7054d))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb9a17302f785cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e else 0xc241844308060f0c1c1834306060b0c140e2030486080c0e181830286030c041804300083c0bfa17f02fd05f90bf017d82fa85f40be617c82f885f00bdc17b42f605eb0bd417a42f405e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce) else (if page<25 then 0xcb6196832c86580cae195832a86530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206400c7e18f431e063b0c7418e431b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c50189431206220c42188030f861e0c3a187030d06190c30185c2a783c30c2c185430a0613 else (if page<26 then 0xd3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a34346068b0d141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e067b0cf219e033b86750ce819cc33906710ce019bc336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c else 0xdbe1b7836e86dc0db61b6836c86d80dae1b5836a86d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f))) else (if page<30 then (if page<28 then 0x26a1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e0 else (if page<29 then 0xebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c883908720 else 0xf3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43f7076c0ed61da83b487680ece1d983b287640ec61d883b08760)) else (if page<31 then 0xfbe1f783ee87dc0fb604743ed07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f else (if page<32 then 0x104620880b58820103e207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b101420244040807100c201440208031004200440007ff0ffc0d7c3fe87fc0ff61fe83fc87f80fee1fd83fa85fb0fe81fcc3f907f10fe01fac3f507e90fce04d83f287e40fc61f883f087e0 else 0x10c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f4302083b107420e441c0837106c20d441a0833106420c4418051a105e20b8416882c105620a84148828104e20984128824)))) else (if page<38 then (if page<35 then (if page<34 then 0x11442284450089f113c227444d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437862910dc21b4436086b10d421a4434086710cc21944320863 else 0x11c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845408a7114c229445208a3) else (if page<36 then 0x124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486861b121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e4 else (if page<37 then 0x12ca25904b1896212c225804af895e12ba25704ad895a12b219e84ac095712ac25544aa095312a425444a8094e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0496892c125624a84948928124e24984928924 else 0x1348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d027e25b04b5896a12d225a04b38966))) else (if page<41 then (if page<39 then 0x13ce27984f189e213c227804ef89dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a5 else (if page<40 then 0x145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fa27f04fd89fa13f227e04fb89f613ea27d04f909f113e027bc4f689ec13d627a84f489e8 else 0x14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b)) else (if page<42 then 0x154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a642d58a98152e2a5854a8a9415262a48313871f15222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e204e05380a6f14dc29b45360a6b else (if page<43 then 0x15ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7 else 0x164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae8)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d813316702cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28 else 0x17582eac5d50ba917502e9c5d30ba517482e8c5d10b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b) else (if page<47 then 0x17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad else (if page<48 then 0x186030b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bed else 0x18e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a401786288c50189e31386268c4c189631286248c48188e31180300c451888310c6210c41021e30f461e0c3b187230e061b8c36186a30d06190c31))) else (if page<52 then (if page<50 then 0x196432c46580caf195c32b46560cab195432a46540ca7194c329465203aa194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c73 else (if page<51 then 0x19e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66c0cd719ac335466a0cd319a433446680ccf199c33342fb8ccb199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3 else 0x1a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf5)) else (if page<53 then 0x1ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d35 else (if page<54 then 0x1b6a36d06d98db21b6236c06d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d75 else 0x1bee37d86fa8df31be437c46f80dee1bda190c6f60deb1bd437a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db6)))) else (if page<60 then (if page<57 then (if page<56 then 0x1c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df8 else 0x1cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac053c72a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e38) else (if page<58 then 0x1d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e77 else (if page<59 then 0x1dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb7 else 0x1e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c0fdc78a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef8))) else (if page<63 then (if page<61 then 0x1eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f37 else (if page<62 then 0x1f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f78 else 0x1fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f742f38fdc1fb63f646430fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb8)) else (if page<64 then 0x206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff7 else (if page<65 then 0x20ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037 else 0x216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c9078))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x21ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8 else 0x227044dc89b1135226844c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f8) else (if page<69 then 0x22f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139 else (if page<70 then 0x237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd1179 else 0x23f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9))) else (if page<74 then (if page<72 then 0x247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f9 else (if page<73 then 0x24f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239 else 0x25704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d1279)) else (if page<75 then 0x25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b9 else (if page<76 then 0x26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa else 0x26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a)))) else (if page<82 then (if page<79 then (if page<78 then 0x27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a else 0x27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba) else (if page<80 then 0x287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa else (if page<81 then 0x28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a else 0x297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a))) else (if page<85 then (if page<83 then 0x29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba else (if page<84 then 0x2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa else 0x2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a)) else (if page<86 then 0x2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a else (if page<87 then 0x2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba else 0x2c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 44, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5612) : wantedMask i=outRhs i := by
  by_cases hh44 : i<2816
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
  · by_cases hh66 : i<4224
    · by_cases hh55 : i<3520
      · by_cases hh49 : i<3136
        · by_cases hh46 : i<2944
          · by_cases hh45 : i<2880
            · have h := outPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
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
        · by_cases hh52 : i<3328
          · by_cases hh50 : i<3200
            · have h := outPg3136 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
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
            · by_cases hh54 : i<3456
              · have h := outPg3392 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := outPg3456 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
      · by_cases hh60 : i<3840
        · by_cases hh57 : i<3648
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
          · by_cases hh64 : i<4096
            · have h := outPg4032 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · by_cases hh65 : i<4160
              · have h := outPg4096 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := outPg4160 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
    · by_cases hh77 : i<4928
      · by_cases hh71 : i<4544
        · by_cases hh68 : i<4352
          · by_cases hh67 : i<4288
            · have h := outPg4224 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · have h := outPg4288 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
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
        · by_cases hh74 : i<4736
          · by_cases hh72 : i<4608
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
      · by_cases hh82 : i<5248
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
            · by_cases hh81 : i<5184
              · have h := outPg5120 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := outPg5184 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
        · by_cases hh85 : i<5440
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5670, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573) j)) : ∀ i<5612, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
