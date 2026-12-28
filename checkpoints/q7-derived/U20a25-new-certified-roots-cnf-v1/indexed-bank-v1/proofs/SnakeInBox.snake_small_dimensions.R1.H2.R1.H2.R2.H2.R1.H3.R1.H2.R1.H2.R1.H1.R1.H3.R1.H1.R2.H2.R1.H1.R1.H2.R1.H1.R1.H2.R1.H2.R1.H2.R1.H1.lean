import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<90 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x70802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070217318b3720206a1e070301c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c14908290631070914090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040306010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,526) else (0x33e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a403e121120e150807021b02bb1601b119100f070301b333990f1119074f3128090432dc507f071b050530fa01b608043607090106080a03260a09080405039b083208071506040c08070312030507080106010102a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050601061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f06033485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a0333a54f13291004210702318a018040200404318a0180411f1805032eea1b02bb166a1f410704019c2f8502bb018004062eea1b02bb166a4020101803050b00,483)) else (if page<3 then (0x33ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301af1138030402a301af1237040401c03008030401c1300707040336f22d08030418060201f008070315050202e933b40c022c030c300a170a0301c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300205601f090b0c24060337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080231881f1c0445572907080271018007071206060201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f0503080425110709030c08030425040c030309050800,579) else (if page<4 then (0x2f8502b301b7092f05032d33fb01b73018050333ac09760302021107032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432a601d702090d050432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c04140b012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0204b531eb1f241c1c0401170c0a0230b5039533020820030f08010201f72f8502b320600187070233fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c14060301a00f091808300c050800,575) else (0x2d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060331b87a064017050301b7280818040201c11e020401ef010801bd2001b608120807120e090201da071f030403050202021b060401d603050210080719080301c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141414050800,582)))) else (if page<8 then (if page<6 then (0x19f2f8502cf026227105c080102ba33bd14532450060133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220070333f20c0702071101024809012d2d2e2d3284141101f807031e17780d0235aa07010502041d070233a34c030c1018060202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a0180083817050232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b337092106025a3195202009180f30080331b87a0640170a060204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070204872ee903a728084f060333c6280f06220811070204b52ebb03cf08103f050c2b0901028f021d11020a0229080130a502f16011013e060232f003e70718182024050800,616) else (if page<7 then (0x300103101002020e0102380103180103080802020602020133fb42027c30080721080236d1010703930107038b01070387010702ff40201008060107080002de062310050a060233e10e020f1207071008040f070709070b07070202d21920070413060302e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050103ae100c0301090622080101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e0109050131c102b76d0703070411030109061a080e01042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c0501018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c5c050700,501) else (0x33f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e02070300,407))) else (if page<9 then (0x318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f20090117070131e628180f11030409030902328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d0601318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b0101e019040205050707010a290609060516070201c020100f0306060130e60180402010050303d730dd2702601e0809340d140b023487320631070185100804080a00,638) else (if page<10 then (0x300103610104100f020238010308070109040061480c0305073507420f0f0b022d33d901d9020510080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af14350303019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a80402019720060232934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b90206348f01ad020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b52c030534a83501aa110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c080700,497) else (0x300403050222060101c0011e020f0f060201b7091f080a0e060236ef1008070811060336ef1008071108060336ef1008071207071f08013192740c052a11071911150a0133ef0f071208071917080230a403e102380710060201c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a080101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b020636f6061a0a1a04080708012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d1f0203040d070101b430a201a101d01012190901840902083802022020020204a201036201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080101b4338c053d1e28170a1a0c03050c0120100f077d0502400103200402020202040301201f020231e847300f01090600,427))))) else (if page<16 then (if page<13 then (if page<12 then (0x3a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070201f72f8503b331300707090f090233ad32370722154e040106080b0202ae01817e03043a03d4021a0201090305090101c020100f040301e00709070803020c080036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c02220a0900,432) else (0x2f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030606025a01b431c301c11020120d0306084004380e0134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b0305038c0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8300c0309180c0700,425)) else (if page<14 then (0x1a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c0109080e0900,397) else (if page<15 then (0x4001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d33201807050311080030a302da40080199050132af01032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c060101e01f020501f00f0302043806012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5427040132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f03020408100700,533) else (0x33fb0104019d32e0020432ca010432914f02047032d637370920060101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee0307040318070132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030331d9023b03032eef03b3374004021030020230b801c00197030320200202200103101010030132e002ca0709111f48180901370b0232e002ca0709111f48180903350b0233946d13601f03152908026e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f09014001032002020231fe01807f050517010e080103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070201b433d42116071905040105150b02348f69671d040336eb300c030907060240010320040c03015a338c41100f1f0702010b0b240c035a30a202940186070a1f0a1507030b0b0603011109020a14012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e05022f8504aa02032eef0390019a0808110600,512)))) else (if page<19 then (if page<17 then (0x3a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b012ed802b201803f102a0b0701038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010133fb02147a040131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d1019903032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b4006022020020233986702033010020233b2010533ae06126e0920110700,500) else (if page<18 then (0x32f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070132d93303d7280b0617070236e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a53804060e10140700,442) else (0x30a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c160800,412))) else (if page<20 then (0x34a2202001801018060102bd2f6f2f8502ca081801b108023298710b05205717070133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f060331a702b301cf20090106070133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101bd120e0a18050119080030a201a21001c0012e019107012f850104432eac038a2001890501338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c0170922057908012f8501b301c01709220e700801308a01c02018031606022f8501ba01b91739016f070101b52eef02f210694806012eef03b33d43040102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c442030012c1a290a0133cd1051030232a7383128180500,519) else (if page<21 then (0x38b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a33864050040234f901032d34ce020334817a20030233c60e3248081806022f33f1027304032d32ab01f8035448060332f94d450303180802020233cf019e030335b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a567070140050120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e050235990103348101042f33d4019a030320010308010334ef01045b34ed020434c206018003040393180110040230a102d84318081f190f0802020e0202040c30030134c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020101ff050d1e12050201f631b2018d02082623070802021e190300,435) else (0x1fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020131df403a202005021509071902050e0b06090130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0105039f0105039a01050396010503920105038f3c0309181a0600,389)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x20010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f030608110b024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e10050131b7186806120c0601328804084f200506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120401b0300,466) else (0x1e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a73050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff121604022001030408381d0400,473)) else (if page<25 then (0x18732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f05050706020180601f0309053007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac01804708302106010180400b34031e060135ec10102638051c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f20022f20060232ac018047083505030180403f03020418070134881b023c5f200a070233b301ff21213610300505090202bf338b21101109050917350401170d0135f7630c10061d030a11090132e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f040432ee1031601f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384702401f0700,599) else (if page<26 then (0x1c00130070705060101c030080703022407000180010101f83197053d027b060132b801037131b1086f04016a010132b80103432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d060231f0054a0a264006010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103432ead01b201f807380603200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b04022eef01052eac02f04303032eef039023030332b206020332860104329c020457040232b20e0203328a01042eef03b3084f040232b80908460402404002022f850104432eac03ea030330a3039a084804032eef03bb020432880c2f030320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030133ae220e560c020b21080002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438200800,381) else (0x30080202020802013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601339301c11b011b070603018040380601050c070101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020534a9087811040501b70a30070705240700,399)))) else (if page<30 then (if page<28 then (0x30d002c42107171106033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c2007013291186818040131fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001021008270300,397) else (if page<29 then (0x4001020810020133cb04086a061018200f09012d33a901f80721050301f807120f21050201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a0702020e020101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130a402a301af0f2119060236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c015f280800,443) else (0x329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf4020630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b2721d03025b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030101b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f070135e301032d35b8020302be32f4020431d9018f020334a8080187030310010308010301e334dd02043485010433d7018601200402021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c1718290900,431))) else (if page<31 then (0x1fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c7087804023397022051040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a2c0500,404) else (if page<32 then (0x1f00f03021c050201f00f061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c07070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e0701019e30b208565f0625160911063f050c0e012f86028a019f08191f29070235ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c2f0200,537) else (0x2fa002ba3505050e096f080132f6350a0e0a0668070132f6350a0e0901050c5d09012ee902e73f18040531da350a0e090712560801019c32904f030233c4010330a103a3020333ae1837030230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c03011008020202060202040438030102bd019d31e94f2810300701019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba35030205175f0802404002023392023b030333983702032f8a02c93014330503019d2f8603bb1f0403019d32b81018040332a9180a1504031030020231f201d429020c0c24070234ac3505051748060334a240020535aa1030482117100701018001034001030e161a020e050135a406030507012b0d0801018001034004020202020c03011001ec030a03340b070133c43737030235b2081632301e200702019d32a967030333c6184f030332ca010433c6010532911837300709060101800103400808030134a2202048380a0631080001f00f03020438060101ff0603073105015b33b301f00708050433b301f00906031e20300800,466))))) else (if page<39 then (if page<36 then (if page<34 then (0x1c00f101f040501c0380601052b060201c03b03011c14060231b601f803030f050401a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b71829060121060302d43e010707050505040f0a0201c0380728080502182006010512011107090201c038072e040301b706420826020602101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133c806061b211110362a090133f501fe01050c1016061c280a0101f8060121040201f807020401fe01111020050102b13f03070406010d1806130505070a10560b0207112703020507072209030a35030205051219470a0a01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be020477310500,473) else (if page<35 then (0x199070708040533ab01ff08070210060334a57e07130e050301e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070235a3070f120f050301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a2906025c32c9018606730e0310080301fe010e0a0920060235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070201ff020c0a2c050235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f01040701400102080102780602030101b533a97710040534a20f013069050334a21030571220060201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b0202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f60070131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e52360b00,504) else (0x1010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c07040335ad018104113105010801030210020201f807050c013006012d35a4060807042f070132f102041e01710829080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f12060201f801061110050201f80711010f05025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f12060135ad01850e2a04022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f0210170a370900,509))) else (if page<37 then (0x21e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d07012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f050334a20e032f4821060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050705035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab01f8070a07050302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d05022c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d06010199070f0304019907070801200602019d07030c12050301f807140d0f11060134a20f0e03206917090801010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a0710690a013801c70513200505071007620b0140010308010302200202041c60370400,495) else (if page<38 then (0x1fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b080235af027a0212060a0219070a0133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e300301082020390400,486) else (0x31d20201be02201f060301b40101f62ecf019001cf290711480a01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b030101ff03020418050201ff03020c040301ff03060810200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303090c29060101fc0303011d203c0700,501)))) else (if page<42 then (if page<40 then (0x35ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a16060103880c11030d13060135af01891214040201fc030903150f0c070132f301831020040234a2110f2060050333d8510193041805022c5b32cf01ff1107071108022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a030101c03f020601df200302040870070131fb146c03013c0e020232fd4008690401030306082b0306070301c03f030204050301fd0f3005020218070201c03f030e0403030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a18050301fd3f0502110960070101c03f060308155b070102d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f5108011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c0261907030707030609030826120604051848400900,548) else (if page<41 then (0x8020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030130a1230b7d01ae120c0b230505060608470f01140d021504050f040b0818101246080101b534a50477040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a0801021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406111017410800,464) else (0x1f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100202450400,333))) else (if page<43 then (0x35b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f05021010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030335bf010434e801045b34e60204348e010435b2010533cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050200702081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e40080131f0018801b63b0e21013f080132f91b2103031b10113f040232f91b322e0402338c0802043393014021040202be32ec2820010e10051c090202be31c401b0410e21060302be3086038d220e10111030480a00,405) else (if page<44 then (0x33d101022d33cf0180030130b71b02d129087d06012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f030119240a0201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06013201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b040001800101019d31d9503f04025b01b333c6221d05022d35a8020331e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f0203038c0708030333fe010433cf010532f50187070120490600,473) else (0x1e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a08030e09071101091622080202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e06013806030f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa01804c0300,421))))))) else (if page<67 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then (0x39301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001031001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e010504784e0800,335) else (0x1c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b01040397180402540500,354)) else (if page<48 then (0x2eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c0500359701012d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eef01042eac03ad024104012f33ce20403e05017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e0501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b277103905012d5b34a22068040b12080101f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d570700,387) else (if page<49 then (0x705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed0140390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101a91f060b33112c070131e920281001971009201803040e2b0d01070309080429182808011f0908010e0a181808025b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c02025d0700,513) else (0x3485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f0302040870070133ef01045b33ed0110690501039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f0603083040600800,353)))) else (if page<53 then (if page<51 then (0x33cf050182030232fa2b5703020808080301100206030110040202020204030133d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090103ac31d901800e040235aa040b046605000180010101e333de403113050133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e04022f34b0084043050231d9018012030234df0402640400,376) else (if page<52 then (0x2020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34ba4039040132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a30241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020131d101f80e1802200f310e090134b10106018934af09403106080701358a010334e101032f34df02032f34dd02032d358b0204018833d502018004025d34b8202039050234a9087803035d31f102be09403108070234b1092057040334b109710602066a07000180010108020e03010804020202020c690400,364) else (0x2ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c34080134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc010101800101018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10710600,424))) else (if page<54 then (0x3821502013f05050710010613080101c0201807040201c0201e030301c038020401e0180603033506030111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d261140060133af01fc0d024431060133af01fc0d1244210601338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab020101800501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600,453) else (if page<55 then (0x18801b60a1f020f0f070301c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d09020425080301c0310e051c05020a350505070709011709022202af11010f3f060302c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a020706070709070503121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070401e11707050c05022eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f070302ca4603071001030b0803308d02d70a201005050a01b60a20030d060502ca0a160a0709050a08032817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f020101870a0033e6010133b8010101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c03806012101860600,525) else (0x1a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e19071308050201af181910040401c02007090f0503200b05070305030708013801a81b04050330070301c020020501af18191004041c140c0309040f070302890830070805050701040101019f291108071f060202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f06032f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060502be0a0e030601c1030b020807060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110f210101870b00,456))))) else (if page<61 then (if page<58 then (if page<57 then (0x6021003010711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301b001c03f0509130602029e41070e040f060218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09050301b7093f0315050202bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04191007030f052303050007190f2003041009061907090f070201c31a020501bd0a160a18050301af1120070a050301c0200709010e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110303080a01870a00,522) else (0x1c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e050301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b040633d41322070405073011010707060301f107030410050201f10707050b050201c807180139050301c901076001980711103806030185019f071804360603019f243503036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e021001870400,424)) else (if page<59 then (0x2ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f081806020804030d0b04110f080201b728080a040302b1070831040402b8081021090e060202bd10020601d60a0e0208071907032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f12070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f03050a0e02080719060401be060b27090807031f090101c0300807051d060102ba150901112706020c12200a181801870700,471) else (if page<60 then (0x2a5071110040407140d2804030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a310404019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070232d801e00e0b06052b07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3804041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c05030401ab0202082910070402d404200c040b030601880900,569) else (0x2b82b0c091b050102b81138030402c9300205150318090c0807051a09011a02b1182711070916080102bc1d38030330d60a0e021e0a070907090202d9010601e9201803040f060102d9010601e9010601c52018030402fa0e0907050a06010804032103090f18080202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f031d050231f002d6020807110f2101880900,413)))) else (if page<64 then (if page<62 then (0x1c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc02017004014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301204020214020101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c060201cf0828080706060104010102018b020002bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102f7010402f2010402ef010402ea010402e7010402e30c0222040101e130f602b00807020f070202bb37020402e3070908040202be1e02040289100807190503028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cf2e02080205031c018a0900,441) else (if page<63 then (0x1c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d018c0700,396) else (0x2008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918018e0800,406))) else (if page<65 then (0x2b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290070920050101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef400202103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101e007110f0a10050a080101c00f300302041f070201fb04030d040232af010340080801910400,386) else (if page<66 then (0x1c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302c3040216060111070201c0380601050c10070102b728070e03010f070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b937040c0414060102b9370414040202bd010602b8010602b43804060e1001940700,424) else (0x2a81d07030402ab2503080430060132d801e00e0a07052b070101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d09011010020101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d18060101970600,390)))))) else (if page<78 then (if page<72 then (if page<69 then (if page<68 then (0x818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e410701349101031808020233d001045b33ce1f030302b70718030333e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af1d0708043001990700,359) else (0x1e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e0403112707014001020420020103901e020101f90309020c0c0429080201fc03181028050210100201202004030160019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101fc03041e1f2106014001020401020220019b0300,420)) else (if page<70 then (0x2023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c20030618070104111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e0110806050429070101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c30019e0700,411) else (if page<71 then (0x2ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b7010202be32f95203011c02eb020220023e01a10400,382) else (0x2ab09020308200202021e0202041c020201f8070315040301ff03021318050202c007100c2005010c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c10012006020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0370303019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030c030c180419060201f8110106091711070230bb02c91f120707060101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e020238010308080202380103080602030101c03008060101a70600,405)))) else (if page<75 then (if page<73 then (0x1fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a0334050202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa02032d34a810030234aa010402b7010402a4070903025b34b202032d34b0020308010302be010402ab010840040110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f80721012e060134e301032d34ba02032d34b8020310010334b1010402be010402b709202001a90500,394) else (if page<74 then (0x1008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e0300709050102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070101ff05040118021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b00900441a940202441a9302020e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc010414060210010304083801ad0400,406) else (0x19907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b80900060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c01b10400,435))) else (if page<76 then (0x1010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101ff0301180c1906011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032001ba07003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e022001b80a00,462) else (if page<77 then (0x1e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c020208182001bf0400,352) else (0x20202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e02021801030808020218010308010302060201c70400,305))))) else (if page<84 then (if page<81 then (if page<79 then (0x2b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c020201cb0400,329) else (if page<80 then (0x102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b11805060401349c01022d33f3020233ef01035b33ed020302be010402bb18040201d40500,333) else (0x804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02022d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc0600,324))) else (if page<82 then (0x1ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e01e90400,308) else (if page<83 then (0x1c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f402990200,278) else (0x1ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c702c10200,278)))) else (if page<87 then (if page<85 then (0x195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b902df0200,278) else (if page<86 then (0x1870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019902ff0200,276) else (0x5701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c03a10200,225))) else (if page<88 then (0x3101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c03cd0200,216) else (if page<89 then (0x18d35f202005901012b35c9020001e101012d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013503f70200,262) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200,66)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5710 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5710, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5710,0x6c834d80b704f81dc0760370188074036011,29,0x83f2b1a49203800df71ba220f40ab0c510798157c2b000171b0e46c042083f02c6e58e84ac080613dc214441f0d28261c25dcb16840c⟩,
⟨5710,0x3641a6c133827c0ee03b01b80c403a011,23,0xb9cb27148c28fe083813d84d5107c589803400d400e4005c20603c8100c4c384f709772c5a34a094b04b1⟩,
⟨5710,0x1b20d36099c0ee03b01b80c403a011,49,0xbdf0c763b442e003612ad03b4c628833d2b1828bc857950208d852487370e4010763760a46148b01b8156417a85dd2c9c3a2825892961b0e58988d805c901a801c800b884123ec10301e40815100c208498709ee12ee58b46940851⟩,
⟨5711,0x34d811d05b01dc07c03b01c00dc050016,10,0x367819208fc006000b87c010a25234a59148b⟩,
⟨5712,0x353424a0cc052014009904401dc0d0061023005c022005,7,0x5b82090a9317be12c076d04b2⟩,
⟨5712,0xdd56c834d814809b02d814009903b819c0c203b01b80c402e011,31,0x333869b12131b7036d0ac595672ac859404778cab1084339400b94572c6e58e842091f612e8100840a8806261c27b84bb962d10a237606c3840c⟩,
⟨5712,0x1b20d3602780ee03b01b80c403a011,49,0x3430bfe0a205d70031019c31d0b28164f0178055029e14d329005484a4914b22c9a523ca46948b0560156417a85dd084633940340d1b0b920350039001707e058dcb1d095807902054403130e13dc2144488141118a459384bb962d⟩,
⟨5711,0x6c834d811d07082d80ee06101f00ec070037014007803a011,46,0x52f0cae10842d805d7018e15b4259c0f9854317a42da0294855f02b80f3013d8539032812bca3a14802a4251e0a3594b229ca593ca47948e291a522c2119626003001a003900170f802560b0f03c813dc25dcb168851⟩,
⟨5713,0x3641a6c070828013e09903301600a004601880b804e011,27,0x9dc13e0a931c9655a0a6a8c752b18528ca500eee03341b4c672801800d0005c68d91b010820fc0b1b963a23ec37606c3840c⟩,
⟨972,0xd9069b00ee03b01b80c403a011,61,0x14182ac828a476c0e4b21922a4c04e8c9214b4349821e0126193c31d4a59847e2ca238fc6ec08da095e29c05800b6b179e30381e602fa021c0bc0178964f22861810b280c5228222440b27085119ca361c68d945701a801c800b83f02c6e58e820607c012b00f2040a8806261c27b84bb962d⟩,
⟨2110,0xd9069b013e07701d80c403a011,40,0x4d82fd8a40054d291a55ac13d82e20b0e565426a8872111420f884591482c4c01a08d805c901a801c800b884123ec25d04f7130e1a5022683d496311b0e1f002060c5211360f304bb962d⟩,
⟨2149,0x1b20d3605f82ec11804c02000ee03e01d80d803e011,21,0xcae12b2218c432826c17a414a413d815c02201354211962600d0005c4f7141118a4226c4bb962d⟩,
⟨972,0x6c834d807701d80c403a011,29,0x10ac10762194a4015212a765234a4582f50bba20f8a08889a11360f306940d870b920350039001708180f2040a8821261c27b84bb962d⟩,
⟨2110,0x1b20d36027813203b01b00c403a011,44,0x18e832cc04c93d7152643608af13da2b4657f07328eda1b4020ecac595881b4242b07370e401bb033946c38d1b236058dcb1d084108184c382ee948b05ea01c81e409ee0b92035000b889a2822226c4bb962d⟩,
⟨2110,0xd9069b013c03b01b00c403a011,52,0x34e3a98ac40b430e000d741be8ddb096407cc549820e16d0019813d815c09aa20f862914110f52226844d84232c62361cb13001800d046c042083f02c6e58e820607c0100c4c382ee9480291a51d0a4702f500e40f204f709770b92035000b962d⟩,
⟨2149,0x6c834d811d070830416e0a9050026410007603800e006e031,21,0x91615262f7c60c8e651db431c441e0da11c802440b168ce528ae58dcb1d08412c9a52446ec0d87⟩,
⟨2149,0xd9069b049411d07082640ec03701900c405c011,44,0x2dc104854990c917be3b68ab4158c0d9a2108777019a0da612c862906a909004a5843280bc2c5a006000b91b010820fc0b1b963a23ec100840a880610424c384f7149f2964522ca4014d3291a37606c3840c⟩,
⟨2162,0x1b20d3608142c0148070032010005601d807c03a011,21,0x16604ea2ab85c38c740b5e0264209027c1526339403400171a3658dcb1d03c813dc25dcb168c51⟩,
⟨5710,0x364016007002000b0056028008003e01d,5,0x5c0170e18ec2d78c51⟩,
⟨5711,0x364024a10687202f416008f03a01c00c904c822010e07b02c015806201f00e8068028011,27,0x2ea82268be314ba2e385b485ff0bfa3c1086403431d4c371c1b08b7316f8593821196402c740f2040a8821261c27b86a68c51⟩,
⟨2110,0x6c834d809e01d80c403a011,70,0x1858d3614a82e7c5c385af14f43738738105814603b4476d0bdf2c9e480456788722b6a55a0ac6958c1cdc390074512960a78504462888651bb0150c0aa0851107c5408a6994802a5c5248b26948c291e5234a4594910ab20bd42ee84231b0e58e8a2b91b00b9203500390017108247d820607c007902054410930e13dc25dcb1683cc⟩,
⟨393,0x6c8023a0e006b035019c08002d01600a004c01d80e006e028010007401c006,11,0x170031d8b8d2a040624a46148b2c8058e83e00c51⟩,
⟨393,0x1b20d36038013203b01b80c403a011,56,0x78e0be8173818917ec4ef004f8b7327b42f7c6fc037d20b03b68797903e2b1224306d10da11ca636807370e4f252c4530a088c51084600606f214572360172406a0072002e21041f816372c7447d84ba03c8100c20844f70dd8081838fc6c390a8107c4c384bb962d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨966,0xd6369b023811104f81d80c205802b814009203b01b80c403a011,29,0x6cd033405b81e314d3034252c8a4f947328e2006042083f02c6e10303e0080610424c3817382f1079001c806a010e002e27b84bb962d⟩,
⟨966,0x3641a6c06c82640c203b01b80c403a011,77,0x12ed285228dc6ac164a29703338354942726aa48508e786d31b683bb876b15e62b14583cabd95762af055dc7dc037d03e60f1813e0a9321b031b063590c919ca01a0a2b91b02c6e58e842091f612e8100840a88061bb0103071f8d87215020f898702e2181c0be80c016260b92108c5e78b6b05e0219442883cc0f800f204f709772c5a03504ac0072002e24406388189⟩,
⟨966,0x1b20d3602640c203b01b80c403a011,58,0x57d938218d045488ab8fb82676509c9aa9201242637e48e78db81b683bb8af3958b2b7c56dcabb15692ace5594ab20eda078c2c00087163a28ae46c042091f612e837602060e3f1b0e42a041f130e05c430381780865031221441e607c0079027b84bb962d01a825600390017⟩,
⟨393,0xd9069b013203b01b80c403a011,30,0x9f48e7d1db455e06d08e54229020f094b0c52078c0b884328189215038fc6ec0d8701a801c800b884108181f0098709772c5a0f3041f0851⟩,
⟨966,0x69b043a0e106c82dc16009f04e0268076028,16,0xdd449209f48df71cfa3cbcabb0de41b0e25d08a19148261c25dcb16908b⟩,
⟨966,0xd9069b01c20d905b827c13809a04c00ec062011,42,0x6671214017a55ec9f60a931f6e20f46618ddb1ba246107771588078c05705ef842319ca005cb130d1b28ae46c042083f02c6e58e88fb0402100c20844f711431d1410306c39148261c25dcb16908b⟩,
⟨2109,0xdbde9b04940f804c02000e406802c0124070011,8,0x17a05702118ce5002e5898b1689ee⟩,
⟨2149,0x1b20d36092833e0a604c0168062011,35,0x2e38292850d0a1c20f46670a93243248506618ddb23083bb8ac5157b2af033946c396401a36515c8d816372c7421048fb040c08042018410930e13dc1354b13162d⟩,
⟨143,0x3641a6c08e038413006001d80c403a011,56,0x1e0024c829813b11832086cb2686ea2b1a2ed404792480e002f946fb8dd122aa455c7db8e7d10ca0f1817102f119ca515c8d805c901a801c842083f02c6e58e88fb03c8080420184f7027b09aa5898034001722863a282060d8722904c38845929618a425dcb16883e⟩,
⟨966,0xd9069b02200d806482dc14003b0188074022008,29,0x1fe2b6a47fc797958c2b101c006ed8de41b0e515c8d805c900e4005c42083f02c6e58e82060974079027b88a4130e12ee58b4845883e⟩,
⟨2162,0xd36092835210005f02e81700b0050027c138096,10,0x92411611bee568c797958b2b1037906c3930e⟩,
⟨143,0x1b20d3603840c003b01b80c403a011,68,0x255c34e46a90d5825e64bd88b096022b403cbc6e88eee10e4259c4b305431832157c07a051015260f185ef815c28e85200b26948f291c5234a459491011e422c8a40e8a252c31482118ce51bc8361c68d9457236058dcb1d05c9108247d820609740790100840a89ee10a209ec26a81892c4c01a000b9143107c4c384bb962d⟩,
⟨966,0x1a6c04c01c80d0061024810403a011,15,0x170c027804c0a280198209042319ca172413d84d52c4c58b40340017⟩,
⟨5711,0x24a11882f81740a004f827012c08e,6,0x88610ee1f7a3edcabd956f⟩,
⟨966,0x1b20d3606a01c203b01b80c403a011,37,0x14b82c9a1aa468486d319963bb890311fe1bb62a4c1e30cc31d0433946c38d1b28ae46c0b1b963a108247d82060402102a201898709ee12ee58b41e6085103122440638808f⟩,
⟨686,0x37afb2004c018408203700e806402200a,4,0x4d80ab8a42027b⟩,
⟨5712,0x1b2008c82d80ec06102080f8070037019007403200c,7,0x125017d0480291852c8a3f947e⟩,
⟨5713,0x118072033c11007903841b40d806482a414009f04d025810e0610100044018008,6,0xff0fb818d037249008ddb⟩,
⟨143,0xd9069b01c203b01b80c403a011,55,0x2a4c033165128e81534a47055f171c12c817d0bdf04d808fc107021b02b85940ada956a2aec5634ac61588078c2440638808f2286108c6c3964028ae58dcb1d05c901a801c8206097407902054403130e13dc25dc1e6083e10a209ec26a81892c4c58b40340017⟩,
⟨966,0x1b20d3603801600a904c024010005601f00ec0640280100074018008,39,0x2df0780063e2b1a2fb038005431bb6157c2e18b8e15262f7c136023f00cc0570a8114802918523ca4682fa1b0e01a000b9640236058dcb1d11f613dc1354b130c51252c50444bb962d⟩,
⟨143,0x6c834d803b01b80c403a011,53,0xfb9078e305817102e7091a52300d0948328fe51f804f88650436125028f8bb9078c422c745129622985044628808f04f613540c488510846361cb13001800d00350039001710820fc0b1b963a08181f001e40815100c208498709ee12ee58b41e6083e⟩,
⟨393,0xd9069b00ae03b0188074032011,43,0x3edc1be82e203e651d0a460b6b290251fc02608650436147c5dc84232c4c172406a0072079020184f707a92c62361c3e0040c18a44520845889a2286504444d808f107c4c384bb962d0a7209ec0340017⟩,
⟨393,0x6c834d803b0188074032011,25,0x20e032e5200a3c148d29160be80c4827b003001a006a0072002e0f20403130e13dc181041f0c521136023c4bb962d⟩,
⟨143,0x3641a6c01d80c403a011,23,0x31b076d0e4e1ce6376026a81892286422c8a40c522822226844d808f107c4c384bb8d872c4c58b4420840c⟩,
⟨393,0x1a6c02080e8062011,3,0x1dd81fb83f4⟩,
⟨966,0xda06082e81700b705802a41480a004e026410e040,12,0x13b245208760da02b4655a8ac595881cdc43ac4f70dd8⟩,
⟨967,0x3520c105f02e01600a004c8258110040,7,0x41804ec8ed02b4655a0ac5958c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨972,0x6c8347c0da06082f81740b805b02c01520a004f826410e040,18,0x9ec13be1f7a462894215761cbc5688ad009d91bf236e877703c728ae46c06ec0e3f⟩,
⟨1357,0x1b20d3607041d209903080c403a011,49,0x1473004807cc0b305c0082409f05ce0a9317be46288ff92841cbc5688ad0006828ae58dcb1d00d400e4005c5f28bf8079249201b687b7228a0f301e305c9236027449fe11f6081821046c385dd0b622528972962d2c3e27b80c4808f⟩,
⟨1961,0x1b20d3608741fc0e907303801bc0da06302b815208e04001c00c205a010004401c00c,25,0x63c2a082d3ca3a0d5d010a07ccb250aae082409f059f0cce1526493090991ff2be03394034001728ae58dcb1d0cc3⟩,
⟨1357,0xd9069b035009903080c403a011,63,0x51cc01201f302cc1700209027c17382a4c82c10cb17be3b406d215640f5235908a3854d239e3a407770e8200d058dcb1d00d400e4005c1ff8be517f00f246380dd81c7e43f08a58fd621d649201b687b7228a0f301e305c9236027449fe11f6081821046c385dd0b622528972962d2c3e27b80c4808f⟩,
⟨1357,0x6c834d809903080c403a011,51,0x8ca3901660b8007cc5ce041204f841605498ed021962f7cab40e5d2b1815341b687b7228a0f3071f83c613a237606c3806828ae46c0b1b963a0b9203500390017108247d8206161f17ca4ff05fc094a25ca17742d889ee0312023cb1683c9⟩,
⟨1961,0x69b04961a908883041600a903081600a002000f0064028008,32,0x228e4a346b208880c78452074504ae032e12c844d020f03dc5410a40147828e851cca38801800d0005c6f20d8723ec1774b168c702b285620ad1958b⟩,
⟨2110,0x358da6c0d483bc1b40c105f02f41700b70530258118070030816007803a017008003c01d00c803c018008,37,0x13b815de33385798b00270459282df0c0e16c00bc8178018e14ba5230a359620004251fca3f1484122007b8444128d19ca00600340de41b0e035000b95942b6e5620adf1589⟩,
⟨5712,0x2320e004001c80c205a02c014007802e010007803a01b00a003c018006,12,0x17002d2c2e0056205e00638a81948c28d65200a3f947e⟩,
⟨5713,0x1a6c10287d82020fe07b83980e407003201840b005002000e806c02e010007802e00f,28,0x2c9435746671507263218f09eb8b4b1784264c2e60197031c31d0a5c947828d654ec6728018002e2528972962d18e027b86b20d28⟩,
⟨2110,0x3641a6c0d482e016e0b0053025811807003081600a004001d00b804001d00c803c018008,50,0x5c384ae0b80158817815012916594464f141828685124445020f03dc59406b21147107c00600340de41b0e58e868d945701a8005c2a793fc17f031c0aca15fc2b46562c2da877e1f8245143db961f0bba16c44a512e513dc58b4ac4037d⟩,
⟨5712,0x1b20d36092c35211907783041600a904601c00c205802800e805c02000e803c018008,47,0x3d509dc1213199c59285798b0005e416f8607114705e0359052e948c2ca00084a3f948419ca00606f20d872c74346ca2b80d4002e47d82a793fc25ca2fe02ee85b12c5a31c0ac695b72b1056f8ac495a32b1616d43bf161f⟩,
⟨2110,0x1b20d3606a40c205802800c403a011,49,0x83e0964226810781ee2ca03e487e091450f4a1edc371077e06da0df40f987a9084637906c385c901a801c842083f02c6e58e88fb040c07fe587c4a512e50bba16c44f70189011e0f2413d84d50a9a5898b168068002e5620aa71589⟩,
⟨5712,0x1b200d483801b40b805802a413e09804381840a2011,27,0x37b4721941d213e4ca499c0f0426ce3a9878012011bb62a4c5800df80824105c5b98b7c0846515cb1b963a2b1a56d4ae8958c⟩,
⟨5713,0x1b2003081680b2019,3,0x2e1c28e051f⟩,
⟨5714,0x1a6c10401600ac02000f0064028008,10,0xcb820f03dc51e4a3f801800d0005c6f20d87⟩,
⟨5714,0x1b20d36092c1d20a903801840ac02000e8064018008,23,0x332c90311fe1526059801196521a1259342e000e4170e339468d94572c6e58e806a00170b6259445fc162d⟩,
⟨5715,0x34d805802800f40740310100074032011,13,0x1f328e80db4a40877604381e4049d80d400e409ec0340017⟩,
⟨5716,0xe003081700b005702800f004001d00c8050018008,8,0x95c18e8107950229005230a4682f0⟩,
⟨157,0xd9069b023006102800c403a011,72,0xd5c2d480cc818e13720db42b101f318ea5410aa2947628d6527c0b394d429aa5358a6914d1013a0f0c5498ddb0e0012bc25604ae1134141010782b603dc02f867280181bc8346c1f816372c74153c2d88cc30b8c5950b2996521d0420f842091b023ec361c1ff840c2ca22fe013d806809aa1534b13162d18e027b80c4808f079201c806a0017⟩,
⟨157,0x6c834d806102800c403a011,35,0x332c90311fe1a122a4cb26804f290802746618e82107c33946c38d1b28ae46c0b1b963a108247d820603ff04f601a000b965109aa1534b130bf813dc0624047962d⟩,
⟨157,0x3641a6c03080c403a011,45,0x14842c9a07b8684889a19961c0090311fe1bb63a08549965008240274b28827b09aa153463803c919ca589803400171bc8361c68d9457236021041f816372c7447d820603ff27f82fe02ee85b113dc0624047962d⟩,
⟨1357,0x36f80e906482a40e006a,3,0x332c90311fe⟩,
⟨2110,0x6def699a6cd1f06a02320a905202200b004901c00dc062028,24,0xd52217047788ce1a6c48403dc1424194c1b888e786d31ddc1c00b269484296451f8a9594821d0421048fb0d87⟩,
⟨5714,0x364011905b01d80b403e01b809804001d00c8030010005,15,0x295400d02f0170e1a7c42d04940d5211e806a14b228fc5230a3f8500⟩,
⟨5717,0x6d3364011907082c015207702d00dc06602000e8030010005,14,0x46d0b7f194c2954100001a05e01a7c42d0d1b01a851f8a46147f⟩,
⟨5717,0x6d3364011907082d815206802d013809203701880bc04001d00c8030010005,18,0x42101a5020c2e1c24a04772caa594835f07b800302104a5914cb28fc5350a408500⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5717,0x1b7bda66c834d824b08c83a416c0a9030013809804901d00dc06202000e8064018008,34,0x5f112100a04302c6470c7515c20bc00b381660b6a00843bf165515ce4a586728d1b01a8005cb0f93fc17f058b4628964d290853e0a46147f2a5652086618b44⟩,
⟨5717,0x1b7bda66c834d811907482a40c0058027013009204001d00dc06202000e8064018008,37,0x8e72630359069b116a13ac4864ad2156b2af655e8abb8df022905954a2b884123ec4ff08bb094a25ca5934a42152b290445486288df8168658e86c385dd0b6227b8b16964a⟩,
⟨5718,0x1a6c070833c1820b0054827c080036,19,0x4a344f288882b485658abd15781be0422c8a40e8a113447d88bb162d13dc45486fc0d87⟩,
⟨2110,0x6c834d81a808c83c0152070030016009c04c02000e80620280100074018008,42,0x60c91471144395841f0dba21b2376026a965519963338b13161f17ca4ff05fc11761526153474111b023ec361c684964d2908515c68d8ce52c6e59585a1963a18a217742d8894a25ca27b8b168841⟩,
⟨2110,0x3641a6c0d404640b00510188074022008,42,0xa0d09d82422483c98a883e08220314549854d19863a086728d87236001c800b884107e058dcb1d11f608180ffc9fe117618a202744a512e52c5a27b80c4808f29a85204684964d2908515c68d83db⟩,
⟨2110,0x1b20d3604640b00510188074022008,52,0x160216fc9cf02f02cac226c2dd88e71ab0592896b8cce18324c6098a8d6422ca2760ad196082b14562cac4083e07b63394a2b80d400e4005c42091f608180ffc9fe05dd0b6245d8628809d12944b94b1689ee0312023cb269484291851fca959482⟩,
⟨5717,0x1baad9069b040a1480a203981820b005482980e006703001600a8050027813008a040,22,0x4ec0c1923662b0c661816e148429a86478ce5002e515c8fb13fc25ca45d86288b7f1a362fe04f7162d⟩,
⟨5719,0x364011907303841b40c105d02e01600a003801a80cc040,13,0x9d8262a50686658c9e194c31d0a3f0d092c9a5210a2b8d1b⟩,
⟨5720,0x1b20d3604640b00310100074022008,78,0x8c712f624564c54a0e95ec2b1227948b289de1e7a46cc77707040a9a376c5498a5202ca5954b2b8a5505e0080052e91450b6a04843d2818e00421edc371077e06da07cc67280181bc8361c8d800d400e4005c42083f02c6e58e88fb040c07fe587c9fe05dd0b6245d8628809d12944b94b1689ee0312023ca35947e2918531ca3f94d428e85204684964d2908515c68d883e⟩,
⟨2110,0xd9069b02320580188074022008,39,0x2a4c027854d19863ce486c867b2cb020f8684964d2908108c67280171bc8361cb1196242c4c346ca2b96372c74210420603ff17ca4ff05fc117618a202744a512e52c5a27b80c4808f⟩,
⟨5720,0x3641af2d1f03a41c20da06403041740b805802a414009f04e026410e040,32,0x20b04f04820907e28524a509aa91cf1d204a108a590fc24285804af48dba1ddc36e0ab415640798366c72e8da3078c436471f8dd828ae46c087589ee⟩,
⟨5721,0x6eab641a6c08c03a41820b005482400e006002c010003a008,44,0x199c2f8890a088610c427788a40e8a183212c844d00f4041e07b833d84d52cb02a4c2a68ce52c4c01a06f20d872c6e58e82e480d4002e47d8b0f92e517ca4ff05fc05dd0b6245d8628962d13dc3424a2b8d1b⟩,
⟨5722,0x35e419807903841b40b00548280132087,3,0x368c86c8dd8⟩,
⟨5721,0xdd56c834d80580188074022008,35,0x141005f04d52cb430644ec15682b14563074116590846339400b8d872c4c515c8d8084123ec10301ff8be527f82fe08bb0c51013a2528972962d13dc0624047883e⟩,
⟨5723,0x7f03a01c20da06b030417c0ba05c02dc1600af0548290140096047021c080036,14,0x9eb9434262c22284ec0fc12b285804ac515881e7a3a086f20e8a⟩,
⟨5724,0x6c802900e905481e00e006a02c014008c008,10,0x68312030a9a2a4c13c0cc31a36515cb1b963a⟩,
⟨5715,0x1b20d3602600b00500188074022008,61,0x15761f765620b2d8e822cb812b05e10b870f6e452052a836d06fa12c800f889a05e014100f9820f056c07b8b2980be0cf613542118ce52c4c01a06f20d87236003500390017108247d820603ff2c3e4ff05fc05dd0b6245d8628809d12944b94b1689ee0312023c41f14772922535cb269659⟩,
⟨5720,0x3641a6c07083041600a904f8270132040,22,0x90096581b363ce486c8dd81bc8361cb1196242c4c515c8fb10eb2c3e4b945f293fc17f045d8b1689ee⟩,
⟨2110,0x6c834d80580188074022008,56,0x2b1a1c0078013611bb62a4c5ce041114aa2d0c178001f2cac22685be093b056c07b8b2980be29225934b2c883e00d037906c391b001a801c800b83f02c6e58e88fb0be527f82fe026a96260cf65960628809d0bba16c44a512e513dc0624047840c10821724b168423⟩,
⟨5715,0x6c801d20c905481e00e006a,5,0xd062406153468d9457⟩,
⟨143,0x1b20d3600c403a011,58,0x17805bf0b7652446ac964d160030648b2935713b0568c780158a2b163cf474116531bb614942980bdf107c09ec33d84d52cb045d8628809d0bba25285f285b117f04b949fe09ee03120ffc04791f6081821042118ce52c4c58b40340de41b0e58e8a2b91b00b9203500390017⟩,
⟨157,0x69b044221d0fc05001f20e807083681b00b801d00c003a019,8,0x12944b9426f930e262c3590961162d⟩,
⟨2110,0x6c834d811806002400b40590100074032008,11,0x2e1c5cf021b09c41a802d885b2261c035000b8539⟩,
⟨5721,0xdeb6ea73a024b0d485c01c20da06082e01600a9038813c09a030,14,0x5a987ec1aba356098c0d6422ba27608bb12e514745628ad1958b⟩,
⟨5721,0x37ada6c10807e03521700a004601e00e807083681b00c105802a40f006002d013c09a03a0180074032011,18,0x48089b01303148b2c8cce1a722f8804e8ce5002e5898b1691f62b1056241dd964d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨3066,0xd906bcb4d823006d03241600a902c8074032011,53,0xb8704362e7828282f00aea2560b2c883e05ce2d0c9cf0b002a3c530ca40148c26ba4d649ab947428ea51cca39147718a208082981651077609ec21180682c485898b16963a01a801c800b808f2c0e3a08900945723602df07800bdf1bb6361c8fb0bfa⟩,
⟨779,0x6c835e5a6c0fc06a41d00da064830415209002c807403000c,36,0x2c9a34d8a48830b05f429505cf8b9d173841607688e401d144a589611411146013605679589137e55a8ac415682b1847d86ed8c51215e39746c3945717be1354b13162d⟩,
⟨779,0x6c835e5a6c11803681920b0054816403a011,49,0xf8526783e8c90f8e8f1d1228aca0e905820c037b47688fd51c7e4b948758fea261c0c2c85789bf1cba13545fd04232c4c58b42e48072002e56d8b038f0017be376cac5956a2b105538ac495682b005630741120128ae46c08fb0d87⟩,
⟨779,0x3641a6c11803681920b0054816403a011,44,0xfb6285049e8e5d0988130c26a827b040451d0a79948e291a0bc417783c80b7427b82e28bb917482f941858b7c1d043c00900842300d05890b13162d1a36515c8d800d400e4005c04791f617be2b3c6ed8d87⟩,
⟨2495,0x6c834d81a80cc03a41b40c905802a4132059,27,0x2e7c5c3965317842fe062d93bf2822314482c10af1da23690b168ce517be4800a2b8e441ddc47d894b07001bb6361c8d8076c⟩,
⟨3066,0x3641a6c12583681920b0054816403a011,56,0x25ae4c608ae91471b7402f041f0042290851dcb268be22ca63144298165117ca43b05fc12e52c3e43ac2e4808f2ade5694901929619a64818672960b2400515c33d842304f601a000b850009aa26fc79e91f61bc855a4b13162d11341c00ac6830b1bb6361c8d8076c⟩,
⟨686,0x1b20d3603681920b0054816403a011,30,0x69b164d0a520ab862909ee17f413544df8cd311344a5890192060e003cf4ac695690616376c67296262c5a01a000b8de41b0e46c03b611f6⟩,
⟨779,0xd9069b01b40c802c8074032011,44,0x185030645a18b7c03fa07e8101015428e85200b26929611365238a46949118a44c384f70c5105e2171428a85140a4a0eec29c842319ca361cb1216262c5a515c06a0072011e2f7c13e0a932c6e58e80340017⟩,
⟨2495,0x1b20d3609281b40d805802a4132060,10,0x7370e5d252c42bc6290c512c5a361ca2b91b0⟩,
⟨3066,0x1b20d3609281b40b0054816403a011,23,0x52301789472155c05284df83c813dc108c2e480d400e4005c0478bdf152658dcb1d04d506160ab8b13162d⟩,
⟨5721,0xd6369b04961e007083601520a705001800820370180074022008,23,0x45486208b4316f830380fd020a014651d0a4614c22980185045089a814740f202dd0072002e17742d8962d⟩,
⟨686,0xd9069b01b40b0054816403a011,39,0x59604a516591134578c3800eee1b3639748578c510bba2ab82d88bf812ee4b948758bfa1bb01354185827c15260ab85ef8d872c4c58b4034001728ae46c0b1b963a0b92023c3b611f6⟩,
⟨779,0x3641a6c12583681600a904c818003a011,40,0x2cb02528b2c827c1526226890095e30e003bb879c8d9b1cba42bc86c8dd800d0005c6f20d872c465890b131457236058dcb1d05c9011e1db08fb10eb25ca25dc5f28bf80bba16c4b168c51⟩,
⟨3066,0x364014803b81a00ce05a02480dc032005,4,0x20c2e1c53a08da⟩,
⟨5720,0xd9069b02320e106d03041740b005482800e00660200050018008,9,0x200024c595c63a0ce5002e346c8fb147e⟩,
⟨5714,0xd9069b04960da05b02c0152060024810003a011,41,0xbfa19565960b29036e08260dac0f90202030a51d0a6a146b290251f80f7089a003037906c3962401a801c804782ae17f016c433d842304f61354185962600d0005c8bb094a12ee4b94b168c51⟩,
⟨5721,0xd6369b02320e106082e016e0b0050010006002000f0044018008,22,0xabb15a01be027948a9124816860df43e601fa03e40614a3a146b290251f86c38018002e45202ee962d⟩,
⟨5714,0x6c834d824b06d02c0152060024810003a011,55,0x5954659827618e812b00b3016502ce065ca69801a298e51e0b26947328e451c4a3b81fa08222d0cb2b020f056c07b8b2c8e8a2ca4339400c0de41b0e58e868d80d400e4023c8fb02ae0bba16c433d842304f61354185962600d0005c8bb094a12ee4b94b168c51⟩,
⟨5717,0x3641a6c06483041600a9050027c080036,17,0x888251a56504ec95880e081c0084591481d142268a2b91b00ed847d86ed8d87⟩,
⟨66,0x6c834d824b06d03601600a9030010003a011,60,0x25ae0108b0593180a9a48008ae91471e7a5694780124816f81f3010101851a124a58a3a146b2c9a5964a40947e290807b8b2a8ddb152659488bb094a19ca00606f20d872c48346ca2b91b02c6e58e8039008f23ec0ab897289770bba16c4628867b084609ec26a830b2c4c58b40340017⟩,
⟨5717,0xd7969b04960580208074032011,9,0x147401c65204047022c084609ec0340017⟩,
⟨66,0x1b20d36092c1b40b0054818003a011,17,0x13c526c24d8c54980422ca4595426a830b18a25898b1b963a055c2f945fc162d⟩,
⟨779,0x6c834d824b08c83681920b00548074032011,31,0x3a082a696500836080868494742c9a5204a42042319ca361cb1216261a36515c8d80072011e47d82ee85b12c5a0f2463800420a7209ec0340017⟩,
⟨1961,0x6c834d824b0d483681820b00548074032011,22,0x3d482022ca0108c6c396242c4c0350039008f23ec0ab82ee85b12c5a0f2463800420a7209ec0340017⟩,
⟨5712,0x1b20d3606a02220b005481840b002000f0064028011,27,0x2a4c6ed83c30e0012b00cb889a041e07b8a69948028f051cca3880181bc858dcb1d076c04f601a000b8cc31d0446c08fb0d87⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨779,0x3641a6c12583681820b00548074032011,33,0x504017c594c1858a93083602ec10116501d041ea413d8539084633946c380682c485898b1691b02c6e58e82e480d400e4005c04791f6055c16c41e48042⟩,
⟨1961,0x1b20d3604401b40ba05482801360990308074022008,21,0xf001b3643205498b7c0176080821196242c4c58b4b1b963a0b9201c800b808f23ec0f246ec0d87⟩,
⟨5714,0x6df3641a6c06d03241740b00548280132070,11,0x3ce42a690c819ca37906c396232c485898b169457⟩,
⟨5721,0x3641a6c10485200d005a02c0140092008,10,0x5320b8718ea05980b3827304f0339400b8d1b⟩,
⟨1961,0x3641a6c12583681600a90200074022008,49,0x131a199c35605f10d3913b0397cac50e821586330cb2c8412152659480c00d0929a65230b26947328e451c4a3b87a90846339400b8d871a36515c8d816372c7417248fb02ae21d62fe002104d52c4c130026c030b129425dc972962d⟩,
⟨779,0x1b20d36092c1b40b0054810003a011,35,0x3a50a0e8d9b1cba37b48640a9304f81ea47eb03cc078c38fc6ec04d809aa0c2c4a50d872c4c01a000b9457236058dcb1d05c923ec43acb0f92e512ee17742d8962d⟩,
⟨966,0x69b01e40da06c03241740b00548280136099,11,0x480479c8d9b1bc8588cb1216262c5a47d86ec0d87⟩,
⟨972,0x6c834d824b11803981c00da06482c015209c04c8258120041,33,0xf8526783e8c9120e8f1d1228ac82c10601da25600ab4154e2b165630ac495881d04507478012012b6c46c08fb161f1bb0361c1e310c825ca58b48759457⟩,
⟨966,0x1b20d36092c1b40c905802a4132090030810406001d,28,0x298a59342db8d092ca6153479e83cc1bda3f541e310c819ca379068d9457236017248fb10eb25ca31c071f85dd0b6258b46c38c5b⟩,
⟨66,0xd9069b04960da05802a403a011,68,0x36059c0930c8e1e78334c6ac0be21a724ce086a8ed12ad04160ac60b9c1e7a3a085ce8b00198616dc17d010e03005964a61948c2c9a534ca3a947228ee0454209014a04f82a4c1e30e3f1bb01354b2a830b079201082ee8be50b622fe02118ce52c4c58b40340de41b0e515c8d816372c74172406a0072002e023c8fb02ae⟩,
⟨779,0x1b20d3608c01b40d906082640c2058024810403a011,49,0x12ed26344e6c6670d5805e44f385f10d3917382b0c6070b9d16002f94b2c82f005f404380c002f129a65230b26947328e451c4a3b8c5b082405282118ce52c4c58b4b1d0d1b0b920350039008f0b740f2013e0068002e584c86a9457⟩,
⟨779,0xd9069b04600da06c8304132058024810403a011,6,0x9e090cf219a31441859457⟩,
⟨779,0x3641a6c06d03641600a904c812403a011,30,0xa4602f128e42f940a5165a282231488bf12961cdc5634ab4830b0846361cb13162d28ae46c02e480d400e4005c04782ae261c0f204f70042⟩,
⟨779,0x1b20d3603681600a904c812403a011,44,0x252c3900a088ed1215e55a072e958c20b03a085ce0cc3173a59645f282fa05e2534ca46147328e410480a509bf061637602118d872c4c58b4a2b91b00b920350039008f23ec0ab81e409ee008409f00340017⟩,
⟨779,0xd9069b01b40b0054812403a011,43,0x3024180003d02421dd817602351136061462901f603fa02ec17102f105ce51d0a46148528d65208a40947f28fc01300ae030b04f8108cb13162d003001a02e480d400e4005c04782ae0b740f204f70042⟩,
⟨966,0xd36092813005802400c003a011,46,0x5bc8a76149a0c000908b6a00421dd828382ec005c06140fb01fa04040b8817882e7298653bca3a148c290a51ac0261482290251fca3f027b02b813542118ce5003001a0b1216262c5a172406a0072002e16e81e409ee⟩,
⟨972,0x1b00b805b82c01520a404c8250110087,5,0x15681da256307200e6e⟩,
⟨1961,0xd9069b049411c06d03241600a904c808003a00c,28,0x1e003cd89ab90ac28224a581e6105817382c002e00be5021c0bc01788de42c7446c006a001723ec4c382dd09ee1bb6361c4df90c8⟩,
⟨5714,0x6b1b4d821d068832414c096044007c02200f,8,0x2680069c5a1837d06ba361c00c0017⟩,
⟨66,0x6c834d80da05802a403a011,47,0xb80a3a16521c803a2894b05dd28222df085410af1e003974ac40f3d1d041534684964d291c52443d48c5b137e43201e30ddb15260c2c1e4130e13dc0108157162d19ca37906c38d1b28ae46c0b1b963a00e4005c04791f6⟩,
⟨686,0xd90674013c061028010406e03000e804401c00c,10,0x17d034729185248a39147105c00f202f685dd⟩,
⟨779,0x3641a6c06c02dc1600a904c812003a011,37,0xb431b8e0d74b2902ae14f422042ee8c51145e42a08578e502b6c50608ff8dab0dfe3900745145700e4005c047876c1bb628a454996372c74361c4f713cf261c4ff0021162d⟩,
⟨1791,0x6c803320c905c02c0152087,7,0x3a08ac591ff2ace5590a2b91b0⟩,
⟨779,0x1b20d3603601600a904c812003a011,37,0x35d16860ab873d0a7a2b6a50608ff958c2b1017746d20e4b21585044629089a252c0c2c514945700e4005c04793cf13dc4c389fe00422c5a376c37f8a932c6e58e88fb0d87⟩,
⟨686,0x3641a6c10e832414c09604401840a004101b807c03a011,14,0x7530b43034e0d741be82ae0c0858b46c380182c7401c800b808f⟩,
⟨1961,0x6c834d81a9070036c1920b80580298140096044014003a011,31,0x183404c14c328e851d41700d6406fa21c8797914c0bb217741570de41b0e17240390017011e0f204f70c5111364a58a0893fc2c5a562cabb1588⟩,
⟨1961,0x3641a6c06c83241600a9050026403a011,52,0x24c00cc63a147228e232cc0f9141805284ca452e8df806fa3c100d80b001d4c105c5b98b7c0f5238bc2118ce5003058e868d8072002e023c1e409ee1bb61bfc8fb0c511d1439008ff958828ae56d4ac60e6e252c504486493fc008458b46c391b0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2162,0x6c833a011104f0184082037010007401c00c,8,0x5f40d1ca46149228e451c42f685dd⟩,
⟨686,0xd9069b01600a904c812003a011,64,0x2c9a524469b015f14282da814301f210e43338931141826520df478201a716003a9820b8b7316f80ab82ee8a3021501ea4afc15b523fe5628ac615881c8039b874512961136316ca088c51219443245ef830b08463394b13001828ae46c00390017011e4c381e409ee27f80108b168ddb152658dcb1d0d87⟩,
⟨779,0x69b03c00e106d836014009e04c02400c00300100074018008,17,0xb7c04043100a3a0d64290208d40aa05dd002e5890b1309ee113631489fe162d⟩,
⟨686,0x6c834d80b0054812003a011,54,0xa46147205c407f88348f2f0bb2422c8ab91480c080c2cada95e223fe55d8ac5958c2b101c00505129618a431445ef965104f60f1826a82ae1bb62a4c211962600d037906c39457236058dcb1d05c901a801c800b808f0ed82fd898703c813dc4ff0021162d⟩,
⟨779,0xcf83781a00cf06502e01600a9053029010e04e,6,0x5970eee2b8c5628abc9578⟩,
⟨1961,0xcf03841bc0c105b827c11c087,3,0x37c08a19148⟩,
⟨779,0x6c834d80b0054826003a011,67,0x2fe82468b8718e8292051f816602ce0d98a6a05100042036c06e1483290251f81ad84900bda05502ee87a906163a289d29380252c226c5a1837d16f82c006290c5103f407c810100ad0176140c08d84d5084633946c396242c4c58e868d91b00b920350039008f23ec2fd898703c813dc4ff0021162d04f80ab80340017⟩,
⟨1060,0x1b20d3603841ba0db02480c0040011,13,0x14740c4a52385800424272a108c6f20d872c485898b16963a⟩,
⟨5722,0x3ec0fe07c03dc1ac0c7,2,0x9a913d7⟩,
⟨5723,0xd36027813807202c014009204601f00c0058028010005002200c,26,0x1a4035b0d9a32a43790ac3157c1dd813b827805ea534ca46147328e451c4101042319ca5890b13027c00d0005c2ee962d⟩,
⟨432,0x3641a6c07082dc1600a904f023803a011,57,0x13a5168631102088b7c2cb61e9490f8c7124a04a6851c89b21c74393cb2d115e20bc43605ef8a752b285688b0095e31da03b680d80e531ca8368472a8da01c800060b1d0d1b0b92035003900170ed847d89ed8dd81b0e42b0987030b08480ab81e409ee27f858b4021008f⟩,
⟨5723,0x1b20d3609281c20b604f012403a011,24,0x180c0bc01ae14c3291821c8a3a94720294314844d1296084658982e480d400e4005c04785ba079027b82ee962d⟩,
⟨45,0x3641a6c07082dc1600a9030807402200e,50,0x6670d361eaa4a685618cc316003938b2c802d18d8316c2090ce51bc858e868d945717ec16e873711b017be436076d0e401b4242b09870dd81b0e0c2ca3894722c9a51dca69947303e401c804783c813dc4ff0021162d04f80ab80340017⟩,
⟨45,0xd9069b01c20b0054827803a011,63,0x34d86670ac3157c59649d08b7c18884e947e612501c9c359030985ed1142226c629002d2986534cb26947528e651c8a38947703e443605ef837d2aaa578c76d01b01ca8368472a8e402cb61090856042319ca346c039008f17ec4c382dd03c813dc4ff0021027c055c01a000b8dd80616361c2ee962d⟩,
⟨45,0x6c834d80b0054827803a011,55,0x2b9013b8300024229d43bb010e03000bd40d3958806b60df4a69950f291839007370e8a10e451d4a399472252c226c62d841202942ab8a088c51005a17742119626003046c02e480d400e4023c5fb05ba079027b89fe00422c5a09f01570068002e37601858d87⟩,
⟨432,0x6c834d80e005802a403a011,30,0x306809829863590a3a14751c9c4a5844d814a229850446288423002e361cb1305c9011e0f204f702ae0c0842a0016930e27f80108b16830b⟩,
⟨1060,0x9281c20de05b82c015209f04c821c06001d00a0044018008,15,0x51d0a4701f205c40df483487a92af039508a403c813dc38fc854130e⟩,
⟨45,0x3641a6c05802a403a011,36,0x180c1834178009829865230a3a147528e40528629089a252c10908ab81b00c0800b4185827c055c0f202dd09ee27f801082118d872c4c58b403405c901a801c800b808f⟩,
⟨66,0x69b04cc24a0588124060028010007803a011,16,0x5c251d04ba014a0e3216e8629130e13dc108cb13162d0b9203500390017⟩,
⟨432,0x6c834d824b08883841800a904f812408203c01b80c0040011,43,0x4d408a70d9f188a1edcaf195b01dde26a03de8d64181c366c72e86140c20028c86c90af1bb0530ca46011b28ea51c800b8d872c4c346ca2b91b023ec2b3c30210eb2c3e4b946380be517f04ff0b1688a1⟩,
⟨686,0x6bcb4d824b07d83841bc0d0054827c13208e,22,0x96b13081f7a310462195762c1a578cab20d9b1dc843648578e3f1bb0361c8fb10eb27f84b94b168c70⟩,
⟨686,0x3641a6c07082d815209f024808003a011,38,0x29285b809aa0ab88a90b4306fa2df00fd01f200de08280d808a10b742f94373071917f025dc97293fc0084226894b04232c4c58b4b1d0072011e1db00168acf04f801a000b8604⟩,
⟨779,0xd9069b04960c80208074032011,6,0xb2a852517ca2fe09fe162d⟩,
⟨1060,0x6c834d824b11087802200e1053027c110049020808003a011,33,0x139318824ef47558d8b22a42d0c1be8b0016f807e80f900ad0414361cb1d145700e4023c13e0068002e31c085790d909aa0c2c567962617ca2fe09fe162d⟩,
⟨1464,0x1b20d36092c4122050f0067829014007083781b00c005b828013e06802e81240820300100050018008,28,0x6aa2d0c1be8165176c29b873f0fbd00342e1c4d906a0173c188c30f16591ac82df06228c41002e361cb1d108b17f058b46380c0e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨432,0x3641a6c125838415209f024808003a011,61,0x14092864222887e115a0b70028ca6194d3291806c0a3a947328e451c4212121919865650abb16012bc636c4ab295641b36397477210d9215e376026a830b0b742f94373071917f025dc97293fc21d65898b16945723600350039008f0ed847d80168acf04f801a000b86041d14361c84582ae⟩,
⟨66,0x1b20d36038415209f024808003a011,56,0x277a4e549ed0c441cfe57788c515962aec55e0abb8fbd185045485a1837d16f82c000fd01f2040402b4a3a0098251425d06388a2c0e3228cc519004225064c384f701b021163a2815704231b0e5890b13162d2c74515c8d80072011e1db08fb002d04f801a000b8604⟩,
⟨432,0x1a6c1250840162028010007803a011,5,0x9740e3202609870017⟩,
⟨66,0xd9069b015209f024808003a011,66,0x6b212c20c20581843615682aca559076890ce20b02e702e00be21c7e281c0518cce02aa1b9838c8be523d425dc97293fc2c3e06c05618abe1986596455702f12986534ca40148c2c9a51d0a3a947328e451c4a3b8412029431440210604084633946c396262c5a346c2e480d400e4023c3b611f6005a09f00340017⟩,
⟨686,0xdeb6c834d820910285802900e005482640b404900f8074036011,48,0x21bc357472f9588142c3bbc69b164a1586330c2b1128a1d143338b2c85fb252c316c55702fa082450446288ce51a36515c8d811f604f801a05190a3323ce1c643b60a2c261c00b44f7164d05c452302d8807201a8005c6ec0d87⟩,
⟨779,0x3755b20d36082440a14807803841b209902d0140092008,9,0xd36199c2b0c55f165921b02f7c6728d1b⟩,
⟨1060,0x2000e106f03701b00a004c8258110060,4,0x2bc055986228eda⟩,
⟨1464,0x3755b20d3608744122050a404001ee0f007083701b60be05e02ec1640a004d026412c0880300168092011,21,0xb40168650d02088b7c27ae596818590d808484fdc9c310de27b658e813e0068002e570cafe10df⟩,
⟨1464,0x3755b20d3608744122050a404001e00e106e02f81780bb05b82a414009a04c8168092011,26,0xa1913d7281a4f7477791ec0848397476d10d10b7031c4488107010f8437cafe159428ae46c08fb0dd81d144a287200d87⟩,
⟨686,0xd9069b02220a9024808003a011,56,0x274a2d0c622041108242df05f2830b21b23b68aef15640b703900b2d82ae1bb0303808d82f005c40bc4173950429a65230b26947428e651c8a3894771b0e5898b1d0d1b01a801c813e0068002e4a0c2dd0a321466479c38c876c14584c3801689ee0b621774021162d⟩,
⟨1464,0x6c834d820903801680a204c02480dc05a02000f807402200f,32,0x29820d702450c0911b42e1c5720c7506c40d9851f8166148e296417802e700340bf4a87948c19ca346c06a0072011e09f003405ba13dc16c40908017⟩,
⟨5724,0x20c0a4051810207003001740b404e02601240780300168030010005,15,0x9c00d28c90191e05985cf0b9d15c82b8460482fe2a2053e400c0121⟩,
⟨5724,0x4181480a302040e006002d013809804901e00c005a02000e8030010005,4,0x5e05970a4680d4⟩,
⟨1464,0xd9069b016e07003001680a204e026012405a02000f807402200f,46,0x6758ae4087a0bfca8886c6291c1ab017387b006cc17f0245049b11b42e1c63b0a48147e05980b38a47003659701ae151529985348a6005b819ca346c06a0072011e09f003405ba06b6228444d8c5213dc16c40908017⟩,
⟨66,0x6c834d80a9024808003a011,66,0x72c90d80446484069b0c8e1444332c57201671a120bfca88801b290059341ae148e291a524417782f117722e902dc01210db6226cb2d835b199c314862881fa03e4080805681fd01760ab851611e70b744c384f705b10bba010813e04232c6233946c380682c485898b168d1b28ae172406a0072002e023c3b6002d⟩,
⟨686,0x1a6c10888342200c1058815009003c01800a004001f00a0044018008,17,0xa591484293800d82ff02421b6c1ad81f20404108cb1880172c485898b1694c8⟩,
⟨1241,0x6bd34d824a11886a01b00a905001580a8018,11,0x2e3482c04d91e6c55a46f20d8723ec1354b13162d⟩,
⟨686,0x1b20d36044015205b010007c03a011,44,0x6ba2d0c170135916f8504494b0a881e00136472e90c809aa09ec157148e291a0bc45dc8ba417ec5898b1680682c80515c06a0072002e023c3b611f61bb62a4c02116372c74361c2dd0a2c261c00b44f705b1⟩,
⟨1241,0x6c801b40d806482e01520a004c821c0b4054,17,0x141d26583a2c7828eef1b7e4804adb0f3620b02e7072e8be51bc8515c8d80ddb⟩,
⟨1464,0x6c804942300d404401b00b8054821c090030010007c02200c,17,0xb4306ba4d64170141116f84a587848dbf15104804adb14571bb62a4cb1b963a⟩,
⟨5320,0xd9069b035011006c02a4132057010007c03a011,42,0xb268d09090e2edc50a054d2ca6316c7778c520bda3910259129610f83b6873195992ad216e06728d1b28ae46c00390017011e47d86ed8a93008458dcb1d0d8714661c643b60a2c261c00b44f705b1⟩,
⟨686,0x6c834d811006c02a4132054010007c03a011,37,0x35d05c02d0c53d0e7a18a4504494b0e632b6a55a0a0c11ff2b185620a640a29279e1364a2b8072002e023c8fb0ddb15260108b1b963a1b0e28b0987002d13dc16c45c382ae⟩,
⟨660,0x3641a6c12506a41b20c90500278022009,14,0x7189568052856306c392962822432426a827b00d0005cb13162d⟩,
⟨646,0x1b20d3603641920a900f8074022009,39,0xdf414301ab142850709a3165323fa47f06d882941c803a2894b089b18b6504462890c821922f7c672801828ae46c06ed8d870c0828b0987002d13dc16c426a827b00d0005cb13162d⟩,
⟨660,0x3641a6c0d4044015202000f8074022009,41,0x164d1a1252442a68c5b05f43bbc6290e44252c3b6873195690b70339468d9457236001c804791f61bb6361c516130e005a27b82d88b9d055c0a1854980422c6e58e826a827b00d0005cb13162d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨646,0x1b20d36044015202000f8074022009,40,0x6ba0b805a18a7a1cf43148a0892961cc656d4ab4141823fe5630ac4029414522eac157028609aa09ecb13162d00d0515c0390017011e376c54980422c6e58e86c38a2c261c00b44f705b1⟩,
⟨660,0xd483c81b00d00648318152088,5,0xf092b6a47fcac61588⟩,
⟨686,0x69b04941a80cc03a01b00a9052028011005102400c003a011,11,0xf185b40eda18a4504472212961dde36c46c391f6⟩,
⟨2601,0x1b20d3604401b00a9010007c03a011,62,0x317054d005c34d868482e72c9a5238a60001f003800cc52e8f032b62334c8ff9203240c0ab8ab485b80528339468d9457236003508fb0ddb0b7428b04f709740e322df010116242c4c58b42118ea6168607e86c38a93008458dcb1d01210db60d6c0f9028600e4023c3b6002d261c16c4b188017⟩,
⟨646,0xd9069b02200a9010007c03a011,30,0x54415880358069c7200e8a252c504486483c617be28a47530b4306fa07e80f902860b620060a2b8072002e023c6ed8a93008458dcb1d0d87⟩,
⟨2601,0x3641a6c12506a01b20a904f812003a011,29,0x106927ee55ec8720a8825144a5887d94112190432471f8a2c0e3228cc51903c6261c27b8a2b808f0ed800b46ed8a932c6e58e86c38bdf⟩,
⟨5320,0xd9069b04960d906482a403a011,14,0x26a96550dcc43205f28bf812ee4b949fe16262c5a1db00168bdf⟩,
⟨2601,0xd9069b01b20a9024007803a011,26,0x2ec92962aec5044ac595882190432471f8a2c0e3228a41e3130e13dc53205ef8d87011e1db00168a932c6e58e82ee962d⟩,
⟨5717,0x6601b00a004f8264110087,2,0x76d0e3f⟩,
⟨5723,0x1ac6d3607202200e806c03241100300100044018008,10,0x6e38b4316f807e810104231b0e5890b13162d⟩,
⟨5724,0xd9069b0352110054808003a011,52,0x50e0b807f791ea14f41b88744961f1b9c28ac9870c5120b028b08578ed12caa38fc26a82a504f6596cac815b52b0055a08ff958a2b165630ac404232c4c01a0a2b85c900e4005c047876c23ec00b46ed8a932c6e58e86c385dd2c5a28a41430042⟩,
⟨5725,0x1b20d3608b42200e8054808003a011,46,0xa618614291e26a0087141118a228b08579655160016e826a93271e122284152827b1d1e3a4044d12962cb63bbc6d8962600d046c00390017011e47d80168ddb152658dcb1d0d870bba58b4514828600845970ab415b5⟩,
⟨5726,0xd3608b44400f206c03241700b1053027c132088,18,0x75381a827803f549fe10eb261c416051609d11da2595471f962d1b0e006000b9568⟩,
⟨5725,0xd9069b045a110054808003a011,56,0x8ee0dac1b7069f030a0068a3594b228fe51f801c05001134297472104b21e0606ac7530b4306fa2df00fd01f2040409ec26a965e283247f48fe11c42cba56d4211801800d05890b13145701a801c800b808f23ec00b46ed8a932c6e58e86c385dd2c5a28a41430042⟩,
⟨5727,0x22c07903a41920a9,3,0x50708fe91fc⟩,
⟨142,0xd9069b04961100548074032011,13,0xe3011c1b985f28bf812ee4b949fe04232c5a005c3b6002d⟩,
⟨142,0xd9069b02200a90100074032011,36,0x14580ab898709ee011c3be07530b4316f807e8101027b084601a0b1216262c5a01c800b808f005a28a41430eef2cbe5974a2b965c1bb62a4c02116372c74361c8d811f6⟩,
⟨686,0x9984940f206c03241620a704f8264110087,15,0x3ef463415761df05590b2a8a2c14663148a08930e13dc39107480df9⟩,
⟨142,0x6c834d8110054808003a011,68,0x1b363a048578d2818a211e817d0194173a5230a3c14b2278a2e70a6014bf23f2185045085ba246c1ef4373071917ca48903710bf812ee4b949fe161f21d60ab826a941c1d2002387448e8b0da6226894b0eef1b62597cb2e965c1452177414316262c5a0060a2b91b000e4005c047876c23ec00b46ed8a93008458dcb1d0d87⟩,
⟨646,0x34d824b0a003001520a702080f0060020,6,0x4508614113426a07450d87⟩,
⟨686,0x34d80f207483601920b1054829813e099,8,0x2cbc5064b2f91fd23f847d86ed8d87⟩,
⟨686,0xd9069b04960d806482c41520a604f8270132090,24,0x20b028ac76890af2b0055a072e958b2b18562077782ae1c7e515c8d811f61bb6361c9fe06e625ca25dcb16876c⟩,
⟨686,0x6c834d824b054808003a011,37,0x83e04f6055426a82ae050c16e82ee86e60e3253202d8897725ca108cb13162d00d01724047876c005a2a4c02116372c745200a3994c328ea0bc4a461472011c01c806a0017⟩,
⟨2110,0x1b20d36092823005a00f8064028011,10,0x112826c0a0609ec29c96262c5a01a000b89ee⟩,
⟨2601,0xd9009281520a004c821c0c0048,13,0xa882b1655a4ab38e65252c314862894571bb62a4cb1b963a⟩,
⟨2162,0x6c834d821d054808003a011,64,0x25c64a7094b0d361aba50445a18a14142c30181ae861310e422842f6887c2c285650b1d008f23ec5934a619475250628cc38c860405e016e86ac164a199c316c8f38ce528ee060051484d5107c06c0a3a076c05e201c8a40147301a828b0987002d13dc0ab80210d872c4c58b42e48423291851c80470017⟩,
⟨66,0x3641a6c054808003a011,48,0x2192504476d12961c8836c477795882ac821c82a68c5b1452135441f0a2c03604c384f702ae05e23424a40148c2c9a51d0a39947228ee02386ed8a93008433946c396262c5a346ca2b91b02c6e58e806a0072002e1db08fb002d⟩,
⟨45,0x1b20d3602a403a011,9,0x6e612ee4b944f703c8008400b43b6162d⟩,
⟨66,0x6c834d824b0cc03841700a004c80e003a011,29,0x14a60164006817c0166173841605498e301c96361c68d96372c740350039008f0240015438b802d002e17742d890d917ca4ff05fc162d⟩,
⟨142,0x6c803320f007083681b00c105c01a4092029,5,0x12bf262c1d2c6619457⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨432,0x6c835e419907803841b40c104c81240700300148074022005,26,0x82313d2272641605ce0b00283005980b28a5d196600cc0ff94a601640238b1d145701a801c8090005521704364ab21565⟩,
⟨686,0xd36099849622c11087e833c0f407083601aa0c906203041640b1052028013e099,20,0x25ae4e288ad139e1f7a39306fb924824e84e4c820904627f84b94b168e3f20b0399c85c0d87⟩,
⟨2162,0x3641a6c10487201ce0e106c0324110045,13,0xb0026ae05a87818c751d5432cc67280171b0e58e868d8a5d⟩,
⟨686,0xd36099849622c11087e833c0e507083601aa0c906203041640b1052028013e099,2,0x9e902ae⟩,
⟨686,0xd9069b04cc24b116088443a2090e403241820b2058808403a011,36,0x26ae3c0c5800ea702d04f145ce02ae283021c852e80332c74515c8d8012000aa1c5c01680170bba16c433e90d918a20f245f293fc17f055d8b040dd90cf658b42118d87⟩,
⟨686,0x3641a6c12583c01820b6058808403a011,62,0x8ad12d71f7a45a89af0df721fc37243db87a519861ad81f3824c015e52981570dd9152606c0ad215b425085820abb15692ad0559cab2956400841cd844d129628ae58dcb1d008f0240015438b802d002e43acb0f92e512ee19f471f85dd0b62361c85c10d918a20f2433d842317ca4ff05fc162d⟩,
⟨2601,0x4cc24b0fd06641f80f207083681b00c905d02dc14e0a004f8258110087,8,0x25ae4d787dd8ef81bf23a40abb1564⟩,
⟨2601,0x133092c4601c00cc83c81c20da06c03241820ba05c02dc14009f04b022010e040,24,0x1e063a9c99d93d7283050c86e4935e25ae4c6098b09e0251a22284440a29122045a88a415b62c025834aca1564⟩,
⟨2603,0x35e5a6c118088433c10107a03c81c20da06c03401920be050027c12c09404400f007003201800a403a011,20,0x28023ef48230dfc17383c0c52b0a5d087800cca53024c198637246c380d40240015400b95b6⟩,
⟨2603,0x6bcb4d8230110870033c11007903841b40d806483041700b7059828013e096044010007803801800a403a011,16,0x6fa37c00fa13b116f828ac4f0085d252041789468d8700e4015400b9148⟩,
⟨4601,0x1b20d1f07e03ec11007083601a20c905f02e016e0b2050027c1320870180044018008,26,0xb2d10702572367c74613b122aa50603db8fbb1f7a36281af837d168607d09ac8b7c2c74515c71f8dd92aec5650ab20e4b⟩,
⟨2162,0x1b20d36092c1920b7020008403a011,67,0x4f5c8380fbb1d4e3a406fe0f0310e4297401994a604984ddc6618dc923f228aca39806a0e6c226c51495942aec581cb0095b62aca55906cd8e641c9637646728d1b28ae0350039008f0240015438b802d002e43acb0f867d0ab8153c71f8d872170436462883c90cf6108c5f293fc17f045202ee85b1129425dc972962d⟩,
⟨2601,0x3641a6c12582c8162088020008403a011,52,0x262c2780a0492481f763ef48e38e8e1bf221f844407362b2855d80d815642c02369c2660d9b002e515c0478717005a43ac33e83bb1c7e361c85c10d918a20f2433d842317ca4ff05fc11480bba16c45498872055c25204a5097725ca58b4b1b963a⟩,
⟨2603,0x6c834d824b11808741e00c105b82c814c08e024808403a011,31,0x6c039b0e3011103ed8ab515942aec005ca2b808f0e2e00b487592e50cfa38fc6c390b821b231441e4867b08462f949fe0bf8229017742d8962d⟩,
⟨4601,0x6c834d824b0cc038417c0b805b82c814c0a004c823803a011,21,0x157a1be056608aa8888278a1cd882c00421c601c5c0168e3f0bba16c46c390d917ca4ff05fc162d⟩,
⟨2601,0x1b20d36092c1640b1020008403a011,27,0x28acab4956423f237686e88a291b0e19f485c067b084631441e491480bba16c45498872055c25204a5097725ca58b4b1b963a⟩,
⟨5320,0x35e5ac611084041e80e106f836013e09403401240480140088030010005,13,0x14d204de006852e8411208c29805a193c5176a50048a91155⟩,
⟨686,0xd9069b04960b1020008403a011,64,0x28e6006c0fa016508222c045a1939e06fa39f86f814c825ae226c98c07362aec27808b5160d011c06c0ab295641e6a3cd8718129020bc4a345148a9310e4452015709481bc8361cb1b963a01a801c8047812000aa1c5c01680170bba16c433e90b8129425dc97290d918a20f2433d842317ca4ff05fc162d⟩,
⟨2601,0x1b00c105d02cc1600a004f826410e040,10,0x8a4128413b2559079a8e3020bc4a346f210b8⟩,
⟨432,0xd9069b04960bf020008403a011,65,0x13c521603a9c6208f0326bc376454981b025ae4c548b289ce2bc05690ada160814ba5598ab415672aca559003480420d6c1cd892407b711344a588a2914b229043f08d816372c7403500390017011e1c5c01690eb2c3e42e051482ae21b231441e48be527f82fe033d84230cfa25284bb85dd0b624b94b168d87⟩,
⟨5320,0x1a6c13f092c40a12807d02d80e406d01800b4052011,8,0x18e81e700588b0111344a586728017⟩,
⟨2162,0xd9069b0496199020008403a011,75,0x28ac5498e8c10e4532017f14a60032006c00d0a5d208c4e789e2940122a445547de8df70f184b5c924123820c04bd898c131522d427644e715a42c1055d8ab495662ad05594ab20d1b2c6e58e806a0072011e048002a8717005a005c875962e2c3e15702a78e3f217028a415710d918a20f245f293fc17f019ec211867d129425dc2ee85b125ca58b46c381b0⟩,
⟨432,0x6c834d824b020008403a011,30,0x44d11f90e6c37686e880422caa21c80d80a29055c436462890b8079219ec33e84231b0e1c5c0168be527f82fe02ee85b1129425dc972962d⟩,
⟨66,0xd9069b04fc24b070833c1820bc05b028013208e028811403a011,40,0x149e2c0488b92d6216050088a58c4318823ef4af015d425085820abb15662aca55908a9004221b231c08d805c925ca2f949fe0bf8252c1cd844d0717005a2df071f85dd0b6258b46c390b8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨66,0xd9069b04960b604c810003a011,57,0xef81b16133075310c81bb22a4c0a50c51008442e04e88e3f0a72361ca2b96370b924ff02ee8b7c04045890b13042306fa2d105a181fa2c7401a41b581f224901f300c2947328da01a839b089a1a363394039008f01a806c002a8717005a16c400c0017129425dc972962d⟩,
⟨66,0x6c834d824b05b010003a011,32,0x170e2950021811300845208a548069015e0dac0c281f228da51cc035073611343394b1300181a360350039008f00aa1c5c016801717f058b42d881b0⟩,
⟨686,0x6c834d824b04c008003a011,30,0x5c38a540436044ca4114a900d202bc1b5818503e451b4a39806a09f2135467296260030346c06a0072011e015438b802d002e2fe0b1685b1⟩,
⟨2162,0x6c834d80da06782f814009f04c81680ac045,12,0x1c944320549915002cc2ed45c380171b0e58dcb1d0be5⟩,
⟨2601,0x1ac6d3604401aa0cf05c02701320960308144060011,14,0x76e8ea61bb22c0054984170294108c00b8d872c4c58b4b1b8b7c⟩,
⟨2162,0xd9069b0496110022810003a011,45,0x15641c6055d83d4915221b23144514905817382e744390b4306fa07e80f902020846361cb1216262c741724039008f00aa1c5c016801717ca4ff05fc12972116452002105dd0b6225284bb92e52c5a274415701b0⟩,
⟨2601,0x35e40e1067830416e0a004f8264128087,8,0x2acc55e071807a922a4436494b8df8⟩,
⟨2603,0xdd56c834d824b10485201b20d504c8184052011,15,0x59643a68412152643388658bdf2c6e58e802a801717ca4ff05fc162d⟩,
⟨4601,0xd9069b0496061022810003a011,49,0xd581a724f549ea104a1e6c28ac0c004232c4c37906c385c9252e01084a5097725ca274452e964d28ee534c39f8c0e20b02e7052a82f0127601a8a398d1b19ca1c5c016808f01a85230a39087200e4005c5f293fc17f058b415701b0⟩,
⟨2162,0x6c834d824b022810003a011,53,0xe8e283022209e912902b284128ab20f361c60436462891f920b02e7052a8c0e05e01cd849d806a291851cca39087214ba33946f20d871a36515c06a0072002e023c38b802d17ca4ff05fc12972116452002105dd0b6225284bb92e52c5a274415701b0⟩,
⟨66,0x3641a6c125810003a011,41,0xe6221902a4c17c0cc304820dac5a18b7c030a07e80f9020228d851c8a53001a10e4274415700420360108c6c380182c48589868d96372c740350039008f0240015438b802d002e4ff0b1685b1⟩,
⟨66,0x1b20d36092c03a011,22,0x1f146d298201a839f03cb079001082118ce52c485898b168d1b01a801c8047812000aa1c5c0168017⟩,
⟨45,0xd9069b003a011,50,0x172889b15c229d86290b0618122de45b502fe0c261dd801702ec030a07d817102f005e20b9ca77148728da5234a6094f900d407e8101073e07960f202dd09ee008401540900717005a023c03900d40846339400c00172c485898b168d1b⟩,
⟨66,0x1a6c08003c81c20dc06782e014009d04801f80e406002d814409204502080c0052008,26,0x8688f382bbc578c62213a71aba52ac099015c049e2920523816719ca5898b168de41b0e048000b8b7c17ec2a905dc876c⟩,
⟨143,0x34d807202481100820300148050018008,6,0x9914a605f000680900017⟩,
⟨432,0xd9069b02dc10006e02e014009d04801f80e006703001500a204e024811408203701800b8052008,16,0xd5623685c380420f60346ca2b8b432c74314451f94a50264292000b86b9⟩,
⟨432,0x3641a6c12501c00a204e026012405201f00a004401e00c,47,0x2144184043c15c82e5c5120a23036026246b2035c06b6108ca6095102a2c01a8672873e188c44b0580163a2242314498705a5005a5898b1682e5113631482090167294c52a80ff81321490023c68d83ee13dc048002a8017⟩,
⟨66,0x3641a6c1250440092029010005002200c,54,0x5c380421832236847808ef0d560dbc0c281b00d7259340ff94a5295604c851f8a48011e0b9444d9121225831186290c511600104805681fd0030515c2d2802d261c048010116242c4c58b421181f2168607e802a963a28da01a800b8d1b19ca0fb839f09ee⟩,
⟨432,0x8003841b80d0067830416e0a004f823810e060,6,0xaef1576188837c08a41152⟩,
⟨502,0xd9069b04ce03c01c00c005202000f8064028011,11,0x868a54024929020240b13162d0240015400b889b⟩,
⟨686,0xd9069b01c20d006483181700b7050027411c018,14,0x77c01aa2ace43246ec8e4009ac13546c396262c5a006000b9457⟩,
⟨971,0xd9069b04ce24a0a000a404001f00c805002200f,8,0x131207d81ae130e07dc1cf84f7089b⟩,
⟨2162,0x3641a6c12504400c0029010005002200c,67,0x4df85c70a5400d244b06208bdf1f92086c08995de2b8c56e0a4115762af255dca548df004880dac8a41152030a17741e58539055c4a5844d9121188c314862880182c801694016961e261c04805be02022c485898b16842306fa07c8a60946d00d4346c672873e1d4c2a4c02116371b0e2d0c0fd03ee13dc015400b963a⟩,
⟨4601,0x1a6c10a83c81c20d0064831814009f04802380c20380180080018008,10,0x77c0d8b1c9643246ec8028002e361cb13162d⟩,
⟨5320,0x1b20d36034019e0c905f02e016e0a004f827413208e,16,0x2190454477c0e7e034e55d8ab20ed01bb2415800c001728ae3a986c3908b⟩,
⟨1351,0x6c834d824a088028005202000f005002200c,73,0x5520b0e151c4a90a0c133a29642588b6716ca2d985210038022608fc13604d529904a5c94b114c282247e4a4114c72952529803480af06d60dbc1b707c0030a177400c14570b4a00b49870b7c06fa07c8a9b153d28da521ca980ea615260108b1b8d87168658e8568041710e40808b1216262c5a108c0fd005529b401a800b8d1b19ca0fb839f09ee⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4601,0xd9069b04ce24a0a0034019a0c9063028005202000f805002200f,33,0xf0428524ca481f1419120e56d06c501a72ace5594ab20ed01bb2390082b04d5252e0f2c94b089b1b0e006000b94572360449898705a5005a5898b16837d⟩,
⟨39,0x3641a6c1250440140029010005002200c,44,0xd852a401380280a720ab894b889a06b82dc8a0891f90a8e1694016930e16f80df40f914c100d4346c672873e1d4c2a4c02116371b0e2d0c0fd0b00082e21c81010055002e5890b13162d08460fb84f7163a⟩,
⟨39,0x1b20d360928220029010005002200c,23,0xf2c2ee941109aa446c89090a3004e53040350ce51a36169401696262c5a4c3839f01f207dc27b802a8017⟩,
⟨66,0x3641a6c125038019e09904a02380a2011,40,0x1e0850a4994903e2832241cada0d8a034e559cab295641da037647530e4016002a4c94b089b082e1048a088c511b0e006000b9457236058dcb1d112616f842e085185a5005a5898b16930e⟩,
⟨1351,0xd9069b01c20d006783241700b7050027411c018,3,0xab87530d87⟩,
⟨2162,0x6c834d824a0808384092037014807c02200f,12,0x294e04c8a60874b06b84c5898a8d64002e4c381f709ee⟩,
⟨4601,0xd90050409204101800a4010005,6,0x990744294e0948a608120⟩,
⟨5320,0xd3608340e404902080c0052008,9,0xc760e88092c09914a719ca048000b873e⟩,
⟨5724,0x4001c20dc06c03401700a004e8264114060,3,0x578c6210f38⟩,
⟨2162,0x3641a6c1338928220029010007c02200c,55,0x2cb86cf15c32ad25778af18c44274a4e005f28bb9171a433486c90cf2cb821c88960b00015a2a4c2a38c71252c226c6f20d872c8058dc5be00d62170428c2d2802d261c010826a80d308ca009c5a181fa2c740df40f9020200aa005cb1216262c5a108c1f709ee⟩,
⟨5725,0x1b2007082e014009d04c823810e0610288138030011,23,0x4ca09de0f03167656d0ae18dee2ace559077c10c909ac37647530b001526105c20914572c6e2df05a1963a⟩,
⟨39,0xd9069b0494110014808002200c,49,0x6131ac80db80d80185225851b458014c823f202b454985dd0a8e21c894b0c522cba010885190b809aa034c2328460004e2d0c1be8b7c03f407c810104231b0e0060b120d1b2c6e58e82d2802d2c4c58b498703ee00aa005c39f09ee⟩,
⟨66,0xe703841b60cf066831811c04e,2,0x9c60b3b⟩,
⟨2162,0x1b20d36073833c19808803841b60cd06082dc13208e02480c0040011,13,0x42168637780520d9e0bb4005c6c3963a0b4a00b4b13162d⟩,
⟨2162,0xd9069b0494110070828013208e02480a4040011,50,0x7aa097312e80f9ca528c740e961d143a20cc318d8319805a8c5211344a5843910d82acc4344ae195761e6855d4ab915701f00415885c163119ca37906c38d1b28ae4c381f709ee067601cc89605a5005a5898b168b0000e8009c00b963a⟩,
⟨2875,0x364006102d01400920410148064010005,4,0x4ca2ab80330068⟩,
⟨2875,0x1b20d3609281c20db050012405202000c804401e00d,29,0x15711f0255dc87805da0bba0f2c94b0c5216762fd8893130e067601e08fc805507dc27b889605a5005a5898b168b0000e8005cb1d031d⟩,
⟨5725,0x6c834d80da02d01400920410148080032008,8,0x4ca03c82928be5002e5898b168acf⟩,
⟨5726,0xd90046409204101800a4010005,7,0x4c83a214a804925204090073e⟩,
⟨5728,0xd3608404121800bf05c028c14003c01d80d0065030016c08e04101f00dc064029010004401e00d,24,0x12ce266c60d87f9192e033c21f060d12b01dd81b9037306be0694647801802400fb839f007800e6005c18e8bb9⟩,
⟨5729,0x7083701b00cf066830416e0a004f823810e060,6,0xaef157618821ea48a9138c⟩,
⟨971,0x3641a6c13389281c20d8050012405202000c804401e00d,54,0x12396600e8831d01320b432cc25354a6594a829525298a5284a50962022c2ee80e7079631c494b089b19ca361c987012000f001f48fc953d2a38550ca640d1b2258169401696262c5a2c0003a163a06fa597459d831d01e800e0b2f03ee0e7c27b802a8017⟩,
⟨971,0x6c834d824a0880384140049014808002200f,18,0x629006607962f7c0ae04d510e40df421196262c5a01a0013965e00aa0fb84f70017⟩,
⟨2875,0x3841b80d806783341820b7050027c10e060,2,0x6fc1661⟩,
⟨5725,0x6b1b4d811807083701b00cf06082dc14009603000dc02200d,9,0xb3b02a801d8211962d1b0e2c0003a0017⟩,
⟨971,0x3641a6c12504401c20a002480a4040011,38,0x76815661ba255c84390f80047c044c5ef965d065a4a5844d8c4618a42d0c209041101060f2c8960d870b4a00b4b13162d261c1cf819d8b0000e8009cb1d165e00aa0fb84f70017⟩,
⟨2162,0xd9069b04940e00348160092029010004401e00d,42,0x1b9063a034a2e985ce8b92142a10ec30909580d8c0f9c05794a5299e09b863a0c7807d61d143a2074a19ca0060090073e00f001cc03e91f92a06532002a801707dc27b868d841218a2226c94b1411⟩,
⟨2162,0x6c834d824a0700160092029010004401e00d,10,0xa6a94a900fc04c8439001707dc27b82090c51⟩,
⟨5728,0x34d824a0a003800fa06101c00c0058020,9,0x7bd0eec184c3090a15131027b844d9411⟩,
⟨971,0x1b20d3609282200a002480a4040011,54,0x2218b9807ce092c15894ab1ab059808968f8015483cd055a0aa2154a2f7c4391056252e080c26a929611361048033141118a20f2c67280681bc8361c68d85a5005a5898b16930e0ed8048039f033b00f001cc5800074004e58e88fc965e00aa0fb84f70017⟩,
⟨971,0xd9069b049411002480a4040011,15,0x177411b911b21460f2cb2f05a5005a5898b16930e07dc27b802a8017⟩,
⟨2162,0xd9069b04940a1014808002200d,21,0x95803ec0ef444d85dd2822135488d91212146169401696262c5a4c381f7073e13dc01e00398017⟩,
⟨502,0x6c834d826701c00c005202000f806402200d,7,0x25601de81f6113601e00398017⟩,
⟨5729,0x1b20d36027813004101b80a402200d,24,0x192407ac21f94a810a22560124948229020ef40aa042300d004801f700550e7c01e0039801709aa58982ee962d⟩,
⟨5730,0x6c834d811904c024008203601800b8052008,15,0x6740958c8f2950527c124948128fc0060b1396282c5a048000b873e⟩,
⟨5731,0x3641a6c070826012006102080ec06c030014808003e008,22,0x95819d294e527ca6094bf0478184c5eb815c2cc417c04ac07c02c4c0060b1396282c5a048000b873e⟩,
⟨5732,0xdb03fc1ce0c105b825810e036,3,0x21cc9509297⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5729,0x1b20d36092822009e04c00a4040011,81,0x12b1262e34e46a90d5d2cc85810a0c15942ae455c07c08988133a330c43185870c260914030849109640d0ca6194a8067e5484a49153b191e32780821482290251f8023811202262db85b40b720bc80d6c01a07762cc62268b30912c18a450440fb05dd084633940340de41b0e346ca2b9126261c1694016876c02400fb802a873e13dc0cec0398b0000e8005cb1d0872004e1354b13162d⟩,
⟨5731,0xd3602600e406702080d8060029010007802e008,15,0x65ca3c0043294a093c07d8c8f19ca006009000170e7c1354b13162d⟩,
⟨5731,0xd3602600e406702080d80600290100078028008,11,0x8381279663191e339409000170e7c1354b13162d⟩,
⟨5733,0x1a6c08c04401c20980330184082036014808003c011,23,0x6741b5812b294452a0a3d8203032e2da001c004302b8108c00c16272c500fb802a80170e7c1354b13162d⟩,
⟨5730,0x1b20d36092822009801b00a4040011,52,0x20bc22207bf95962ae255e0abb87a922a437e05b9808306d61b4c09594a82cc45204b32966322584520845929718a4504444d089b0846361cb1396281a36449898705a5005a5898b1683ee13dc015419d8078160001d000b963a10e4009c3021661⟩,
⟨5731,0x6c8023204101b80b005202400a0044014008,12,0x87821444ac0c9207ce07aca540249290251fc1f7073e⟩,
⟨139,0x3641a6c12504a0130037014808002200d,33,0xc9208780948a60060d17ae31481f40958093a128804583e7025607acb13962807dc057021180382cc601cc03c012000d01cf84f704d52c4c58b402a8017⟩,
⟨5733,0x3641a6c125044013006501d80a4040011,68,0x20f655e09550fbd252c0df48ab114c2822080c6ae8ea717ae2d9c46b0a16171a29f003b8ba717ba349821e060d10a225606c396401a36449898705a5005a1db01f70a93079658dcb1d08722cc2010c5ef815c084612c801c166300e601e009000680e7c27b826a96262c5a015400b94ab294c53d4a5494c1294e022cb310027⟩,
⟨5734,0x6c834d824a088026010207503280a4040011,70,0x83d957825543ef41be86a922ac45301018bae1aba3a9c5eb8b6711ac28585c68a7c00ee2e9c5ee8d2610b8361cb200d1b224c4c382d2802d0ed80fb854983cb2c6e58e8439166100862f7c0ae0423096400e0b318078024001a039f04d52c4c58b402a94ab29645484a5294f52952022c64787bd13dc1ad83bb166500e6009c00b9662⟩,
⟨5734,0x3641a6c125044013006501e00a4040011,32,0x17ae3148a089296094a10f0b33050702b8108c01c166300f00480034073e09aa5898b168055294c5304a53808b0f7a1dd8b328073004e005cb3109ee⟩,
⟨5735,0x6c834d824a088038413006503080a4040011,72,0x171a3e0c83c95752bbc578c8b611521d4c2d0c694035f0d524c5c10189101ab02da063888d6047e361cb200d1b224c4c383b603ee067621c8b30804317be057021184b20070598c03c012000d01cf826a8055295652c8a52808b0f7a1ad83bb166500e6598842d09882ccc27b889605a5005a5898b16935715260f2cb1b8b0000e8009c00b963a⟩,
⟨5735,0x3641a6c12504401c209803280a4040011,76,0x1aba3a8469c8eaa1d445060af095de188430643ac0cc30d1e1e1c3e38cf208340d24041835f1686597494b0c522cce4d5c8960ce51b0e515c2d2802d261c0fb803e8b0000e82a4c1e596372c7421c85ef815c084612c801c166300f00480034073e09aa5898b168055294e52a8b2694ab2a1e52980458c9e0f7a1ad83bb166500e6009c00b9662131a2620b3309ee⟩,
⟨5736,0xdd569b043a10007e83c81dc0e807203701a00c906082f816e0ae050027c13a09604702300f0070,12,0x24663e2890f8cce21de34d87db8ea2283055d86728d87⟩,
⟨5736,0xdd569b02000fd07d03c81dc0e807203701a00c906082f816e0ae050027c13a09604702300f0070,7,0x41909770f7f2c1c55c0b341126⟩,
⟨5736,0x3641a6c125044013006502880a4040011,90,0x6670d3626341844b340d4d1986267c3478b2b19e437e03c3834916cc2dcc20d831d08322df06728d8728ae0fb819d807d15260f2cb1b8872096452a8b26953b2a285294a8794a62982529c64f0c8f0f981ef435b07762cca26344c4930e229859842948c5102b8108c94b04b1282200e026a912d1ab02ec4b33876c1a36010cb31807300f00480034073e00aa52ac0459662131059984f70b0000e8009c00b963a0b4a00b4b13162d⟩,
⟨5737,0xbf02000fe07603701840b603e,2,0x4ce8beb⟩,
⟨5733,0x1b20d36092822009803280a4040011,66,0x59e13a92b8c5064abc95771be0454c6ae966926ac3a985a1835f06de0df4101966809624a581360bb1229850446289667131259983de87762cca32786c38d1b28ae4c383b603ee160001d054983cb2c6e58e84391661008600e0b31807300f00480034073e13dc1354b13162d00aa005ca55953b294a022cb310027⟩,
⟨5734,0x1baad3609282e00ff07903981b00cf066832414009f04b02380f006e030814009c030,25,0xcce1a6c1f889bb8cc327543a8c59e13292b8c56cca0c957b2af255e0abb8fbd22a6452c67289ee261c3a986c39356⟩,
⟨5734,0x6f5b753b20d36092841817e06c032414009f04b01e00dc067030816c06e030017809802200d,21,0x99d17d623c050b0d5d2ccc2d0c1af831d06fa0d24a2b8b0000e8005cb1d164d2a3832cc3de89ee⟩,
⟨5734,0x37adba9d9069b049420c0bf03601920a004f82580f0067030816c06e030017809802200d,21,0x15c62af22cf47de9153229637e09ab0ea61aba2d0c3e487c519e459986c3930e160001d000b963a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5729,0x1b20d36092822009803080a4040011,51,0x27e421e060d10a225603bb166611ac14a4136023f0ed80fb854983cb2c6e58e8439166100862f7c0ae0423096400e0b31807300f00480034073e13dc1354b13162d00aa005ca5594a62a765304a5386b918e8599467294a50116009c68d9662⟩,
⟨5734,0x104856028006002c815809004101d80e006e0320180090040014,6,0x53e0ba117ba10f03068958⟩,
⟨5729,0xd9069b049411004c00a4040011,55,0xd243e2835f0eec59985a1965d094a039c94b112c18a43144b3086b918e85994a6094f5294e52a4a5314a5011612c85ef803800860570b31966209aa108c67280681a36169401696262c5a4c3809003ee00aa1cf84f7007800e62c0003a00172c740f2c4390027⟩,
⟨5730,0xe106683241820a004e826411808a,6,0x79a0f80219244b085c1056⟩,
⟨5731,0x6ea74d824a09483f01c006101c00c0058020,5,0x166029823560a5394ab⟩,
⟨39,0x6c834d824a08800a4040011,57,0x13271e0a372466181eb2cc62ec47538bc227784320895112d1efc3e00ada15712ad2559cab295641b324a5844d941118a259886ec90562cc221c854983cb160001d0039833b004e01a06f20d871a36515cb1b963a224c4c382d2802d2c4c58b43b603ee00aa005c39f09ee⟩,
⟨971,0xd9069b049411104c80a402200d,37,0x958087a0f9c363889b28225988580007400e601e019d8de41b0e02bc54994c81a3658dcb1d0c920164529ca39873e04a004801f709ee00aa005c85185a5005a5898b16930e⟩,
⟨5729,0x3641a6c125038019a09903080a4040011,81,0xa5e16e62d0c0d20df817722fb056d05dd0a7c14fc19e858706fa1ec481d0d8a142c55c4a0c023a2aca55901f382440d92366472004a2113659801f4141108460060a2b912629ca5248a65951428e2530ca3a8c9e191e02bc3ab90562146169401696262c5a4c386ec8a932990346cb1b963a1b0e117417e8460003429601e59472192002c8a5394730e7c094001380550240005c1f709ee⟩,
⟨5729,0x1b20d36092819a09903080a4040011,37,0x13cf1b923734ab490c909ac4d5cb309457193c09400900cc30164529c39f05392170428c2d2802d2c4c58b49870dd915265320a39802700aa005c1f709ee1a3658dcb1d0d87⟩,
⟨5730,0x34d812603300fc058027,6,0x452819d0eec1b0000c0017⟩,
⟨5729,0xd9069b049409903080a4040011,53,0x5870aa614f80fc03e7113650446030a1617042b585880b0d062a0c3820b8b002cc258e868d802d28e85214a6c14df08ba0358309966205fa32400578c8f293e51c4230001a0796296005914a728e6094002a94720240005ca619475004e0fb839f09ee⟩,
⟨971,0x6c834d824a04c80a4040011,70,0x7eb90f7207636282120974225c4f3ca0c156a1c800f9c6e68f342ac84a5844d90c909ac314862896611ac8184cb3102fd08c000681e58dd92146415885c05391bc8361ca2b9126261c169401696262c5a51c8a4f9471298651d464f0c8f015e2a4ca640d1b2c6e58e86618a58192002c8a5394730e7c0940013812007dc27b802a8017⟩,
⟨39,0x3641a6c12500a4040011,81,0xd5d1a72599095194182b2855d4ab80f810b0e0d0c5c7166906b644b05e90bd704d808fc0d0019d10c6065c44d0b002cc43148045887200e801cc19d84a2096408980350bdf0070034c021815c09aa0f2c66180af0164098c6478c9e2900529ca909478292454eca4f825028e651c4a3b8027084633946c380182c8058e868d9457224c4c382d2802d2c4c58b409003ee00aa005c39f09ee⟩,
⟨139,0xd9069b01c20c1050026412c06901d80a402200d,29,0xf542aea55c04b99391262a3e003a58a93225843608648b0000ec01d019d9631002e37906c394572c6e58e82d2802d2c4c58b46618974⟩,
⟨971,0x3641a4012503841b20be05b828013a09903480ec06e029012007802200c,24,0xbb455d85f295a0177245845c68973262a0b943a58a9321b0433486c90cf21925900b1b963a13dc449885c130e⟩,
⟨2162,0x34801c007883841820be05e02e014003b,3,0x45844b99315⟩,
⟨5729,0x18c06602c412008d,2,0x7d48f94⟩,
⟨5731,0x1b200cc83a01c20dd06c03441920be050027c13a096044021c0820290120044018008,13,0x1f404a00df464f0fbd1b9a4ebc897145707dc55d8ab20b7c⟩,
⟨139,0x6c834d824a09400b0052011,70,0x60c875704c65934128147703e80df47de93b122c259847c0166326ae2df06e48dd915261d2c43912a30bb45538abb15652ac83cd079b8f3807ba0f2c0458cc307ce02c8b188ce51bc8515cb1b963a224c04801f70055002e1cf833e83d1217041582d2802d2c4c314471f867b1b0e226c8a4129618a40f7032d8027084658b44f7130e⟩,
⟨971,0x70033c18c08803841a20c906082f81780b8050027c12c08d0180044018008,9,0x13b11f7a45841be966103e84d5c5be0423⟩,
⟨686,0xd9069b02200dc06d03241820b7050027c1320600180060022008,42,0x9e9104628304c8c6c502ae27783f5c8aa8c411b920f2c81d8f8028ae44988a40dd92ad201d800b963a1c7e3cdc79a10c91bc841582d2802d2c4c58b485c15762ac85538ab295e02acc392c6c38c51⟩,
⟨686,0x6c834d824a0948324052011,48,0x3e810581be8b431f7a39288aa8b002782030889702ae0bb455d803b15692ac84324725963a28ae1694016962607dc015400b867d077c0f446288e3f0cf6361c8a4129618a40f7032d8027084658b44f7130e29185298a3a94a9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨971,0x6f5b641a6c10a85f029811c070837410004902080dc052011,30,0x6ac0a1215482b685dc8be508c62e70186801d05ca10400b2807416000308897113622643038b1d0d1b0b4a00b4b13162d0ed8048002a8017⟩,
⟨5733,0x34d811007083701ae0be05c02740820300108044018008,21,0x1f406fa2df07de8c412aec578cab20f3807ba45548678de40cfa0f7071f865b0cf658b42118d87⟩,
⟨5734,0x1b2006d03581a8054,5,0xbb917ca2e345ce1640⟩,
⟨2162,0xd9069b042019908803841b80da06a830416e0a004f82640ae04901e00e006e03001600a402200c,36,0x1a4c10f882300d514ba091c047087210a21dd81af81f4082229805a18a2917ca2ee4b18963a224c048002a801720ac452079b90cd1bc8361c2d2802d2c4c58b485c1565⟩,
⟨2601,0x6f5b753ac6d36083033c0e105f02dc14009f04b016c07c037016006802200f,11,0x259c2a088510eec0d7c5a18d5d22a43eec7de837d⟩,
⟨2162,0xd9069b04940da01600a402200c,70,0x8a90b43188210445be01f414522e0c55208720b0e55d881d95e32ac83cd079c03dd219a59986f20d1b224c1db039f067d0c9c194082b0e3f1b0e529ca5402e5024059941e58a93055c58dcb1d14df2a6a5230a5314ab1136195ca3a94a90116452094b0c520cb631441ee10b80cf6108c987002700aa005c1f709ee0b4a00b4b13162d⟩,
⟨2601,0x1b20070836c1780b704f827413201e,5,0x1571214055dc87805da⟩,
⟨139,0x3641a6c12500b0052011,42,0xab810d11f0001d819d887207962a4c15714df2a6a5230a5494a62956022c00b94572c6e58e833e86571c7e361c44d8a29252c314862883dc0cb60f444f7067b004e108c893130e0b4a00b4b13162d⟩,
⟨2162,0x19d07903841b40b8050026412808a,3,0x434479a1570⟩,
⟨5735,0xd90092843a1e00cc853829412906e03681b00d5067033417c0b8057829814009404702340c005e02b81400920300148030010005,28,0x283032cc9e901ff208c03547d682471884023851a124e1f8233c852f0ad114c02ee4a2b930e02401cf84f70c512aca2c9c5a1963a⟩,
⟨5736,0x6f5b753b7c11088243f80fa070837c1b80d806a834419a09d04a02340da06a01800b404800c,11,0x332c64707a0060c4f486ac104622603eb49c893b1⟩,
⟨5735,0x37adb20d36092843a2150cc84a41fc0fa06f83701b40d5067033417c0af050027413208e04001b40c0054028012407c03001680a4018008,45,0x99219e435607e0931714685970b340d5d17062a90b3394a619ca1db009000172aca578cb098f3821a254f4a7394da299027b8684964d1a363e004390c5120ac42e098714571bc82d0cb1d0e8c252c31486c38c16⟩,
⟨971,0x1bd6d9069b049421d10a8124052011,76,0x25461d3466180b22cce4b607dd8fbd082237dc5a18f4f167643bc7ca166620763e00b3283cb2c9a58e839f06570ca038fc8a407a510e44158abb16081e7019f485c0de41b0e55a0aa7156507ba4344514929618a2196c1e891260b4a00b4b13067b0846515cb1682e5113631481ee148d2a6c5380a3982fe2990015468d83ee00e6022c09000170c9c009c4f7130e⟩,
⟨2875,0x22c07883841b00c105f028013e09d04c825812008a,8,0x21de3d587f31161262a449879b90b8⟩,
⟨971,0x6c834d824a10e8124052011,35,0xf2ca5494ab0264023800b83ee21702cecab403dd21a228a41e8912628ae452094b0c521c7e31441ee065b13dc19ec33e8027261c169401696262c5a37906c38423⟩,
⟨686,0x3641a6c1250874052011,52,0x1f003e50b3193571b92330c05902ae1bb22a4c1e5954e2aca3ce01ee90d12c6e58e809003ee00aa1cf871f91480f4a01cc045801710e428a494b0c520cb60f448930c5107b827b882b05a5005a589885c130e0cf658b4211867d004e515c6f20d87⟩,
⟨39,0x1b20d360928052011,37,0x166605ca43348678a9309961358ab202ae00e6022c51492961136314862890b80cb60f441df03dc0cf619f401381200846005c6c396372c7427b8893130e0b4a00b4b13162d⟩,
⟨139,0x1b2007083681b2099,6,0x5d2166617ca433486c90cf⟩,
⟨686,0x6eab641a6c125082440a1e00bc05202200e106f01600aa049010006402200c,30,0x60c8c4408242df0083827518e830380930023003407f46728d1b28ae58dcb1d09ee22424c382d2802d2c4c58b40698acf04f801a00b30017⟩,
⟨741,0x6c8b535a6c133852028c11e08803d81820bc05001600ac049022010404001f00d006402200d,17,0x1a504ea09b818e80a4067a20a424805ed252c226cb168018159e09f00340017⟩,
⟨971,0xd9069b04941a808c83e01b406102d0160092011,21,0x11e71d04333855f0cc317c403180600ce5002e361c68d91b013dc4c388fb0717004e51f8b269484⟩,
⟨741,0x3641a6c12508701c20da06c8154092011,70,0x7de8dd12af41c00acc0719229039fc87785dd1d140b9494b0c520796161c82f0f811efe44b0580007406760ab89ec93da27b042549e28be502cc2e745d20bab1b0e46c0b1b963a224c1c5c0139121261c169401695702b10577826a867b28fe5248a65947e29a851d0a40952b29045918b26948402b8022c00b89ee17be108cb13162d⟩,
⟨971,0x6c834d824a0f004641c20de06e01a00c005802480e002200d,23,0x30644990c4416f8030c03f007d19ca005ca2b96372c74448498705a5005a5898b16964d29085350a408acf⟩,
⟨2601,0x6c834d824a0f004641c20de0300160092038018008002200c,30,0x60c893218882df010101fd08463394b1214572c6e27b8890930e2c9a5210567827c00d044b058000ad28e8520400b963a0b4a00b4b13162d⟩,
⟨971,0x6c834d824a10e04641f00f607083780c005802480e0040011,38,0x6670d36230a2af85618cc3079628a48960b00015a20a4745129618a4339400b8d872c74346c8d811260e2e009c890930e0b4a00b4b13162d2b105778a3f147429025918b269484⟩,
⟨2875,0x1b7ad9069b040a1a806082a40d2049,10,0x8f38cce1d042af86618ce51b0e346c8d811f6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨971,0xd9069b049421c08c83841b20d702480e0040011,42,0x9078e82191c21046670167040407f4139807e1676334c69b00c008240f2c9ec93da27b0108c6728d872c485898b1691b013dc4c388fb0717004e56205ef947e2c9a5210a6a1474290209f00340017⟩,
⟨4313,0x1b7a07482a40e006a,5,0x1424241e48446670cd3⟩,
⟨741,0x1b20d3609284380e106d0364092011,59,0x4a846ae929622c2288c69d8d641a6c02f4b2510d919863a0838c81fd21fe0cec81e903b1f064f349e7105c225c59981e582e504f833946c380681a3646c089311f60e2e009c890930e0b4a00b4ab815882b4019ec28184d52c9a5210a3a148102b8022c00b89ee17be108cb13162d⟩,
⟨971,0xd9003681ac0d4,4,0x17ca2e909e29666⟩,
⟨741,0xd9069b049421c07083681b2011,7,0xf2c9b0936315260b94b1b963a⟩,
⟨5731,0x358da6c0e404401b00d506482200e20300100044018008,14,0x78193281d4c2c005a1841816f807e810104231b0e5890b13162d⟩,
⟨5733,0x375424a0bc05001d20c905481c40d40590180080032017,14,0x49c8622096212ac6290529143a34d86699203240c330c28189ee⟩,
⟨5734,0x1c80d406301d00d806a83241820b8054829011a087,6,0x9940e8f1f503bbc7410ddb⟩,
⟨5731,0x358da6c12507201d20d806a8324152071010006402200c,23,0x599401c0044298654a4a40164d28ea51cca3b966308043394b13162d0a7209ec03400170a0627b86ed8d87⟩,
⟨5731,0x3641a6c125072035018c06c035419209b0468080032011,39,0x1c6487787000bba4a581128c520a520110a42164d1a12594c2a696632ccc376c6728d872c74346ca2b91b00b4a00b4b13162d261c47d838b80270a72034c13d8068002e140c4f7033b⟩,
⟨5733,0x6eaf641a6c12507001c20da04e826c1200490140080032008,41,0x5450a0e2fbc4c40d591abc4c5c6b2115e22c21c648a410ef094a17742559296113608946290be50070019807914c529085934b13162d00d044988fb071722424c3829c80d3002e140c4f70587⟩,
⟨5734,0x1baad9069b049421c08c03a41b40d806b02f01520940380124040019,22,0x486103d25964f5890912961136306469b0c5201e80198034001728ae46c04f7130e23ec580886c8ce5⟩,
⟨5735,0xd6367403c01c008804001c20dc06c03041780b805b82800c00490100044018008,14,0x8a405dd22c207dc4208b4304044e7c5be0c42188a108cb121626⟩,
⟨5735,0x6eab6f7b20d3609283c01c008803841b80d803801a00c0049010006402200c,28,0xa2a20f460c93161ac8599c94b0c5219ca58e868d9457224c47d838b802722424c382d2802d2c4c58b429c827b00d0005c28189ee⟩,
⟨5734,0x3641a6c12508701d20e106d03580e0011,54,0x82293d62424297469b027301801450209166728e85350a40966621b2330c67295de0676599454996631f0656c4ac4154d2c6e58e881d905c2ae0449889703cb04f601a000b84cb23ec1c5c890930e1b0e0f74172956413dc568001385a5005a5898b168423⟩,
⟨5734,0x1b20d3609284380e106d03580e0011,59,0x70a408167024c03d06470d3627a44f5081e8ccb199c43fc8f387191d04599867291b001a60cec68496651526598c7c195b12b105534b1b963a20764170ab81126225c0f2c13d8068002e132c8fb071722424c386c383dd05ca55904f715a0004e169401696262c5a108ca2b8d1b⟩,
⟨5731,0xd9069b049421c07083681ac011,62,0x4c40d581a72055c98b93161ac8458438c914821de177494b022518a403d003314c3290051d4a39947703fa59985499663067640ec7c1905c225c0f2c21196372c744498aa695702b105680ad883dd0a72034c13d8068002e140c26582e52ac847d838b802722424c382d2802d2c4c58b46c389ee⟩,
⟨5734,0xdd487002220e106082f81780b805b82c014007203881a00a0030,7,0x1ff06ac0d5d262e45788b09477⟩,
⟨5736,0x6ea74d81e00e004441c20de06c030417c0b704e82400e407103401800a004101f00c0050019,17,0x507143c26206ac1136188a25d051a07192ccc44988fb0717224251dca619475⟩,
⟨5738,0x6c834d824a0fc07803800e106c035c0e2049010006402200c,45,0x159920e447c095493161a7259a08a411551d14177494b04ab044a3148111003801e80198a400abe28e651c4201041303fa108c6728d871a36515c2d2802d2c4c58b49870717004e14e4069827b00d0005c28189ee⟩,
⟨5739,0x1a6c12507e023010007c83c81b00d70548124032008,22,0xacc9072229047c09548e8a0bba4a581128c52044401986c396262c5a01a0987053901a6005c28189ee⟩,
⟨5740,0x6df01f20e907202a40e006a,4,0x1996509090a9212⟩,
⟨5739,0x3641a6c12507e03500f907083601ae0a90380124032008,19,0x332ca1211e727bc3a08b360d092c9a5210b359208262c33946c38d1b28ae46c098711f6⟩,
⟨5741,0x6deb4d81a806082a4148070,7,0x3a088f390d9199c33946c391f6⟩,
⟨5742,0x32ec24a0f004401c20de06c02c41400900300080018008,7,0x2df06218202146821044f7130e⟩,
⟨5742,0x6eaf641a6c12507803800e106d03601ae0bc05c02801200490100064018008,41,0x846133e141c5f789881ab2357898b8d6422bc4584b37114822aa12942ee9296113612c4255822518a42f9401c006601e45504a62948428ee593403416242c4c58b4987053901a6005c28189ee⟩,
⟨5735,0x1b20d3609284380e106d012402200c,48,0x16000308062966728e85350a460ac301805204a3f947e01e8145469b166e2cda59acb35042319ca58e868d91b0224c5620ad015de2c040f744f7027b09960b94ab211f60e2e009c890930e0b4a00b4b13162d1b0e01a000b9663⟩,
⟨5738,0x6c804941e008c83841b80d805001e40d40600248110032008,15,0x2df0621027312642b0c28a8d1b2c6e58e828189ee159e51f8a6a1481⟩,
⟨5742,0x358da6c08803841be0d702480c0040011,7,0x2905a185dd27464554b168017⟩,
⟨5743,0x1b7ad9069b04941e00d404641c20dc06c035c0c00490160080022008,28,0xeec18341040d64188a59b82010b3b2cda58e88d809ee0e2e009c890930e0b4a00b4b13162d28fc5474a3a14812986520844d8c52⟩,
⟨5738,0xdd56c834d824a0fc078035011907a03841b80d806b81800920440160080032011,17,0x12a7262c34d8b37966a252c31486729121261c169401696262c5a09ec0340017⟩,
⟨5738,0x6eab641a6c12507e03c01a808c83d01c20dc06c035c0920440160080032011,21,0xd362cd62cec55f027301801450209166a29a85204a3f0ce51a3627b89870717004e09ec0340017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5725,0xd9069b049421c0708368092011,80,0x1aba050c5a989580ff61dd830d03e41986100869c8e8218324c5c98c13161ac8104438c8c45168643bc8aa965d0bba4a5844d84ab094408946290222007003d0033166a2cca41907c08f7f22582c0003a007d00e60cecb33842319ca58e8a2b91b0224c55c0ac415a02bbc58081ee853901a609ec03400170a06132c172956423ec1c5c0139121261c169401696262c5a361c4f71663⟩,
⟨5735,0x3641a6c12507803500e106d03601ae09d0480180090028,45,0x10ef21c43f309f91359226c310c62292aa278c582c838128a240006b0aac15991468477051987191b622a203800e451d144a586290018002e515c8d809ee224c47d8890930e2796376c38b8ea7152658dcb1d0d87⟩,
⟨5738,0x7203880e106e83601920c60548274110061,6,0x99891fc1e063c24633912c⟩,
⟨5739,0x34d824a110078038019a0c704001d20e106e03681b00d706803181780a9050026c120088,16,0x35047107e6116124aa43e087b9096274645548b60d870030005c98711f6⟩,
⟨5743,0xd3608b43ec1a808083a41c20d806b83181820a40440184082028,11,0x41f472212951ddc1c0063793181468361c8fb0717⟩,
⟨5739,0x1b20d3609284380e907083681a0011,73,0x15429002268a398e3a03e60d7482f033b16e62d0c2ee903a1f024f7484b13a322aa59ac8b613301e064498ab815a007ba14e413d84cb2ac847d88908068002e4f2c638966a2b625698acc956f2ab04804a0c91fd23f859bcaff92002cbe515cb3395de0b4a00b4b13162d08463a9c6ed8a932cba58dcb1d0d870e2e598c1729588004e4c384f711b0⟩,
⟨5744,0xdbde9b035019e0ce06301f00de06e03301820a4050027413409004401840a004f0268104050019,21,0x164d1a6c5210294815402b63ee06fc8e4411343bb83800fa81f0258b400b8d87224c47d838b8539⟩,
⟨5745,0x1a6c04f02400c204f02080dc034019,8,0x292451f826d01540bba58b400b8539⟩,
⟨5746,0x69b03ec1c008003e01ee0e606082d814009b048018409e0410140070034019,12,0xe32163087786042ce24a5044d05a52c4c58b48fb0717⟩,
⟨5747,0x69b04cc2280e006d835010007c03981bc0d806b83181820a4050026c12c090044018409e0410140070034019,13,0x88821fe28cc38c870012203a28b39107c1b0e47d838b95ff⟩,
⟨5739,0xd9069b049421c07483841b4011,60,0x113459c47228e432ce6161cb380b43160031a09ac935716f859acb3795ff19a65664abd965f23fa480c900120624023394a2b91b013dc5534ab815a0099655908fb1121261c31c4b3516672bbc56202118ea72cc6376c6c38a932cba58dcb1d02e52b62569838b80270b4a00b4b13162d⟩,
⟨741,0x6c834d824a10e03841b4011,47,0x59c487785871f022d0c7ca089a26b24d5c8ed07191b623c24741166b2cd4599c7538ddb15265974b3184cb05ca5778ad895a62b1055c0ab2154d0846361c8d816372c7427b889311f60e2e009c890930e0b4a00b4b13162d⟩,
⟨5712,0x6c834d824a10e86a019c09b03080dc032011,45,0x1fd2cda01f869b14d42c9a59400601481290814500330a93243047fc6618e820e3243bc302167104f6034c6728d8700d0005ca2b91b02c6e169401696262c5a4c388fb0717004e0f704f7058716862dccb1d0423⟩,
⟨5725,0x1b20d36088443a1a807483041780ba05b0250110028,12,0x283050a4745903e1ddc4a1038c8d8728ae46c08fb0717⟩,
⟨5731,0x6c834d824a11088743500e905b026c128088030813c02200c,32,0x29240d0ca3885ed0bf20d740fd05dd031243bc4ba165d04f82a4c8ff8068002e515cb1b963a224c4c382d2802d2c4c58b438b802707b827b82c3889a⟩,
⟨5731,0x1b20d36092843a1a807083601ae0ce05b026c0c2011,49,0x616010617b41ae942e0bba40f8a0c10ef21fe3a2c38c88411dde3a08b31964a00ec59b4ab28e4118b641586ec04cb09aa594000b8d8728ae46c089311f60e2e009c890930e0b4a00b4b13162d07b8228444d09ee16862dccb1d0423⟩,
⟨5735,0x1a907a83c81d00d806b8324110087,7,0x4cf46e70f051d4e4f2cada958c⟩,
⟨686,0xdd56c834d824a0f003841bc06102b014009203700d006402200c,32,0x17d418e4423853f10a22e1c410881503120ab810104232c485898b16930e07b809ec28a147e28fe5350a3a14812a565208a81948000cc27b80340017⟩,
⟨5738,0x3641a6c12506a41d00e106f03681b00d7059026c128088030814006e011,41,0x112c16003dfc03a033b055c599454996672080108c8d816372c7444988fb03dc13dc2f082c395712b125788ac615a32b1609ec26a8e5d1b0e1c5c0139121261c169401694572c4c58b40340017⟩,
⟨5739,0x3641a6c12508c03c01cc0e207001c20da06c035c1940c804f826c12a06102800dc032011,51,0x33389c88d3615de4f7c99314181d02327853a8c74157c2c00137027500fc01d003e94d4055c0300a40947e2cca14500330a93084633946c38d1b28ae58dcb1d002705ca0f704f713cb1784161c13d8068002e45547ce905a0b4a00b4b13162d⟩,
⟨5738,0x3641a6c12503a01c20da06c035c19c0b604d82200c2011,49,0x1672241050986348e811b9c3c00753966b2cd447d8afe13cb16e64e08adb958d2b4e56f8ac495e22b185814ad1958b22aa4a10877967109aa3974b318d870e2e009c890930e28ae161c44d0b432c7427b821185a5005a5898b1682e5⟩,
⟨5739,0x3641a6c12508c03c01cc0e207003380e106d03601ae0ca04f826c11206102800dc032011,36,0x160001d081e02ae243e59948a2966b15263ef46ed8dd1084658dcb1d0717004e4484987157605ca0f704f70bc20b0e09ec03400171c86361c8aa90ef0b4a00b4b13162d⟩,
⟨686,0xd9069b04940e106d03601ae0ce05b026c0c2011,52,0xfc535015714812cca14500330a9323fe330cb35166b22aa59c413d84d52b465788adf15a72ae23974ac6958b2b185624b31938216e62d0c2118d8700d0005ca2b96372c741c5c0139121261c169401696262c5a56dc17283dc13dc2f082c3889a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5731,0x6b1b4d821d07903781b40d806b833c1820b6052028013e09d04d8138082028,23,0x581c79e920824204a50a0c1434229628e459f0fbd0e3241e46fc10ef1c8637908fb07172aec57f07558d87⟩,
⟨168,0x6c834d824a07d03841bc0da06c02f813c06102480e806e011,50,0x7d90fa822d83e008b09400226c4c5c30b164a2a9c59b4b0995e32aca21c862d8e5e1cba3ce026580a802a80198a401473014c108c03400171bc8361ca2b91b0224c47d838b802722424c382d2802d2c4c0f7045085ed0bba58b40c489ee⟩,
⟨168,0x6c834d824a07083681b00d705b026c0c2011,49,0x137e22583f248b60df92bc228d077795b41e7a0a507848f0026b247fc6ed8a93015044084ba10f821ee598c75593a316c00ab844d0de41b0e515c8d816372c7458784f711f60e2e009c890930e0b4a00b4b13162d2ad456dcae182e5⟩,
⟨686,0x92836c19a06d02e016e0a604f026c12c036,4,0x11104a2887c10f7⟩,
⟨5731,0x19e070835c19e0be05b828013e087,2,0x73f13a3⟩,
⟨168,0x3641a6c12503841b40d806b826c0c2011,61,0x148000cc51cc54981f31e0001d06348b0022c240f013d958d2b4455c826a921f0e002208724105e1bee37441be8b730e3222203d491552cc643bc8a402ae1c8a244074500a80846361c0340017236058dcb1d112623ec1c5c0139121261c169401696262c5a55d8aca156a05ca0f704f70c71⟩,
⟨5731,0x19e070835c1820b7050027c134087,3,0x39f48a41155⟩,
⟨5738,0x358da6c12507302020f207303941c20ca05802a414c09e04e826813009404801840a004f,25,0x15b160014509900a93284e4cec74a11b32b1455c881d8c6e18d2005c6c3963713dc44988fb1121261c1354b13162d⟩,
⟨5739,0x6c834d824a080039417c0b00500268128061028006402200e,28,0xcc520054994731d2807ccac5033b2b4416848b08d872c6e58e8893130e0b4a00b4b13162d23ec1c5c01383dc13dc09ec0340017⟩,
⟨5738,0xd9069b04940e6070836819c0be058029813c09a04c02500c2011,27,0x55d4ae1103b2cd431b8b35835d27042dcc5a184232c74449838b802722424c382d2802d2b6e1774a0c02e528ae1354b13162d⟩,
⟨5739,0xd9069b049410107c03981c20de06d033c17c0b704d02580c2011,66,0xfe833b2cda51d057900bd29022c9c28a006626fc2a4ca13933b19862cb874a15c023662208ac515732ae440ec6370c691ac8339468d96372c74449889095b72b860f7082f141828ae09ec03400170a0613547240719251422208fb091018e23a28aca02e50e2e009c2d2802d261c46c06c396262c5a27b85b0161e⟩,
⟨5738,0x6c834d824a07083681ae0be05b82680c2011,45,0xb2e18ce4df881d903a2ae22208ad095a222c259ac5b0166a1c901c649ee92a925504a2882f088a111046c0b0f112623ec5650adb95c31d141c5c013891018e23914b31957605ca44842d2802d2c4c58b49870d87⟩,
⟨5739,0x69b33f821d0ce04001fc0e607283841bc0cf06503181780b705902c015c0ad052028013a09a04a018409c028,18,0xafc126a2852562892606fe0e002d005970c671f5640ec7be0d8723ec1c5cae195f0⟩,
⟨5743,0x6c8044a0e607282f01700b205802a414c094,5,0x1429207e46cca2b91b0⟩,
⟨5739,0x1b20d3667f043a10007f03981c20de06d033c18c0bc05b82c81600ae056828013a09a04a018409c028,13,0x137e2cd640e8ab9166f236047d8adb8e8a0e2e361ca0c1457⟩,
⟨5744,0x78039410007083781b40d8067832c14009d,4,0x22d844b09bf937e⟩,
⟨5746,0x1e008003841bc0d8067833414009d,3,0x45b09c6112c⟩,
⟨5747,0x358c21d07f03981c20de06d034419e0c6057018409c04d0208064022005,17,0x1f328e80df4a408b3e00cc493054993a126b258dcaf803dc04f601a003a0417⟩,
⟨5747,0xd63092844821d08003f81cc0e507083781b40d806783181600ae056829013a0950308064022005,20,0x24803e189260f9e168045b0b398b002ce459c0af009ee224c448498715b72b8657c05b0161e⟩,
⟨5739,0x6c834d824a07083681b00d706782dc0c2011,46,0x59f124c1ba21c08382958a2ce659aca0c128b255041e475593a316c0005cb1d14572c3c449889095f005ca3a287228a392542491c90f9250253413547240a332cd402a04f70717004e1694016930e2360361cb13162d⟩,
⟨5747,0x6c834d80c803201840a004f020807c032011,19,0x1f40fb827528e8535063a148128fc14500330a9319ca346cb1b963a07b809ec0340017⟩,
⟨5748,0xd3608741ae0c9054829812c08e,6,0xd38ea71bb6361c00c0017⟩,
⟨5738,0x3641a6c12503841b40d806b82dc0c2011,51,0x20600521646255051d0b2694182902521064f051400cc59cc54996741f982dcc5a1966b09aa39209280a332cd41774b318e451d14108c6c38068002e515c8d816372c74449838b802722424c382d2802d2c4c58b4abb155305ca0f704f700a8⟩,
⟨5739,0x8f018409e04101b807c032011,3,0xee424805ed⟩,
⟨5747,0x1a9ad3608741c20d806b832016c0a004d01840a004f02080a0032011,40,0x3341aa413a88511a5001f40c483f720f207cc0418dfc06fa26c87dc0e7d22aa390c2ee966b28e85350a4914b2293e5204a3f051400cc2a4cb168d87003055d81ee08a1113409ec0340017⟩,
⟨5749,0x43a0e807083601ae0c906082d81520a004f826810e041,18,0x94a0efe284c3bc46fc914b146628e483c8fb81cfa455472195762bf84f2c6ed8ea7⟩,
⟨5747,0x1b20d36092843a0e106c035c19c0b604d0184032011,27,0x5248a3f166b02a81774b3a91ff2ce614e400b8d8728ae58dc4f70717004e448498705a5005a5898b16889a16862dccb1d0423⟩,
⟨5749,0x3641a6c10e83841b40d806b830416c09d04d0240050018,26,0x91b8f942cba55387be103a1de055944390fe61c82397482b0dd809961354b13162d1bc8361ca2b91b0224c47d838b9121⟩,
⟨5750,0xd9069b049421d0748184032011,29,0x1fd199c01f869b147429a8593406014812908145003304121526486090991ff19863394a2b96372c741c5c01383dc13dc09ec0340017⟩,
⟨5751,0x1b7ad9069b049411007083781b40d806783180a00490100044018008,26,0xb380fc92bc44e8498a958c06fa3338b3681f303fa33948d8161e13dc1c5c0139121261c169401696262c5a56dcae182e5⟩,
⟨5752,0x6a6829014606401600ac0500270110010006,4,0x34a09b813a8a93⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5751,0x3641a6c12503841b40d806b83200c2011,60,0x2bc645b098b0f3d271844b069b0841160059dc101016500fa59e0a3a14d429965934060148128fc521028a006608242a4c67280181bc858908d816372c7447d838b912107b827b85e1027b00d0005c5b0161e27463aacb398d872cec59d4b3500a8004e4c382d2802d2c4c58b421182e5⟩,
⟨168,0x1b20d3609281c20da06c035c0c2011,38,0x7e496701bf228d0af08eef1d0456d014a0f0926b2376cb3b96761d564e8cb3996752cd402a02118d8728ae46c0b0f09ee23ec1c5c0139121261c169401696262c5a56dcae182e5⟩,
⟨5738,0x1b20d3608741d00e106d03601aa0cf064830413a028,26,0x9e9103e283043fc81d8e8b0e3256c8aba8eef1d04371c780029426b23a98a2b91b0224c47d8890912e20b8376c6c38717⟩,
⟨5744,0xd9069b049421d06e03681b00d0067032418c0a004a0184032011,21,0x165020762268aba8db11e000a50a2b91b0224c4c382d2802d2c4c58b48fb16761bb6361c38b8027⟩,
⟨5712,0x6c834d824a10e86a019c09b0440184032011,8,0x113459406d88d8723601c5c0139676⟩,
⟨5712,0x3641a6c12508742000dc06d03601aa0ce066032418c0a004d8184032011,35,0x452094390f8207c48dc8b0933a1f283ea07828f832b4656d4ab8954e2b165630ac49650084646c0893130e23ec55a882e05a5005a5898b1696761bb6361c38b8027⟩,
⟨5712,0x6c834d824a07083681b00c90630184032011,34,0xa0c132c1d163c1477795b32b1455c881d965018d24d5cb3811b0224c47d8890912e20b8376c6c387172cd459d89de00a828ae0b94013930e0b4a00b4b13162d⟩,
⟨5712,0x3641a6c12503841b40d80648184032011,26,0x823158927a44cb077794181d203aa8b280ddb1b0e46c08fb0717004e44b882e13bc0150515c2d2802d2c4c58b4b3b02e5⟩,
⟨512,0x3641a6c08c839c1c20b00548050018008,8,0x24c31d01000cb319ca005c68d947e⟩,
⟨5738,0x6c834d821d0d484641c20d806a83201780a905002741200580280080028008,29,0xa5d04ea412863a13d2193c5060100084104040cec7c195712b1a562467296242c4c58b468d94572c6e58e8897105c28fc5350a3a1481⟩,
⟨5712,0x1b20d3609281c20da06c0184032011,52,0x257c34d8aba8b3b1f0601f819d81fb14682104741166a28e85350b2680c0290251f8a42051400cc104854996502cec09ec069842319ca361c0340017236058dcb1d112623ec1c5c0139121261c0f704f7112e277802a017294570b4a00b4b13162d⟩,
⟨1464,0x6c834d824a11808b036c1a806c035416209b04c818402200c,31,0x2982dc06160bda177485888a121de43fc43e097414661c6442080171b0e44982d2802d2c4c58b48fb03dc13dc5928b368c5b0e2e009c98711b0⟩,
⟨168,0xd9069b04940e106d03600c2011,42,0x9e9103e283043fc745965d1ddc3a0872405b8067640ecab415651f0021c872e8f381bb0132c26a965020b844b89de00a81bc8361ca2b91b0224c47d838b802722424c382d2802d2c4c58b4aca02e5⟩,
⟨1464,0xd9069b049421d06d036014009d0480180050018,32,0x283050c8a149070207c43fc7f30a330e3236c4ab28e401cba26fc82b0dd809961354b13162d28ae46c04f71126261c47d8aca0e8a252c314838b8d87⟩,
⟨2172,0xd9069b04941a8070836016209b04a0180032011,80,0x1a6c50b44670d26148e323863a104214ec332cb368a592bc629385bc802118860bf4090831d16f830584c486db006811ac684835c06b60d74a9594c329de51d0a49164d067e5208a40947f28fc521024805ed02a817748778587084658c46728d1b28ae46c089311f62242169401696262c5a226c29c80d304f601a000b83be1082479c38b8a3413dc25d09450719004e4c3894b0c52⟩,
⟨2495,0x24a10e83ec1ea0f2072836817c0b805b82c814c087,9,0x1070255439149de13f227a450b8aca1608⟩,
⟨5712,0x11202f01620a004e8268128090,5,0x166120743df0ab9154f⟩,
⟨2172,0x3641a6c12506a01c20da06c02c4128011,60,0x28e800d0a408b7c0bba08386210e420964577c71e957127e440ec9ea912e27783a80a0c09bf207e594086f887c28ae46c089311f62b285820450889b1d141c5c6c380d304f601a000b83be0b700b9489085a5005a5898b168423108228cc51a09ee12e84a2838c8027261c4a5862900a8⟩,
⟨2495,0x1b20d36092843a0ee06f036818c09e01d00dc032011,17,0xb3e06ba0df419f947e092017b40aa05dd084658b400b963a005a14e41df09ee⟩,
⟨2495,0xd9069b049421d06d035c16e0b105000dc032011,30,0x73e10ef137e49309ee934f255441c07500e450b4a00b4b13162d23ec55d8aca15f01d14361c51989ee23ce477038b897425141c64013930e⟩,
⟨2172,0xd9069b04940e106d0360162011,46,0xa3a1481040405505be033b21de31087c196502bc455c4ac5158c2b1221f082e112e277826fc51a071910825890a2b912611364a58629053904f601a000b83be0b7002a01729121261c009c2d2802d2c4c58b421189ee⟩,
⟨3708,0xd3609281c20d805d82e016009b0300070032011,41,0x15e22b48310c8b08b7c182c359001a046b06b8530ca3a1492067e5208a40947e092017b40aa05dd031243bc880897408464498890930e0b4a5898b16889b18a414e413d8068002e0ef84f70587⟩,
⟨5738,0x6c8033410007083681b00c105e02e81700b7058028013e09b04381800a2011,11,0x2c0020b0c351686569461411612c74515c8a40b7c⟩,
⟨5744,0x6b1833c0e106082dc15209f044821c0a2011,8,0x168610448a90a930f52376c6e89637⟩,
⟨5738,0x3641a6c12504641c20da06c026c0a2011,43,0x14544990c1908262a4c780158d0e0059c0b350b7c19ca361ca2b91b02c6e58e88931576252c228444d8c5213dc43dc73e087c0b70448498705a52c4c58b421180a823ec1c5c013802d2ad40b94b269484⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5747,0xd9069b049414008803841b40d804f8140060011,49,0xd6422c21834ad207762ae80d7c7c18b43277845488aa912c0f522c001be807400e60cec04181fb1b0e58e8a2b912623ec1c5cabb089b04f601a000b83be0b700b9489080270b4a00b4b13162d084627b843e1148252c3148054130e⟩,
⟨5749,0xdeb04041c20c103d81c00d403b,8,0x12d635746ac164a199c4c5c98c1315⟩,
⟨5738,0x1b20d3609282320e106d0360136011,58,0xa048fbb0f523744a190e820e0047c041f958a2b4a56888b096750a7e214440a8189080459ccb3514c328e85208a40947e290833946c39457236027b889315762bf8226c2c39148211643dc73e087c0b70448498705a52c4c58b421191f60e2e009c016956a05ca4a5862900a8⟩,
⟨5751,0x1a6c10e84001e40e106d03601820ba05b82c014809f04e82400c0028,36,0x286050607e093d2243e30ec7d30ff118843e0c89713bc22a445543d492131bb6374474107002b965788ab8958a2b485684ad11161224c47d889095761d141c5c6c39148⟩,
⟨5753,0x1b4cd3608c01d20e706082f016e0a9050014009202000a0044018008,11,0x51cc00d81fb02ce049841f8c8e28645098b168017⟩,
⟨5753,0x6c834d824a10e87042020e106e03601aa0b7058027c032011,43,0x412499d9429283059e40370a93067659c06ed8f831d041c00ab8958a2b4a5690ad095a21b0e346ca2b91b02c6e58e889311f60e2e009c890930e2aec034c13d8068002e0ef84f7105c0b4a00b4b13162d⟩,
⟨5747,0x3641a6c12506a01c20df06d0360136011,70,0x6ae8b53298a1fecb39861a2ccc100869c8c190a2a59945498cc32ce0376c741070019ca346cb1b91262aec45200f70de41b0e12ac01c166a1142226c1df09ee04f601a000b8d64262c4c6098b8b4322a458e8b3c93bc22aa5004b3b91b028ae43dc73e11f60e2e55a843e05b822424c3801385a5005a5898b168423252c314805402e5⟩,
⟨5744,0x3641a6c12503841be0da06c026c112011,61,0xabe2ccc51c40fe84021a72306428a9665152659c06ed8ce51a3658dcb1d1576229007b8b35089b077c27b86f20d8704f601a000b93162cf20cec7c195712b1259cc9de1155224c5004b3b90f72ad439f02dc112123ec1c5c43e129618a402a01728027261c169401696262c5a46c0a2b8423⟩,
⟨110,0x1b20d3609281c20df06d0360136011,75,0x599855c8d39183207ec64705150822599441f942600dc2a4c9a9133f1e00069cb38033b1f0655c4ac695892ce659e45a193bc27623f5c8a9140122aa339400c0d1b2c6e58e889315ac1d14452084581ee2cd4226c1df09ee1bc8361c13d8068002e4c58b3b90f72ad439f02dc112123ec1c5c43e129618a402a017280270b4a00b4b13162d2360515c211930e⟩,
⟨5733,0x1b20d3609281c20da06c026c092011,62,0x55f166828e2020c2010d3918321454208966519ca346c0f70de4095600e0b3508a111360ef84f7027b00d0005c98b167728ae2d0c73f163a06fa5788ac615a32b161c006e88df000dc55d88a410f71cf816e089085a52c4c58b421191f60e2e00b4ab502e5261c361c94b0c52015046c0013887c⟩,
⟨110,0xd9069b04940e106d0360136011,74,0xb3a854202ae141c35094c3003451d0a3a947228ee07cc03a0b0014ba4d5c5be0f051e0047fc54996652b6a5634ac607001ba237f01be8df000dc3590b3b84a5095600e0b35114821ee39f02c38ce51b0e515c8d816372c7447d838b95762ad44a58450889b18a414e4069827b00d0005c1df05b801500b94890930e004e169401696262c5a108c4f7087c⟩,
⟨3708,0x1b20d3609282020e106d0360192011,51,0x51d0a4081f306ba05502ee833b168639f47c0957126b24ec49d80b7c2b123a1038011ff1bb658e8a2b91b0224c55d844d8e8a252c314838b8d870a7209ec0340017077c16e005402e52242009c2d2802d2c4c58b4211887c00dc28e498709ee⟩,
⟨5733,0xd9069b049410106d032013c060028006402200e,33,0x93218321494201056701060cfc19e8ce528ae58dcb1d002d261c22841df05ed13dc12402ee964d29085248a3f14742902055044d8c522c5a14e400b8423⟩,
⟨5733,0x6c834d824a080836819009e0300140032011,27,0x24c828a8c1908040d70b3294c32c9a5208a4201540bba108cb168ce5002e515c98708a1113631484f705391ac82a4cb1b963a⟩,
⟨5731,0x69b043a10107903841b40c105f02dc1600a404f8274134028,16,0x2ae2562481d870020b83744a0093bc1f6e39f484596631b0e44988909576⟩,
⟨3708,0xd9069b049410107083681b0011,37,0x9320a2a3064b268413290859940aa1663152639f051c8ce5002e515c8d816372c744a58450889b18a427b829c85b801500b94890930e004e169401696262c5a108c43e006e⟩,
⟨5731,0xd9069b0494100070836016009a0300144092011,27,0x487c928129a1f4c45847c095a52aea578c621112c160010405be163a224c47d838b802722424c382d2802d2c4c58b494b0c52⟩,
⟨5733,0xd9069b049411907b03681900b705000f806e03100f806402c011,16,0x8de149442888180312449898705a5005a5898b1683be13dc5918b269484⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5733,0x1b20d3609281c20da06c032017e011,57,0x15df2ae231087c0938c22580cec5800b4304041894052166528e8520424901540bba242c487914813643790b12112623ec565044d8e8a252c314838b8d870a7209ec0340017077c16e01729121261c009c2d2802d2c4c58b421189ee2cc62a4cb1b963a1cf801b843e00a8⟩,
⟨5734,0x6b1b4d819c08803841780a004e826812005002480c0040008,11,0x3e04896033b160008083128de41b0e5890b13162d⟩,
⟨110,0xd9069b04940e106d0360190011,65,0x52508de20f4428966d10420624201166628e8520424805ed02a817747db8cc31ba2375c741070023e055c4ac515a52b4256888b096652cc62a4c6c38d1b28ae46c0b1b963a224c47d838b9576252c228444d8c520a7209ec0340017077c16e005402e522424c3801385a5005a5898b16842313dc21f00370e7c⟩,
⟨110,0x6c834d824a07083681b0011,45,0x147401065204b29083f02a817745be0902121e45207420eeb1e8247fc6ed806e1cf821f01df05390b703a2894b089b18a402a021180171bc8361cb1d1457236027b88930717004e448498705a5005a5898b1682e5⟩,
⟨168,0x43a0f207083681b20c9,3,0x4ef09b09363⟩,
⟨1464,0x1baad3608142900f806e03541820a9052028013a07202c014009200d,12,0x2cda562869b1572157c2b0c7c1807e0676339400b9126⟩,
⟨2172,0xd9167404ce1f607c03981c20d906b03541820bc05c0290140031,10,0xad1115e23144f5c4860829252c226c5ef8841⟩,
⟨1305,0xd9069b04940e106d03580a0011,70,0x7aa8cce16003a0869b01652cec31b028c82720788314863a087c193c50604ba02001042062442081fb03fa16e06728de41b0e346c8d8112623ec1c5c0139121261c57f09f2867b28fc034c13d84d500d05350a3a14812a565208b23164d290805705ef801713dc43442118a93015001b8b1b963a225c4ef017294570b4a00b4b13162d⟩,
⟨1464,0xd9069b04940e106d0358062011,41,0x20010f80c9042091b0224c47d838b802722424c382d2802d2bf84f94069827b09aa01a0b23164d290805705ef801713dc434421196262c5a4ef062904120a322a4c054006e05ca515cb1b963a⟩,
⟨2172,0x3641a6c12506a41c20da06b02c002200c,46,0x9f491611452242cad195e2207c562cac61589236044988fb0717004e4484987015c17be005c33d84230a06135486889ee20b8169401696262c5a4f389de089b252c31482090519152602a003702e528ae58dcb1d05b8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<90 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x82010001f803e007a00f001d803a007200e001b8036006a00d00198032006200c0017802e005800ac0150029005000980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c02311f92cbc01140220043) else (if page<3 then 0x18c031406200c30184030406000bf017c02f405e00bb017402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab015402a405380a6014a029005180a20142028004f809e0138026c04d00990130025c04b00950128024c049009101200234046008a011202200438086010a02100418082 else (if page<4 then 0x20a0410081810217f4040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7 else 0x28a05100a181420282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106))) else (if page<8 then (if page<6 then 0x30a06100c18182030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146 else (if page<7 then 0x38c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a0310061cb3c0186 else 0x406080810082002cb0023c0ff965403fc07f4b2d81fc03f607e80fc81f803ee07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7)) else (if page<9 then 0x4840904120023f047c599811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e08181028204 else (if page<10 then 0x4fe09f813e827c04f609e818582792cb209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca099013194c804c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c09141220243 else 0x5840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a4c149029105200a3c147028d05180a2c145028905100a1c142828405060a081408280)))) else (if page<16 then (if page<13 then (if page<12 then 0x6020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e610f828a417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c3 else 0x6820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f81f6063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030a06120c201838306060a0c101818302) else (if page<14 then 0x7020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a18342 else (if page<15 then 0x77e0ef8b3583bd07780eec1dd03b9077020f81db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c18382 else 0x7f606241fd03f907f00fdc1fb03f507e8009c1f98a2b07e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac59b81ea83d407a60f481e883d0005a0f3c1e703cd078c0f281e483c82cec0f141e203c3137e0f081e083c0))) else (if page<19 then (if page<17 then 0x86c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094172806e084610882108420083e107820e841c0836146420d04190830105c20b04150828104c20904110820103c207040d107a16e0206040b081410242040407080c1014432840408061008200840007fe0ff81fe83fc else (if page<18 then 0x8ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437 else 0x96c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c0477)) else (if page<20 then 0x9e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c04e84de09ba137026d967109b4136026b84d609aa135026984d209a2134026784ce099a151c26604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7 else (if page<21 then 0xa6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148cb2885220a42148028f851e0a3a147028d851a0a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f5 else 0xaec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15302a5854a0a9215202a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b0535))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a62c9c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc0577 else 0xbec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42db85b6) else (if page<25 then 0xc6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31102860c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a2cc0182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f7 else (if page<26 then 0xce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b0635 else 0xd681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b0675))) else (if page<30 then (if page<28 then 0xde61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af8b3106bd0d781aec35d06b90d701adc35b06b5 else (if page<29 then 0xe661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e06597438107010e001bf837e86fc0df61be837c86f80dee1bd837a86f4 else 0xee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b011c1d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a8734)) else (if page<31 then 0xf661ec83d887b00f5e1eb83d687ac0f561ea83d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba0773 else (if page<32 then 0xfe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b4 else 0x106620c84188830105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f4)))) else (if page<39 then (if page<36 then (if page<34 then 0x10ea21d0b32087310e221c0437886e10da21b0435886a10d221a0433886610c8218cb2b086210c2218042f885e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883c107620e841c8838106e20d841a8834 else (if page<35 then 0x116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a2210157088311042204440087f10fc21f443d887a10f221e043b8876 else 0x11ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6)) else (if page<37 then 0x126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f6 else (if page<38 then 0x12e825cc4b9097112e025bc4b7096d12d825ac4b5167512d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936 else 0x136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc89982cd2265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb0975))) else (if page<42 then (if page<40 then 0x13e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009be078e26f44de09bb137426e44dc1657136e26d84da89b4 else (if page<41 then 0x146828cc5190a31146028bc5170a2d145828a85140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f3 else 0x14e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35)) else (if page<43 then 0x15682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a75 else (if page<44 then 0x15e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2cec5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab5 else 0x16662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af4)))))) else (if page<67 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then 0x16e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c00842ce859c8b38166e2cd859a8b34 else 0x17642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b93172413645c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b74) else (if page<48 then 0x17e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb3 else (if page<49 then 0x186030bc6170c2d185830ac615165c185210906140c27184c30940d80c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe45fc0bf717ec2fd45fa0bf3 else 0x18e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31))) else (if page<53 then (if page<51 then 0x196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c71 else (if page<52 then 0x19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc921b259b02a68cc8198e3318b298cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1 else 0x1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a966d19e833cc6790cf119e033bc6770ced)) else (if page<54 then 0x1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c else (if page<55 then 0x1b5236a06d38da61b4a36906d18da21b423680b2a8d9f1b3c36746ce0d9b1b340f306cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c else 0x1bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0599c6e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa)))) else (if page<61 then (if page<58 then (if page<57 then 0x1c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f887a91be037bc6f70ded1bd837ac6f50de9 else 0x1cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e28) else (if page<59 then 0x1d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a86ff1d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e68 else (if page<60 then 0x1dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea8 else 0x1e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c0414a0f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee8))) else (if page<64 then (if page<62 then 0x1eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b88721e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f27 else (if page<63 then 0x1f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f952cc23e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f66 else 0x1fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c59d07de8fbc1f763ee8b278fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa5)) else (if page<65 then 0x2042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe62ca03f947f20fe3 else (if page<66 then 0x20c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c8231045208859bc82190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a40908119022 else 0x2140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c8311061))))) else (if page<78 then (if page<72 then (if page<69 then (if page<68 then 0x21c0437c86f10dd21b8436c86d10d821ae435886a808b21a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a1 else 0x2240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e1) else (if page<70 then 0x22be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909672 else (if page<71 then 0x233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b09160 else 0x23be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0))) else (if page<75 then (if page<73 then 0x243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900965f240047fc8ff11fd23f847ec8fd11f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e0 else (if page<74 then 0x24be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220 else 0x253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c649889309260)) else (if page<76 then 0x25be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0 else (if page<77 then 0x263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e0 else 0x26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d34b2d134c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320)))) else (if page<84 then (if page<81 then (if page<79 then 0x273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca02a09b2136326c44d849b0135f else (if page<80 then 0x27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527880f2c9e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e else 0x2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd)) else (if page<82 then 0x28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d else (if page<83 then 0x2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d else 0x29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca2992531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d))) else (if page<87 then (if page<85 then 0x2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de else (if page<86 then 0x2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e else 0x2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e)) else (if page<88 then 0x2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e else (if page<89 then 0x2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de else 0x2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 48, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5744) : wantedMask i=outRhs i := by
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
  · by_cases hh67 : i<4288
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
      · by_cases hh61 : i<3904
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
            · by_cases hh60 : i<3840
              · have h := outPg3776 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
        · by_cases hh64 : i<4096
          · by_cases hh62 : i<3968
            · have h := outPg3904 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · by_cases hh63 : i<4032
              · have h := outPg3968 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
          · by_cases hh65 : i<4160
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
    · by_cases hh78 : i<4992
      · by_cases hh72 : i<4608
        · by_cases hh69 : i<4416
          · by_cases hh68 : i<4352
            · have h := outPg4288 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
          · by_cases hh70 : i<4480
            · have h := outPg4416 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · by_cases hh71 : i<4544
              · have h := outPg4480 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
        · by_cases hh75 : i<4800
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
      · by_cases hh84 : i<5376
        · by_cases hh81 : i<5184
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
        · by_cases hh87 : i<5568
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5710, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862) j)) : ∀ i<5744, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
