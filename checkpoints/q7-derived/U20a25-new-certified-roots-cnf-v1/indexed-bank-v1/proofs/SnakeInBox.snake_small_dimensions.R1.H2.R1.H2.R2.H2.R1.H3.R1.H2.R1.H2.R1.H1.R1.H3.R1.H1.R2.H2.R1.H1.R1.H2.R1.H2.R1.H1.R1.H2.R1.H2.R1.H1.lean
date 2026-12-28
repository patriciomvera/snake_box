import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<97 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2eef02bb780840110f1008100a022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060302a531c304073e54031d0c09040486172eef038b181018300f071a0807090e025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,539) else (if page<2 then (0x33e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010131b8374009411f2e0702318a018008391f1816070202a101a916320107100313090234df0211070730060301b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce121001070741090232a701de02110707053c08023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061103050800,530) else (0x36da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040332c701af0f3a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201f008070315050203f131f9041f0e2f4010080201c3041903045a2d712f8602d33008182717130b0b110e04019d5b30e672020c2f180f0a100b0301ef381801a807211718080433b62f091728034620080502bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b0220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c044505052c01f931c30407013d5729070a0201872d02a52d32a8045c350803378a010603c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e50917280301850408050900,552))) else (if page<4 then (0x338c02d17a031c090107300903019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a080230a302a3473907091f1138180a0203f12eef018b01c03f09081837043d0206130e0101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0c050c00,607) else (if page<5 then (0x30fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c06032c33a4081c0520100f141302020617250f020c038408020b02151e13090236da28020636fa081904060e1f07012eef02b33d43081722370802319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0204875a2eab03b3082f0a0720090330a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b09180318090133e9600711070d04072e160a01039538040612030315080104872eea1c03a901880502049d2eef02eb055b1f090107370a0231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070202b358183d0a091827080201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac09760302021107032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f01390714050900,621) else (0x318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070204872f8503b318072216070333c6280f06220811070231f320700303049d2eef02f0431828011609082b0b01028f021d11020a0229080101805b150c030917070236da301d0328050130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d08072005021f01402830050332f003a641071424060331b87a064017050301b728081804023485120807110f060201c11e02042e33e776060417060401ef010801bd2001b608120807120e090202a301af11030501da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a070106240801018701c92f2fd501fc03091834401f080415230f012d33f901df120e050301af1138030401c01f19030430fc0190084f11070321050900,619)))) else (if page<9 then (if page<7 then (0x1c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b015b018631ad01f0030c090810201f1701180755100102ba33bd14532450060132d16b04086a1b4b070133a31812025a1804084909012d34b60470111b060236da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34b2042054111f070235a60b010705050301e131802d01f00e0a07270a260d0b0802031c100233a34c030c1018060202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070231bd0198481f050438380808010e0c0201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802022d31fa02ac090c1b246008031c01032d0186339d07180c350c0331170b030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07193c050900,632) else (if page<8 then (0x30010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c020180711060600,366) else (0x517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b623182007180602019c2f8502bb01c00f210603049c442eac03912218012f0f050c0b04019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b0201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070800,551))) else (if page<10 then (0x33df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e02201906050c081000,577) else (if page<11 then (0x2020020204a201036201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509051c080a00,455) else (0x3af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f38018621050536ef1008070811060336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050430bf02b71001a8040501b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a015b32f5107e3b050333ef0f071208071917080230a403e102380710060234f20e0821040334f20e1118040301c0012e09040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a080101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030104822002023808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d031c0207060236cc4d1f0203040d0701083808090400,461))))) else (if page<18 then (if page<15 then (if page<13 then (0x36da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c41060401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d010202033030080131f3120e3e3a260601032119040f240a0700,442) else (if page<14 then (0x423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b030536da0c410309180c0700,438) else (0x1c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c06084137090601200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120e0900,382))) else (if page<16 then (0x201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012eea1b01bb0191021c3107042f8501bb01af141d100603318a1c03110c03090418780a015a01f930fd110707110f0a15140b022eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a203043180202071040201b5442eab02d2070a07090f1918116f0d022eef03aa1b030330a302f32f090c0e6e08100900,585) else (if page<17 then (0x32914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030332a2374003021030020230b801c00197030320200202200103101010030101e230fe02ca0709111f48180702380c0233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050431a701b8280e02030507423720100c0233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e050233af01034001032008020201bd120e0a18050302060202040408110400,464) else (0x3903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c01028f432eac03b3370a1f1804080a0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d03032e30ff01f00f09384f0703101002025a32ef07081502050c2919270f400d0120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca370920110500,515)))) else (if page<21 then (if page<19 then (0x1a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c01060399010603953804060e10140700,416) else (if page<20 then (0x308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c03012108014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137071110160700,427) else (0x8781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050131df403a400602060101bd120e0a18050119080002d22eac02ea081001b106012f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e1805032eef02d90110070208071918070a0c022f8501ba01b917390503019d2f8601b10a01b60a2010080709016f0d01121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030230a302cb260a0f05040818070901470d0232a73831030202ea40092d2b2806012eef029501801e170b1f1604061f0b01019d2f8603a3077005022eac03a31003042eef02ea211f0927060303a310081f40050230a303a211081f310f19080130a3028b01a8181f200907032f85028b43250b370e083f030608180d015a01b42ef002ef0204160f19110611060a0f101811120130a303a3170861100601018042020418031c090107300b025a01b4442eac02da1502040d090f1009110609181f0918140201ca452eef6a01e818070d0d28172a0c0501ca452eef018201d0110c020b06091f091721091611045a01b52eef02d21f1109181008092709070f111011022c01e32eef02cb07180902010c09280809170619101107090816013288010431db047c030201f7319f38060e7004180800,659))) else (if page<22 then (0x33d970070f1305022d01b401b52eef018301e00e020305073909260a0f0220010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a030320010308010334ef0110030230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f030320200202201802025a01b52eef02d20817040608180810111d0a0812050b15081501348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e05190600,491) else (if page<23 then (0x403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140190600,405) else (0x31a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e10050131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e04d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a20200606010180601f060338060230fa01802503183f061b080201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10031b0600,445)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x19d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db01800301308601e01c06010d701c0800,495) else (if page<26 then (0x32ee1031601f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f09090629011f0900,508) else (0x1800103400818030101b5019d1731ba0e2a070307071107570a160f0134b1370203018a01020180010340100202020e0202040c0202080810030133ae220e560c020b07015a01b42ef002f1051539060908060a1f1107081001133810700721060002860180600f10063b070101b5328d01800f4011072039090132e95f210f52022507025f30700504030180601f030204380701028e30b71b02eb0f08491f0901370b01018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6005052eea1b01eb01806006190901070a020180601f0309053007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac0180470830050232f003a740030421172108010180400b34031e060135ec10102638051c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f20060201b46f4531bd01090309070502020206100f30093709140232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a0702018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090132e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c0602019d2e30e30180221e48070335aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f090810200800,623))) else (if page<28 then (0x31f0054a0a0403400315180307264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030101b5432eac6b01e30c280188080231d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030331ba20180703070718080332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204328804084f0402028f2eef02da10070a06072eef02d901100702080719180a0430aa019f10340f0611070332b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a0848040331d9023b03032eef03b302042eac02eb4803040390230204329c0602043288010531db010502043703032eef03bb020432880c2f0303202020030134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c210400,390) else (if page<29 then (0x50010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040036de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c030080703022407003f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c848020231ba2513070307071877090132b801037131b102032eef03902303032eef02f03f03042eef02f03d0204086f07016a01012704140304018b01c01827110718096709013f0406070711080a65090132b80103432eac03b303032eef039023370402712dfe03bb03032eef03902b0303328a01042eef03b3020430a402f03d0204082f070231e40718050c2d40210800,429) else (0x33b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180250200,384)))) else (if page<33 then (if page<31 then (0x35b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b4010532970c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff10020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b0e280700,470) else (if page<32 then (0x1b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f07012d35b8020331d9018f020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c020230a403e10207070a060330fe03e1021001070720080101e334d7060103021c1f080133d41f18030302e8308803ee08102006025a01b42ef002da1705150f191106080f0a1f0f022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130a402a301af0f211906022d34a30711101a070529024f0b032d01b432f60809070502020807191019272808110236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b024001031002060301400103100404290400,496) else (0x2c1ad73e020e05020c040201022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb07180731290700,439))) else (if page<34 then (0x18041023c04032f85028b01c01f200a060201b50c1e2505050201b5019d31d930110f2848080334a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad83e020e042d0700,385) else (if page<35 then (0x5b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232f31b1040111621070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e21030332ae5807091817080812073f0b022f8501db3001cf060a20070201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b654304052eef01082eac028b018523180504432eac028b01a808100604019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0a07300900,596) else (0x1004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f08020390235703024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a33703032f8a02c93014330503019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b81018040332a9180a1504031030020231f201d429020c0c24070234a2093769040334ac3505051748060334a2404821171006012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100001f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f101130300e00,443))))) else (if page<42 then (if page<39 then (if page<37 then (0x31a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a0101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb203957c0402712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18040531da350a0e090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e310400,492) else (if page<38 then (0x802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e10110151360900,526) else (0x368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a060202e832932807071a06032d33a901ff0819050334ba40291018050301b4339501401916060434a20f3148040534ed3601060f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e15141605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024002370300,551))) else (if page<40 then (0x18733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070132f102041e01710829080101b633c60906013069070235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f80711100120370700,480) else (if page<41 then (0x180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030102f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070135aa20204811050301f807050c040301fb04080911050233d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301f807140d0f050233d401f8071110010e11080101ff03020c0720060233cd7c07071811080908015b33ae22132d37280703010605060709061a06380a002e2d34a22020018a370700,515) else (0x4002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060133ac04086503091325080101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b07090133ac01043381067a030232fb4071060401019d329b096c02053a0700,513)))) else (if page<45 then (if page<43 then (0x32a7102831040101ff030204083006013291552b03012ed44302b34804042ffb01c106083a0e282021090133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c040301ff030608102006012dfe01b1018237072019091f22170b01039a0206010508040408040a02056502144005000180010132e15201f807141c12780801172ed9018a01c03f05040831400a0102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018002023d0400,515) else (if page<44 then (0x2d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050301fd0f3005020218070202d205020a0707020215110a0301c03f030e04032d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f06030815060233d018070415110708065b0a0133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0131c2110130070712070201f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e080111180803020c071f08025d01c0112e09081016080207029d071f19050607050c0e0217071a0f074a0b0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e48090130fe02cb0106050c0e19070a0709190d025b2e32d80e0a16020f09050a0a0c0230fe02ce0319051b07020807091801470e01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138400500,598) else (0x80802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c02020818020210102003015a30a402d20817050c18200a06211f0d0101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070101ff05030911050201a00f02070a05025a30a402f11a181011072009035a01b52eef02f11a0f0910111d0a090c0235ad0184010b100716070132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060132f301831020040233d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a010133830180400300,560))) else (if page<46 then (0x18001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040201e333cf086f040233d41064030201b432f60503090702030202020702113b4010015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c30410400,362) else (if page<47 then (0x100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e223f050132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800,391) else (0x181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189200402081802021b02d101990303101008490400,358))))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then (0xc04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f06013201ae0b070d031009160a02080c0206050203020a0305041e07090806013b100101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001804b0200,485) else (if page<50 then (0x1bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a08030e09071101091622080202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf1402070f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04012d34a30c0309180c140c2710204d0d00,423) else (0x3910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240404f0400,360))) else (if page<52 then (0x18001032004020202020403015b33e7671f04022eac03902337040334d001045b34ce020433f6010433d47a1807015906002d2ec5018003012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c010130fe03da1a030135aa2020480e140601080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602020101f80106111001570700349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b010312060103980105039404031110540600,381) else (if page<53 then (0x60200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e0501349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed04590400,369) else (0x1404060b070821070206070a070504081818090233cc0408170406201040090131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f31080101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010703090804291807021f0302043807030e2809011801c818070903050729090333c90718090305071118190a021f0908010e0a181808025b33ca2304120c180712090233e8071119070315070332ef18070502020f29080401a001901f090f19060533d0081704061808100f09035a30891b02cb06120e020305071d0c040b0f030c0309070504030d08070c070c050403050818100c030a0d021f050c010e0a170111070a02180703020c071907090f07030c02019e01c902151003050741090332ef1807050202080729180a035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c03010404180301021002020808105f0400,617)))) else (if page<57 then (if page<55 then (0x3a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f2140600900,373) else (if page<56 then (0x100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1080402640500,370) else (0x40408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020333b40c0241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f31080230fe02cb260217180928080230fe02cb031c07042d0808210e0b0134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010132fa2b4f10040108020e03010804020202020c030133cf050182030232fa2b5703020808080301100206690400,379))) else (if page<58 then (0x32822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af094031050130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c6f0400,425) else (if page<59 then (0x3970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c03192040780800,468) else (0x19f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030a07070208070f021d09040703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f070302ca4603071001030b0803308d02d70a201005050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f020101870a0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b0401860300,505))))) else (if page<66 then (if page<63 then (if page<61 then (0x2c9100f110807100f08020117020f0f0920070307090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b02080504328101e010030507060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf1802201807110101870900,481) else (if page<62 then (0x1c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b070233c9030c090c020203050718160c030c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f030431d02817030707170703328801cf11071921060402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af18020632f6110e0a0719100f0803200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010101cf0107019f291108071f0301870800,505) else (0x2e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090102be0117020f050301e010090604031b01830401ca22040807040401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f19100f0a01870a00,487))) else (if page<64 then (0x3e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060131f202b10e013003150919090102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f1107170118070101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405030a0e020807082107036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050430fe02d119030204040b20090402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee070709071201870700,474) else (if page<65 then (0x4019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020131a402a501061110030507090233c9071d040305030442090110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060133c90721030503041131090102a40b071e12050202aa110601210f30070101cf10190601052b07010f0c0d0b041929070102b6010702af050901211728070101b70a040c040b06035a30a402cb1f0603080720090201f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060202bd100206110e0208071906032001c018070514060331a402a50106050c3007042d32fb01df0305338701d0020501c31c02050a0e0208071108070331c401b60a1f120504070402a507073a01070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308082001870400,503) else (0x291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab02020829100b030601880b00,576)))) else (if page<69 then (if page<67 then (0x2d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a0601080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a1226072101880b00,421) else (if page<68 then (0x240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020002bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050302d90f1217040330d60a0e021e0a0709070f018a0b00,456) else (0x1001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130018b0200,382))) else (if page<70 then (0x1f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e0301200838018d0400,410) else (if page<71 then (0x18731fa020301f72eac038a03033010020233ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c0301400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030131d802cb0711071819100f090140010320020e030102c0300c0309070602400103200402021c03080429030c070101b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f0302041801900700,417) else (0x2401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002ad0f0409030839070102b0250308043506010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c040301ed1804031904060604140a0102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220202001910400,374)))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then (0x1e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801950200,424) else (if page<74 then (0x2b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d09011010020101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d02113001980600,408) else (0x1e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f8070302134801990700,399))) else (if page<76 then (0x200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e0403112707014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e30019c0700,413) else (if page<77 then (0x8020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b08036a01e41c0903110311080204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c019f0400,454) else (0x1001020801020240020120200201380810030140010308040c03014001021001023008020202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040531a402b807030502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140020201a50400,331)))) else (if page<81 then (if page<79 then (0x10010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010333e0010310010302ba010402ab09020308200202021e0202041c020201f8070315040301ff030213182006010c030507150c031808012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a80700,443) else (if page<80 then (0x1fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be01084001a90500,403) else (0x4001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e0300709050102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070101ff05040118050301f00f090316021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b00900441a940202441a9302020e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff0501083a0801af0700,392))) else (if page<82 then (0x1f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b80900060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a11070701210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201b30200,505) else (if page<83 then (0x2100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a07072201b80800,442) else (0x80103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c03010208020204043801bf0400,373))))) else (if page<90 then (if page<87 then (if page<85 then (0x1f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e02021801030808020218060201c70400,313) else (if page<86 then (0x2af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c010302020201cb0400,333) else (0x1892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b318040201d40500,334))) else (if page<88 then (0x2a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f8502f001db0300,333) else (if page<89 then (0x1f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b707010801e90500,311) else (0x1c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f902970200,278)))) else (if page<93 then (if page<91 then (0x1b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd02bf0200,278) else (if page<92 then (0x18602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb02dd0200,280) else (0x1920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d0101018902ff0200,276))) else (if page<95 then (if page<94 then (0x4f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a10200,227) else (0x2901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015403cd0200,216)) else (if page<96 then (0x5901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e03f70200,258) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f20200,72)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6159 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6159, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1287,0x3593a6fcdd892c1b80da06b030016209804382040e006a0300104052018,46,0x42a8695104622083a9102a04d825b8bd102d7289436186a98d600a0e0fd8055850a184c40a4b1e17f71d7004d4a9a951d2a4e3650acb8b331d0e052c00b96700b921ad03f48e472b0a1f9848905aa2d146038c0397ff⟩,
⟨1290,0x6b2753b9bb08003e41d00e106e83681aa0d0064830010e04101d00e0060020,19,0x20c8a3086782f90057c54117781d5a309881015932aa853d8b45180e300e5ffc00b9527⟩,
⟨1287,0x1ac9d37892c1b40c005882a013008703501800ae041,33,0x2ab048e0364283850a0b921ad074387e92a3a54d40a587e60f6c2c5848916492ce05a28c071807061016a87238cec2ffe5fdc6ca158519e0005c75c0b17⟩,
⟨1290,0x1ac9d3783c41b40d506482c013608704081e40c0041,39,0x52e88ad136828143cb079b102229d243707919020254c4fb06c797762fa65e8cbdd17b82f7a5070a0e95982b263ac87568b451688601cbff8e5a1cd0586887a8eb82a6a5474a938d94⟩,
⟨1283,0x1ac9d37e6e84960da064830015009804381a80c005702080c0052018,20,0xa061410292961a2fee3ae0a9386db2a3a3650743850a0a0e2c5cac28cf01c8e33b094797ff⟩,
⟨1283,0xd64e9bf37424b06d03241800a804c021c0d406002b8104060029,18,0x12382ab01b2140c3f31649301c601c18405aa002e1b6ca8e85071b28391c67617ff⟩,
⟨1283,0x1ac9d37e6e84960dc06d03241800a804c021c0d406002b8104060018,62,0x33c04a5147e2a9001214811d6404eca078c601ba4578c79602d729d22dfc79190200a0a408c636035f08b211783db83ef2fd0141029885250a5e14ccb45180e300e005c7118e5a1cd05868bf495350db6565c2818c2620523a1c2850507251e54747238cec2ffe549c6ca0eb8162e561467817f7⟩,
⟨1283,0xd64e9bf37424b06e03681920c0054026010e06a030015c082030,40,0x28865738afc8d8f283454b4a3097a32f785f20bdf17772ef05dd079002d7048e03642b205032c926038c0380171d7054d4a9386db2a3a3650743850a0a0e2c5cac28cf01c8e33b094797ff⟩,
⟨1285,0x359224b07c83c41d00e106e83681aa0c9058021c102041,23,0x5580aa5956c2c1a511ca0d152d28c23ac8bde17c8168c5de075690202b265550a7b18072ffe3ae0a8e9527⟩,
⟨1685,0xd64e9bf37424b07c83a01c20da06482c01500980438104062018,10,0x1f7843a2fd014c427d85330b544a3cbf488ef⟩,
⟨1283,0x3593a6fcdd092c1b40c906002a013008703501800ae041,42,0xa2195ce2bf2363ca0d152d28c25e8cbde17c82f7c5ddcbbc17741e400b5c12380d90d2a231828185051d0e142836d95272a3a54d4b24980e300e4a3c7238cec2ffe3650ac28cf0002e3ae058b8507⟩,
⟨2025,0x1bd7d0067443c210007f83f41e80f106e03401740b0054028012208a04380f0060028,17,0xe3c283c0cf009b140a0ef243681ba13ec1e8e5eecbe897222f465e84bd28017⟩,
⟨2133,0x37afa9dce8e6e849610007f83f41e80f107083701a00ba05802a013009104381e40d006002c015c09203c01800a0042018,26,0x4ba8c2913882ee426981941704136c63615600c7855a49818d441b101fa4bf90a4e09f614ccb4d85aa21ea4a3c00b8716⟩,
⟨2133,0xda86c8f53b9d1cdd092c1fe0fd07a03c41c20dc06802c015009804382040f206803001600ae04902080c0050021,33,0x17bb2f4650546c4156c2ad255806148dd20312286414e097509e613c026c80e0055a215436e86e80d821c58b24969b2de26038c0383080b54005c75c0a35⟩,
⟨2838,0x6d43593a9dd0066e849610007f83f41e80dc06c03401600a804c024410e06803001600ae04902080c0050018,20,0x2885f443f497a1032c0f18233969b21ea4a3c7238cec1b2805f4b24980e300e5ffc00b852f⟩,
⟨175,0x3593a6fd2167472ec24b07c03201800a804802040d405702080c0040005,10,0x5783f60d1458f0c0718072ffe43d49478bb5⟩,
⟨6159,0x6d43647a9dcdd092c1fe0f1070837c1b80da0680310160098048821c0f206802c015c092018,18,0xb8f0c221ee006746130bb903282e08636052e2ad24c0cb4d980e300e005c1e30467⟩,
⟨175,0xd64e9bf37424b07c03681a00c0054026010e06a030015c082030,58,0xa217d10fd25e846c4180f29ea0f1858b0467015e5fc852705310a5e172417188552d140c202d510f5251e391c67617f71d702c5c7118e5a0a0e5fa451a8dfb1d642c2c0be96492b263650acc0b0517a8339472b18062c3439a05da958519e0052c28180172ce06038c0397ff⟩,
⟨324,0x1ac9d4ee6904960e106882600d406802c015c092005,12,0xa6201b80cc8ca72d366038c0383080b54391c67617ff⟩,
⟨2025,0x6d43647a42ce887842000ff07e83d01e20dc06802e8160091045021c0f206802c015c07002c,17,0xa19138837484b894151f1e502841d10da27d85eecbe897a32f425bc4c071807⟩,
⟨2133,0x36a1b23d4ee6e84961e008003fc1e20e106e03681aa0d0058028013009104381e40d006002c015c092018,4,0x301e53d46c40d86⟩,
⟨175,0x3593a6fcdd092c1f00da06002a013008703501800ae041,64,0x143227106e90971282a3e3ca0507b721b41f0042997bb0fd25e8c42a83f6078c293821d053109f60b8c35c88ef015e0510acc15931d642c146fd8b0b146a2f5072b18062de2339418405aa21ea4a3c7238cec2fee3650ac28cf01d702c5c7118e5a1cd0586828397e902fa2ed42819649301c601cbff8017⟩,
⟨2025,0x1ac9cdd092c2000f907883701b40d606803201600980438180082021,14,0x8ff8d5a1ab01b7438b16021cb439a0b0d17ff2b203650acb9585⟩,
⟨2838,0x1ac9cdd092c2000f907883701b40d60680320160098048821c0c0018,14,0x8ff8d5a1ab00f1823396021cb439a0b0d17ff2b203650acb9585⟩,
⟨6159,0xd64e9bf3ff9ba12583e41b80da06803201800b004c021c10206002b8104060018,39,0x31b05a480a5252a18f0297129e1b1e36182830c2607ec1a2858b07e92c786038c0390f5251e5fdc00b8eb8176a580872d0e682c34391c67617ff2b203650acb958519e014cc29897e9⟩,
⟨6159,0x6b274df9ba12583e41b40d006403001600a804c021c0c005702080c0050018,54,0xbd1133b27da361caf1930328284d503bc8eb21ab4057c5a303f6078c3ab4613052e0122564caaa12db29ec603cbf90a4e0a6213ec29785aa251e5fdc75c0b172fd2580872d0e682c34391c67615901b28565cac28cf00f6e05f45da9649301c601cbff8017⟩,
⟨1356,0x6b274df9ba12583681a00c0054026010e06a030015c082030,25,0x54c09e0136417100e00ae41590c07964919ca33c018405aa1c8e33b02838bb5015e052c28180172ce06038c0397ff⟩,
⟨1356,0x3593a6fcdd092c1b40c0054026010e06a030015c082030,23,0x14c4171868a0dba30988e815520a9858f0c071807061016a887a928f1c8e33b0bff97f71b285fa45da8503⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨175,0x1ac9d37e6e84960da06002a013008703501800ae041,41,0x3290108309828100dd2aa84b6c69e0b1623a00fd821d053109f60b8c46b06b90a9802bc0be8bb50a065fa4b249656301c601c94783080b54391c67617ff2fee3650ac28cf0002e3ae058b8507⟩,
⟨1283,0x6b2737610007c83c41d00dc06d03541920c005802841360910438180082030,27,0x2208ae7096e1b1e5068a969461254c5e8cbde17c82fa25ddcbbc177523383c80b998f2f1f285868c0397ff2a3a549c6ca1597⟩,
⟨1356,0x37ae24b02680e006002f0148080022005,7,0x8781d2007e01640af8b1e1670⟩,
⟨6159,0x1babcdd892c1e20e806e03401800b0050826012008103f81340820300148080030005,23,0x20e4bf9111a149c44c0967850107ec15304118618108c19e07568aa4168c4a3c75c05c90fcc16a8b45180e⟩,
⟨6160,0x359224b08003fc1f20f107403701b00d506483001600a104c024010e060,18,0x967917a21b2502894f13dd2834363cbdd17a22e8440a8bff961a21ea4a3ca8e8d94⟩,
⟨1283,0x1ac9d37e6ec4960da064830016009804382040d406002b8104060029,37,0x2ab048e0364c078eb23020140c35a07ca2c926038c0383080b54005c7118e5a1cd058683f30c2620521414a9a8e870a144a3ca8e8e4719d85ffca938d941d70561467817f7⟩,
⟨1007,0x1ac9d37892c1b40c906002a013008703501800ae041,33,0x2ab048e036427b83ef0b8a16f021686b911a623bc2818e870a1454d4b24980e300e4a3c18405aa1c8e33b0bff8d942b0a33c000b8b170a0e1f983db00af⟩,
⟨1283,0x1b50d91e6ec3c210007f83f41e80f106e03401740b0048822810e07903401600ae038,16,0x143227106e9096e282a3e3ca0510da27d85eecbe897a32f425bc4c071807⟩,
⟨1716,0x3841420980488078038018,4,0xc7a14088d1119f⟩,
⟨1283,0xd64e9bf37624b08003e01aa0ba05802a014009104381a80d006002b812408203c,41,0x25301b630a414e8bb918d85580ab48d880a065660ac98eb202a82c145858bd41cac6018b4d980e300e339487a928f2fee388c72d0e682c345fa83f30135002e0b403db11d01b28391c67617ff⟩,
⟨175,0xd64e9bc4960da06002a013008703501800ae041,45,0x15312dc04c8a250ead1ab435f428186b423a00fd827b82e30b8a16f021688d60d72234c477881102c62ed41f781350fcc1ed805785072ce06038c03928f061016a87238cec2ffe5fdc6ca158519e0005c75c0b17⟩,
⟨306,0x6b274de10007f83c41b80da06a832414008703000c0040011,29,0xc6318d81164a9f8c262bd45394a74841620405dd8bc2977a2f445e8079d0f2c1b0c354cb0d163c301c601cbff97f72a6a5474a938d94⟩,
⟨1007,0xdebea773759a312584001fe0fd07883841be0d806a8324142098037012806002000c0044010005,22,0xa53155d2fa8309803d835f07200e58112929518d818f02971569253c3510b1e16af251e5fa4ac99598⟩,
⟨306,0x6b274de24b06d03241620a804c021c10207903581800ae041,66,0x636115b08b254fc61315ea1e584088a7294e9082c3c8c81017762f0a5de8bd117a01b1e0fbc09903f60a620b84686027a00c804dc3cb17e800e03dac7591593168a2cec51a961a2c785924b38180e300e4a3c18405aa2fee561467800171d70298c43c0e2517fc5fa471895352a3a549c6ca09120dac391c67617ff⟩,
⟨1007,0x3593a6f12583681920c005882a0130087030015c082018,61,0x76d09a60e8074a839b0a3406c00e58c6e043c5ae4b49963508b201f8b6816d1184c2e888148140016c0af8048879607ec5fa028205310a6658f0b38180e300e16a8bfb801a002e3ae043c0dda1bde389cbf48e3117e45474a938d9412241b585998e87026402bc58b958519e0391c67617ff⟩,
⟨306,0x1ac9d37892c1b40c906002c415009804381800ae041,25,0x796058e5fa0123807001b215901f78b331d0e04c836b1649301c601c18405aa1c8e33b0bff958519e0005c58b80af⟩,
⟨962,0x3593a6f12583681920c0054026010e06002b8104060018,59,0x6c0327163512ea2a90b688e951d642e886371810016c0af83cb035f08b211781e117e80a0814c429285332c3458f0b38180e300e006800b88781bb437bc7128e272fd22fc836d8e31015e309881485052a6a3a1c2850132251e54747238cec2ffe549c6ca0eb8162e561467817f7⟩,
⟨1007,0x69bc49611808003a01c20dc06d03601a00c9054021c0d606002b8104040019,10,0x1fd07961aa6017016382d7048e03642b20017⟩,
⟨306,0xd64e9bc4960da064830015009804381800ae041,25,0x3c20d2a0fbc2828e870db6142809915272a3a54d4b24980e300e4a3c7238cec2ffe3650ac28cf01d702c5c71880af⟩,
⟨962,0x34859d107882c412206b,3,0x38b48db91b3⟩,
⟨1007,0x1ac9ce8e6e84961e107c83a01c20da06c034019a0c004c02040ae04101800b0040018,22,0xaf191eb2bf247fc9f5947a2b5020e8bdd97c60a0c5e8cbd097a22c34391c67617ff1d70565cac28cf0⟩,
⟨145,0x6b274df9bacd1892c1f20e806d03601a00cd060026010206002b81240820300160080022005,30,0x6360b49014a4a5431e052e253c363c6c303ef2c784a3c7238cec1d7005f4b24980e300e5ffcacb809105c60c202d517e92b0a3650bfb8cf0⟩,
⟨1007,0xd64e9bc4960da06002c413008103581800ae04902080a4048005,42,0xaa90091184c0fd834503c2149c14c42978cc30ff0382002402e305d0052036b09122c7859c066383080b5443d49478e4719d85fdc6ca0d1919ca298c42817e91c6205f4b24980e300e5ffc3f302d0⟩,
⟨1046,0x1ac9d4ee6901c20dd06b03541300490120060010005,8,0x883098281155425b66038c0397ff⟩,
⟨145,0x3593a6fcdd092c1f20e806e03681b00d0064030016009804382040c005702080c0058018,22,0x488c2607ec1a2858b07e92c786038c038cf021ea4a3c7238cec2ffe5fdc00b8eb8176a14cc29897e9⟩,
⟨145,0x6b274df9ba12583681900c0058026010e081030015c08203001600a4048018,37,0x68a0dba30988e815520122330c3fc0e0805d00520b1e1670198e0c202d510f5251e391c6760d1919ca05f4b24980e300e5ffc298841605a02ed4bf480172b0a3650bfb8cf0⟩,
⟨1118,0xdd5e74449610007f83c41c20dc06c03541900b0053028013009104381e40d606002080f0040018,23,0x47f02970d570d3650788ad140a1ea038b49f617bb2fa25e8cbd097a51b0c29382978e3114c64740acc0b3b⟩,
⟨1283,0x337424b07f83c41d80e106f83701b40cd06202c0140098048821c098018,7,0x5c787b80c220a5c55a498191d0⟩,
⟨1283,0x6a7737424b08003fc1fa0f107083701b40c405802801300910438180098018,11,0x5078ab617bb18445e8cbd08d880a06557461311d0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨145,0xd64e9bc4960da06002a0130087030015c082018,66,0xbd197881b103198ab4956c1ea42e5c636029c053a062428194f508bc1db8759004a16162cec3fc0bd41cac2c588e803f6078c10b446b06b901221058298961a1cd06018b38169b19ca391c67617f71b2856146780eb810a05fa471887e605a00fbc09b8a6310f01e580be9649301c601cbff8bb5026402bc58b8017⟩,
⟨145,0x6b274de24b06d030015009804381800ae041,34,0xb3381c82c9a09b02d606b909b2096002002e201c015c804882d00fcc04dc3cb017d176a04c843c0a63015e2c5cb249670301c601cbff8ce5061016a800d0017⟩,
⟨175,0xd64e9033a20f906002e413009003501000740300148044010005,17,0x82101661d486e3097004f204fca250a3f2ce06038c0397ff2fd22bf0bf70135⟩,
⟨306,0x6b274df9d1cbb092c1e20da06a83241800ba058826010e06a0300100074029,48,0x18c655a8af18c6c204453a41148459204054fc03f00ab2eee5e14bbd0c262f8e5f1038b101f28f4358005795d62b2e3a1c05c83f600c83cf8489161a2c7859c0c0718072ffe43d494797f7002e5fa457e15352a3a549c6ca0a42⟩,
⟨553,0x6b274de24b07883681aa0c906002a01300870350180080018,48,0x281e578c63614e908b240800559777184c5f1c38b101f290251e86b000af2bac565c74380b908520fd8032052502641e2452117e80a6213ec29785332c3458f0b38180e300e5ffc2d5128f2fee005cbf48afc2a6a5474a938d94⟩,
⟨1007,0x1ac9d37892c1f20f106d03541920b1050024410e060,16,0x1ab24a9c9678f3e2366586887a928f2a6a511ca250d602bac549ca8e8d94⟩,
⟨306,0x1ac9d37892c1e20da06b03241800b104c021c0d406002000a4042019,47,0x5ce4bd291131b0c4b6c30081320e1e1c441f794841ac00d841ba15d600483a1c5bd04741020371808400690556041c09a85592ce06038c0397ff061016a8ac297e915f8388c72d0e682c345474a938d9401b2005c4890716⟩,
⟨306,0xd64e9bc4960f106d03581920c005882a01300870350180080021,12,0x1e7c1c44a4d87890264586887a928f2a4e36501149585⟩,
⟨1007,0x4600ae029010006402800a,3,0x91c1558559⟩,
⟨306,0x1ac9d37892c1b40c906002c415009804381a80c0057,46,0x5bf9020012c5ddc61317c7203e51e8aeb1597147e1ce4067007007ec3cf8bf3149b2fd01e241f781322c345924c071807061016a887a928f2fee5fe4bfb15352a3a549c6ca00d904520244ac28cf01c8e33b0bff8017⟩,
⟨1118,0xd64892c1e20e806d03541920b0050024410e060,27,0x44d4aaa12cf1af64370bd1979b1e9c3d40bbb97741e8e3b9877610471e405c58b9997221e5e3e50b0d10f5251e5474a938d94⟩,
⟨1284,0x1ac9d3784041e20e10350168052019,8,0x1cac1570aeb0eb82c3439a0c0317ff⟩,
⟨1285,0x6b274de0f807883601aa0c905001a80c00570148064028008,31,0x57bc6c10ead29d239c46e90a22143213cc11e08100af03958c0316492de26038c0397ff198e5fe4bfb0e231cb439a0b0d151d0ab214106ca0ce5⟩,
⟨264,0x6b274df9d107c83c41b40d606483001740b9058028013009004381a80c004001800a4036019,38,0x30083f6010802bc0120c2614842de8aaa12db08e837183e5010800d2041cb38180e300e5ffcbfb95852fd22bf07118e5a1cd05868a9a951d2a4e365006c8559026a005c1558308⟩,
⟨1286,0xdebe7441800b602b810006202900d8064028011,12,0x49a20802e685cf0850109c21496492cfa2c001558308⟩,
⟨1287,0x35921e108003e41e20e807083601ac0d506482d8160087,12,0x2bf2510ca0d152d2f7640a8be317be2f465e88bd0151d⟩,
⟨264,0xd64e9bc4960da064830016009804381a80c005702000a4042019,45,0x154b2ac0523497d93032f944ae0bba155425b6361c6b08d860a0e0fd82830108288e51286b00d7d0a0a1410155980e300e339418405aa2a3a549c6ca00d9002e1c44387845e0e2c54d4ac28cf01c8e33b0bff8afc⟩,
⟨264,0x1ac9d37892c1b40c906002a013008703501800ae021,14,0x3c481080e22117838b153504520244ac28cf01c8e33b0bff8132⟩,
⟨1285,0xd64e7404960f107403681aa0c9058024410e060,3,0x11788d50d94⟩,
⟨264,0xd64e9bc4960da064830015009804381a80c0057,52,0x16fe408004b1777184c5f1c80f94642bac25c00670560147e1ce41fb00700a0a2908bf30a6f29365fa03dc878907de042009900d90452549ca8e95352c926038c0383080b54391c67617ff2fee5fe4bfb0d942b0a33c000b80911c463968734161a⟩,
⟨83,0x69bc2900f107083440d406802b8124010005,6,0xc48c2600a6554865397f7⟩,
⟨306,0x35edac9d37e9033fa24b08003701a00c805001c00d406002a00c0052005,23,0x5f18bd114641b0c25c06618e091d0e0bc00a79670301c601cbff83080b5436507118e5a1cd058685da8811⟩,
⟨553,0xd6481e40d806a03401600ae04d0248090010005,9,0xb86053837180c4872f2d366038c0397ff⟩,
⟨1286,0x1ac9d37892c1b40c0054026010e06a030015c042018,79,0x136c0de04cd18ec2acc738875719d201e06e300db03180a745c103ea045221081b488210eb601280aa07e717a83958b1f96b3162c598cb2f16602cc20fd81df8429122404c8029841605a020443f801350f125fb852117e80a6213ec29785332c3439a0c0316702d365bc4c071807198e16a89478e4719d85ffcbfb8d942b0a33c068c8ce50034005cbf48afc01222ed40840716⟩,
⟨1287,0xf807603981c20df06e03681ac0d0066831016e0af04f813004e017,8,0x2b341394bdf975918444bb897d9303⟩,
⟨1290,0x4cc24b07e83b01be0dc06d03581a00ce066831013c04c,5,0x12e82f3830a46111560⟩,
⟨1290,0x24b08003f41f00f107603981c20df06e03681ac0d006683101740b705802bc140091043813004e017,11,0x4a407b817332e445ef4a0f14060a14141c94784e6⟩,
⟨1290,0x69033fa24b08003f41f00f107603981c20dc06d03581a00cd06202e81600a0048821c0c004c01b00b804e017,10,0xa0f14062f763088bd197a11b1014284b80861⟩,
⟨1685,0x26c0e006002000ec06202e0108078036010,6,0xb31167507900f742de0845⟩,
⟨1691,0x375626612584001e20e5070837c1b80da068033418809f04081e40ea04c,13,0x14a41ce05f4c6140c0b1848558075912fb2606556c7568e71⟩,
⟨1994,0x1ac9d37e90049610007c03981ca0da06803101740b0050024410e06a03401800b00570260124070036017009c03c017,44,0x28084368a0f0c1e229e5eecbc0173f2f465e84bd28d880d363d3831f17ee0a143ab47388a2214103958b0d0e68300c5bc4c07180719ca43d494784f609e61398aad8e4719d85ffcaaa0c262fee56146780d94⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨395,0x1ac9d37e90049610006d03401740b0050024410e06a03401800b00570248114070036017009c03c017,22,0x8ff8d5a03161f287238cec2fee3650ac28cf016fe06246e917ff1c463968734161a1bec37180c60017⟩,
⟨1994,0x4001c20de06e034017c0a004f825811c060,4,0x2e7e5e948a78d88⟩,
⟨395,0x1ac9d37892c1b40c0054026010e06a030015c052021,77,0x171028be5640b0110970a0e30343e50f5425dc18f04b808612fcc5fb81fb07110316290834a95542ab637d86130dd21b8c06240c60b7f053813c026c84f608381aec489076e028801a002000e0051801283f688110fe01564b2496702d366038c03928f1c8e33b0bff97f71b28561467800172fd22bf00488e231cb439a0b0d07160ae433941568506176a042018405aa⟩,
⟨1685,0x1ac9d3784041e20e10350168092019,9,0xa080aca3958aeb0eb82c3439a0c0317ff⟩,
⟨1691,0x36a1b23d37e9033fb9d012584001e20e106d03541900a0048821c0f206a03001600ae019,43,0x30789e6178025dc5e84bd287ca1b101a6caaa0c261ba406245bf8f4e1432288814e097012ea18f827984f009b213d8504004001c037ec2b296492d365bc4c07180719ca5fdc00b82ad176a0c202d511d0⟩,
⟨395,0xd64e9bc4960da06002a013008703501800ae021,39,0x13644b800e0289428fc6ad0e870d361a543d711d014841c44537949b0f721e240c585720a0c1c58b24980e300e33947238cec2ffe3650ac28cf0002e02447118e5a1cd058685da8108⟩,
⟨1286,0xdeb81e40d005802b81240880380120030010005,7,0x28882540b9200480a70b4d96f1⟩,
⟨1283,0x1babd4ee90337424b08003f41f00f107603981c20dc06d03401880b0050026012208704081d80c005802b814409804601b00b804e018,15,0x302c64c0d4309a63ac82850503301c33c029797ee2fd014cc6130975⟩,
⟨553,0xd64e9bc4960f806d030013008703501a00c00570248100052018,65,0x50300f02dfc7568e710eae33a46fb0dc601b606300c40506033a3098114884206d220841fb03c60eb610a4489004a0fda28503e607e717a83958c0316702de2388c72d0e682c3414c4bf40533148413ec2d5128f0a5e1fc067280531c8e33b0b4d980e300e5ffc20b02d0026a5fa457e00172b0a3650bfb8cf0⟩,
⟨1283,0x359224b08003e41e20dc06d03581a00c8060026010e06002000c4052018,12,0x7ec2c58214891209f616a894785312fd22bf0bf40533⟩,
⟨306,0xd64e9bc4960da06002a013008703501800ae018,74,0x9b6156a204e5198af18c6c23d602948fe063c0a5c4a786c797a4184c5f20be397c52f8802c0a3203c60edc25c0099014105e0140cacb95902c0408a420b005305a020443f801350f125fb852117e809f614bc299963c2ce05a6cc071807198e4a3c18405aa1c8e33b0bff97f71b2856146780d1919ca005cbf48afc0122388c72d0e682c342ed4084018b⟩,
⟨264,0x6b274de24b06d030015009804381a80c0057,52,0x253c363c6c315542aa45e9061317c8008851e831f05ee2b2e13583c48cc31c123a1c51f823b05c00fbc07f069505c40ab42b900d90264062c5da81082c3439a0b24980e300e331c94783080b54391c67617ff2fee3650ac28cf01a32339400b8091⟩,
⟨306,0xd64e9bf3a024b07883681aa0c9058024410e060,2,0x2829535⟩,
⟨395,0xd64eb1c4960f8035815c0920400148064020005,30,0xb33167303900f74025014f0fee136411e05781cac586873418062c9259c0c0718072ffe33946638cec0034214043c00d90ab20aac18405aa⟩,
⟨145,0x3593a6f12583681800a804c021c0c0057,46,0x9ed083b10b225c0a2504d91ab403802b9018b176a04c841491d00e22101403883ef0ab21e5c06c8a420a66526cbf40abd10f02140531810801225924c07180719ca0c202d50e4719d85ffcbfc97f61b2856146780017⟩,
⟨264,0x1ac908083c41c207903501a00ae038,8,0x19c828c050a15d71d70601cbff8ce5⟩,
⟨306,0x5e00fa079034015c082038,3,0x28447388b44⟩,
⟨553,0xd3784001e20e106e03681b00c9050026410e060,4,0x1aa63cd0a8e9535⟩,
⟨1283,0x69bc2000fd07a03c81e20e106e03681b00c904d826410e060,13,0x12a62fa24a40b999775248e49307910fea04523cd0a8e9535⟩,
⟨1290,0x1b50d64ea7449610007f83f41b00d506803201600a004c81e40d006002c015c092005,28,0x33a5388a5314f829085070be891e52ed642f0bd197a12f445e940cb161a2d366038c0390f5251e391c67617ff23f0564c6ca1598⟩,
⟨1283,0x1ac9d37892c1f00da06002a010e06a030015c082029,49,0xa6911a60fd81fc1194248e49302850eb2168a014c216891216122f50168014b176a140cacc15931d5a04c808408101cac6018b38169b2de26038c038ce5251e391c67617ff2fee3650ac28cf0002e35c00488e231cb439a0b0d07e6⟩,
⟨1283,0xd64e9bc4960da06002a010e06a030015c082029,34,0x7918f342a3a052c4791777248a5f1cb998f9a28f451c8aeb125e2b2e58082818e5a1cd05868b38180e300e4a3c7238cec2ffe365000b8d7023f00244ac28cf0⟩,
⟨1290,0xd64e9bf37424b08003c41b40d6064828013208703c81a80c0029,35,0xfd805c904011e64f9095c12901ea64b6c6c3905b1f6e08a4b38180e300e5ffc9479585002e2fc8b9697222e665c587910f342c345e8cbbb8fea2a3a3650a9a8d70⟩,
⟨1290,0x6b274df9ba12584001e20da06b032413208703c81a80c0029,20,0x11e602e492283f80a145ccc7910f342a3a54d45f9161a2ce06038c0397ff251e365000b8d70⟩,
⟨1685,0x1ac903c81a80d005802b812408e038,8,0x1b8c28645c30b922de26038c0397ff⟩,
⟨1290,0xd64e9bf37424b07c036813208703501800ae029,51,0x55106100d8f282a5e04bd097b9184647948f595542ab656546130dd2031206305bf829c0d2a244802987cc17a80b405da850a021020403f38e56300c59c0b4d980e300e33947238cec2ffe5fdc6ca00171ae047e0ac28cf01c463968734161a⟩,
⟨1691,0x6b241f20f107083681b00d606002a0136099,32,0x26484790a0c9359268c4d208ec917f25464a909f21402248a4650be297572e6642f0a3d148128e4575892f15972c045ffc72d0e682c3443d48fc1585⟩,
⟨1283,0x6b274de24b06d030015008703501800ae029,12,0x15f81428281869b1ae002446ca0e4719d85ffc9478cf0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1290,0x6b2444221d0f003d81e80f107403701b00d5068032418c0a60500278128060,10,0xab513682bc653a46bd91e42ffe58686ca179b⟩,
⟨2287,0xda86b2753a23111088743c00fe07c03c41d00d806b03541a00c9050026411408704001f40c0041,32,0x1ba44ce861f0e3c184c2cc4aaa14f61a7814287d78fb12888416c7db90c31f724304b7f180e300e36508fc0e711cac6018bff961a1cd03cd0b9697be⟩,
⟨2287,0xd64e9bc49610106d030015008703501800ae041,52,0x87419fc1fc12530e2c23bc2e997a319c45ddcbba97741e442c907f50f3419de37ec7040eb21d5a0420aec15762bae3ae0b789705301c601c2d510f52fee56147118e5a0f6c140c51a8e560d3635c00488d941c8e33b09478cf0300c5ffcb0d0e68⟩,
⟨2839,0xd64e9bf37424b08003c41b40d6064830014009904381e40c0041,31,0x1b7c344904011e44f909480f532b264b6c6c3905b1f6e08a4c0397ff251e5614b9697222e665c587910f342c345e8cbbb8fea2a6a54746ca0d70⟩,
⟨2839,0x6b274df9ba12584001e20da06b032418009904381e40c0041,23,0x528834492a711e44a909228716162e5f44b9997751e443fa879a151d2a6a5868c0397ff251e3650ac28d70⟩,
⟨2867,0x36a1b2308003f41e20e106c03541a00c805002641140790340180092005,16,0x33a5388a5314a429085f448f2976b21785e84bd117a51b0c47e0ac99598⟩,
⟨2287,0x6b274de24b06d030015008703501800ae041,54,0xbd10d8f23ca55a45bf8c6c0538115015503f81666329c75901942b30564c5a28695160a2c245ea0dfb176a2c5c4778a352d366038c038ce5061016a887a97f7002e47e0ac28e560d3635c00488d941c8e33b09478cf0300c5ffc7118e5a1cd058683db0503⟩,
⟨1290,0x3593a6f08083e01e20da06b03241740a004d826410e060,29,0x50a25b63ebc7d8929020b63edca2217a32f7c5cccb96925929145ddcbba97741e443bd47f50f342a6a58686b811f82b0a55d8aec0d94⟩,
⟨2889,0x1ac9d37892c2020f806d02e814009904381a80c0057,22,0x6708bd41bf62ed42850eb22bb03ae0b78980e300e3394678128f1c8e33b06ca0e56300c5ffcb0d0e68⟩,
⟨553,0x3593a6fcd104001e20da06b03241740a004d826410e060,22,0x9480f5d07ec5cccb91155425b61194bbb0f2204523fa879a151d2a6a5868c0397ff1b2856146b817e6⟩,
⟨3085,0x34819fd0bc02e413207903a01a00b0057,5,0x9c412e0288892c8a3f⟩,
⟨1283,0x3593a6f12583681800a804381a80c0057,61,0x3f601943d7461312902aa84b6cb90172e032c5ca8b9597282f4a3e5c85e0c0d1ce23ab4599819917a837ec5da822916922908bf3125314de526cbf4078911de1ee42818e231cb45a6cb78980e300e339487a97f7002e47e0ac28e560d3635c00488d941c8e33b09478cf0300c5ffcb0d0e68⟩,
⟨2287,0x6f5f53b9ba12583f41e20e106c035419009903c81800b00570248104052005,27,0x5574a7114a629485210be891e52ed642f0bd097a22f4a06581fc042d0fee09f016801352ce05a6c87a928f23f0575cac99598⟩,
⟨2867,0x7842000fd07883701b00d5064028013208a,14,0xaae94e2294c5290a4217d123ca5dac85e17a12f445e948fc1598⟩,
⟨2287,0x3593a6f12583681800a804381800ae041,46,0x1a4007e03120fd861311d02aa4329c6c30b332fcc494cbf4079611de2f505da8b172b26575c59d96a8301c601c67290f52fee561400b8e560d3635c00488d941c8e33b09478cf0300c5ffcb0d0e681c482ff87188503⟩,
⟨553,0x3593a6fcd103e01e20da06b03241740a004d826410e060,2,0x114850a⟩,
⟨1290,0xdd584041e20e103c81a00b0057,6,0x7590ce12bb03ae0b78980e⟩,
⟨2839,0x1a9dcbb092c29010007083701b00d506802c014009904381e80d006002c015c092008,17,0x457053e511c5bf83f624b247947b210c321785e88bd2819621ea4a3c00b91f8⟩,
⟨145,0x1ac9d37892c1b40c0054021c0c0057,49,0x44184c180caaa12db162e1428489019904f41fdc1680bd4176a08a43f381350f2e2908bf3125329365fa055e88ef1c4e298c2818e560d3635c0048961a1cd06018b38169b301c601c672928f1c8e33b0bff97f71b2856146780017⟩,
⟨553,0x36a1b23d37892c2000f107083701b40d806a832414008703c81a80c0029,26,0x3950ddf1c783748a0c94e916fe2448810028c2f765dd816b97a32f44354c6c31670301c601ca9a951d026a005c3f38810⟩,
⟨553,0x1ac9d37892c1b40c9060828010e07903501800ae029,46,0xa2394492a964c549539560252055a49818eb21d18361c50897a32ed05ccc73897772ef23ab481015932aa84b6ca7b02292de26038c03928f2b0a33c0a688e231cb439a0b0d15352a3a391c67617ff2a4e36503f38810⟩,
⟨1283,0xd6484001e20e806f83681b00d606803241820ba04f0270136087,20,0x281e4ba0af195ea29d25068810179c21c65eecbbb172f2e645cc4b9812902ffe586887a9585⟩,
⟨2287,0xd37892c25009e04e026012007903500c0052005,7,0xfd829680b900d20c202d50810⟩,
⟨553,0x1ac9d37892c1b40c9060826010e07903501800ae029,31,0x53d86c790202f405dd8b9717300a064a4047988ef234c4b2497682292ce06038c03928f2b0a33c000b94d117e454d4a8e8e4719d85ffca938d94⟩,
⟨1283,0xdd587f02000f406e03040e80680328134088005,7,0x533c71e0ead0e54068cc07013b⟩,
⟨2839,0x1ac912588c44581fa0f804001e20e807203681a00cc06483041740a0,22,0xa4693f12a964370ab015ea288e5010a07941a28322b9857690e321ea4a3c5ae17332ed0578cb0d17ff⟩,
⟨2839,0x3593a6fcdd092c1b80da064830414009804381e40c0057,37,0x2470aca0374387852f259e2c5ca7294e920405eecbbb17ca05ae5e90bd197a22f405e946ae0d531b0c5924c0718072b0a33c000b94d12a6a54747238cec2ffe549c6ca17e9⟩,
⟨2889,0x22c0e006682000f106f83681820ba0500270136040,5,0x12a015da4a4087190f5⟩,
⟨3411,0x3593a6fcdd092c1b40c9060828013008703c81800ae028,47,0x3e44b9070f0ef646f4a24815f15da4c5429788f329364a945a48d872f465da0b9997772ef05de47568c262040564caaa12db29ec2c5cb24980e300e4a3cbfb958519e0005c5ae14d117e454d4a8e8e4719d85ffca938d94⟩,
⟨553,0xd64e9bc4960f806d032415009804381a80c0057,30,0x3385650af00fd82971321234c4b2497687161aa61ed81149649301c601c6728cc7061016a8bfc97f61b28005c0488e56300c5ffcb0d0e68⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3415,0xd64ea7449610006c035414007903501a00c005802b8124052005,31,0x3ab46c10e712ab61d5c6130dd21b8c06240c60b7f05380128653869505a01fb43f396702d365bc4c0718071c8e33b0bff8d941c463968734161a⟩,
⟨3417,0x359222510e87c038010007883b01b80d806a83401880c10580280114040,9,0x11e523fe565456715e3283c5058bff961a⟩,
⟨3417,0x6d43593a9d12587841e20e106e03601aa0d006203041740a003c81a0092005,28,0x21b450109f6941a1ba406900d18c26033a35647569313301c601cbff97a02f445eecbd18aed21c643d494797a416b85da0bd294d1⟩,
⟨3424,0x36a1ac90f804001e20d5068033418a0b003c81a0092005,6,0xaf1941629e20674bff961a⟩,
⟨3417,0x6d43593a9d12587841e20e106e03601aa0d006403041740a003c81a0092005,15,0x5064a7c14f929c435806ac90e321ea4a3ca6897a42ed65e88bdd97a3⟩,
⟨3417,0xda86b2753b9ba12583701b00d506803201820a004c01e40d006002c015c092005,21,0x70f237a03f8576852f254a3564bb417a5032c5924b4d980e300e4a3c5ae14d11b28391c67617ff⟩,
⟨3415,0x3593a9d12583601aa0c806082a014009804381e40d406803001600ae049,45,0xa3e149c357cbf40c6c09f614bc2970533177215940ca0a22170c33a46e301a31ce23ab461315932aa84b6c6ac81442fd21ed86ab969b2de26038c038cf00b544a3c00b94d11b28391c67617ff1c463968734161a⟩,
⟨3417,0x6b274de24b07a03701b40d0062030414007903501a00c005802b8124052005,42,0xaa20d88282a3080bd20c242f765e08bea17d3299e3ab4738955b0eae30986e90dc60312063014e004a12241a5416807cc0fce59c0b4d96f1301c601cbfb94d11b28391c67617ff1c463968734161a⟩,
⟨3424,0xd64eb1c4960f807883041740b10540260050005,12,0x7ec5f9806717e80f624fec8de93df2c926038c0397ff⟩,
⟨3425,0x2000fd07a03c41d80df06e03401820ba0580280136040,15,0x4b88a5c94042540507857694492f765da0bb10aef2fa65f54a6794ad⟩,
⟨2133,0x1b50d91ea7737424b0f004001e20e106e03681aa0d0058028013008703e81e40d006703001600ae049,22,0x22a03f618d814c4ab488550aca3ac85110e8c032833d05c30ce92d365bc4c071807002e5fa46c40e71⟩,
⟨3829,0xd64ea7737424b0f003d01b80da06803341880c105d02c014009804381e40d406803001600ae049,32,0x1d183384759156918445ee4a0b01a31bd0371842a8ead1ac20674b78980e300e4a3cac28cf0002e2d707118e5a1cd058686c414d11c8e33b0bff8d94⟩,
⟨3947,0x6d4364610007e83d01e20df06e03401820ba05802801360790340110080005,9,0x72a1bbe04ec6e915ef1c783584c071807⟩,
⟨2133,0x6b2753b9ba12587801e80dc06d03401880c105d02c014009804381e40d406803001600ae049,25,0xdc6034621547568f6b0312309877a8d88301c601c947958519e0005c5ae14d11b28391c67617ff1c463968734161a⟩,
⟨3829,0x1b50d9188743f81f00e004001e80f107603701a00c1058028011407903401600ae040,13,0xa2219d228fc7388de8159c3ab4a0b141e299e5bc4c071807⟩,
⟨2133,0x3593a6f12583e01b40d005d02a014009804381a80c0057,55,0x66c6e90ead27da4fc486e140428340690613019d1dea2bb4bdd97d12ed05e8cbd097a02f4a21546b0180721ea5fe4bfb0b5c29a236507238cec1c4639683db0d5929ea56449580d572b0a5fdc9478cf017a833946fd8bb504523958c0317ff2c3439a00488017⟩,
⟨2133,0x1ac9d37892c1f00da06802a014009804381a80c0057,60,0x299e5f44756955b2ec830987388dd215da06245110a19237a0a70279870f0d2a038015680fe0aca14bc95288550f6c3564b24969b2de26038c0383080b54005c5ae14d11b28391c6760e231cb44ac0947959129ea355c5ea0ce51bf62ed41148e56300c5ffcb0d0e6801225fdcac28cf0⟩,
⟨324,0x1ac9d4e892c1c20d105402600d406802c015c092005,5,0x7b62fd21fb40a20ca7⟩,
⟨553,0x6b274de24b07c036815009804381a80c0057,47,0x302c12980db0baa29402830c6e08560d7822a00ca05a01fb43e607e7026a0fd83db052d0a5c03f88d312c925da1c5842a814417a837ec5da82291cac586873418062c9259c0b4d980e300e5ffc67285aa2fee365000b8091⟩,
⟨2133,0x12583e41e80f207883a01c20da06c03581820a0,14,0x86b93fb27be4c5457710f5251e2d70bb414722f8851e8a4294d1⟩,
⟨3415,0x11888843900f407883a01b00d506803241820bc05c02c8162087,5,0x135123ba53a49009020⟩,
⟨569,0x36a1b23d37892c36c0f906402ec17009e04e026012008703500c0052020,30,0x6f40239010e519c637007712aa30a034503f612dc25d4296852e05e001a416808112c7859c0b4d980e300e0c202d510f5002e4a9c9478bb5⟩,
⟨569,0x3593a6f12586d81f20c805d82e015009e04e0260120087035015c060020,33,0x7c0bda01dc26b0975047603d4156857207ec0374297149a2fd21ed811c8bb52c785924c0718072ffe339418405aa21ea005c7118e5a1cd05868953928f⟩,
⟨553,0x3593a6f125836815009804381a80c0057,39,0x355ca8e823912242b8495192a42542469896492ed0e2c2154bbb97c72f8a5da0b99975d28f451c8a4295972b2058081148e5a1cd05868947958519e02d70a6880911b28391c67617ff⟩,
⟨569,0x3593a6f12583e01b40d0064830414009804381ac0c0057,54,0x31e0241055615e098186030a04361c30c97a31d6429dc73897771d183ab406e90201a54564c96d94f61a781f9c58b8d532a4e54d4b2496fe301c601c6728cc7061016a8bfc97f62b0a33c000b94d11b28391c6760e241c4e5fa47188e56300c5ffcb0d0e68⟩,
⟨2839,0x3593ac712587841f00e106d03601a00c105d0280130087035815c092029,53,0x13131d5a2dfc738850614440dd04e20f4712780fd8bf405310a66062c22b8054288e2b98bb417332e445e94b4d96f12b0a33c05ae14d11c8e33b071397e91c622f50672891204f40b4009a80170fce1fdc72b18062c3439a0b38180e300e5ffc5270a63⟩,
⟨1046,0x3593a6f12583e01c20dd06a82600d60570248100052005,18,0x47818b184c037420b155425b66038c0397ff19e05fdcbfc97f62fd238c409a82d0⟩,
⟨406,0x6b274de24b07c03681b00d0060828013008703581800ae029,38,0x57692a52ed02c5cbd28196082c244813d07f705a01f9c09a96702d366038c03928f2fee5fe4bfb158519e0005c5ae14d11b28391c6760e56300c5ffcb0d0e6817a82ed411c8ce5⟩,
⟨1046,0x1a42cfe88c42000da06082e81600a004f810006c02e,6,0x977885715da2b98bb41733⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨406,0x1ac9d37892c1f00da06c03401500a004c021c0c0057,56,0x14ee39c47568d802f4a10582dc05b90c7c17b826c824101c00ab407f056501b214cc5270d602fd01e543dc8796032c5924b7f180e300e0c202d517f92fec5614678001716b853446ca0e4719d8298c43c0e241c4e3958c0317ff2c3439a05ea0bb5047208a40488ce5⟩,
⟨2839,0x3593ac712588c41f00df06d03641820ba05002600d606002b8124052005,60,0x99e137c4e20b6112781418b39852106e813e01ee818b221c4b40314045725200150950144715da2b98bb417392e665a6c2d50b5c29a236507238cec10a021e07138e3117a83394958128f2404561467801350fce0b40489014f0fee3958c03161a1cd059c0c0718072ffe29385318d44⟩,
⟨3411,0x3593a4212587001b20c1058028013c09803c81ac0d006002c015c070018,26,0x49684c41444137c4e2093c28922ba8968063c0a5c1484299967d2de26038c038e3115622bb45ae14d11b28391c67617ff⟩,
⟨395,0x6b2758e24b07c01ac0ae04902000a4032005,21,0x194083813c00c580e001fc5924b4d8bd419ca1f9c0a787f71cac6018b0d0e682ce06038c0397ff⟩,
⟨3417,0x3593a4212587001be0d906082c014009803c81ac0d006002c015c070018,10,0x9500d5315da4a3c5ae14d11b28391c67617ff⟩,
⟨3829,0x3757a9dcdd092c3f40e106f836817409f04c01e80f206002c015c0920270120060010005,18,0x26984e61704301c677804418d855807498eb209f04bec9818667301c16a89478d44⟩,
⟨6159,0x2000fd07a03c41be0dc06803341820ba0580280136040,2,0xaae8d61⟩,
⟨1111,0x3593a6f12583e01be0da06c83401820ba05002600d606002b8124052005,63,0x115c0ca076d172428887388ead301e0fd88c50c26031214181ba110e25a014b877a97352ec83564be78b172d365bc4bfb94d11b28391c6760e2717a83394958128f2b224808ac28cf0026a012816807e71224053c3fb8e56300c58687341670301c601cbff853103162d70bfc97f62fd238c45270a63⟩,
⟨1111,0x1ac9d37892c1f00da06c83401820ba05002600d606002b8124052005,46,0x98a09d81d264bd449e0d5315da2b98be897ca2ed05cccbd097a02f4a362022b8a4e29a236507238cec14c6389c5ea0ce525604a3c67807e71224053c3fb8e56300c58687341670301c601cbff852103162d70bfc97f6⟩,
⟨1111,0xd64e9bc4960f806d03641a00c105002600d606002b8124052005,7,0x14bc22b818b2ff25fd85ae0e31⟩,
⟨406,0xd64e9bc4960f806d03401500a004c021c0c0057,64,0x17722e006038c6c2ac03a4c97d93031b105f3cbd2841612ea18f827804f209b2090407002ad0aca03645270d600a421e543dc879608ae4ac00cb0bd4176a08e4b2496af301c601c6728cf0251e0c202d517f72ff25fd800b8b5c29a202446ca0e4719d8298c43c0e251c4e2ff81148e56300c5ffcb0d0e68⟩,
⟨406,0x6b274de24b07c03681500a004c021c0c0057,25,0x5b05340d445c10bd4031231b05da8c262ac65474aa90ca7032c5a6cc07180719ca391c67617ff2fee365000b8229⟩,
⟨406,0x3593a6f12583681500a004c021c0c0057,15,0x2154acb95902c04065872d0e682c34391c67617ff1b2856146780091⟩,
⟨406,0x1ac9d37892c1b40a804c021c0c0057,21,0x3ef0f2c0374289932225921c580cb17e91c6208a4b24980e300e5ffc18405aa1b28005c5ae0091⟩,
⟨145,0xd64e9bc4960da054021c0c0057,23,0x2b68871972a2e584c5485d8f9723f035c0928125d032c53445ae009121ea4a3c7238cec2ffe3650ac28cf0⟩,
⟨406,0x1ac90f003c41b00d506802800f206a03401800ae041,11,0x564c7568d8602640420b78980e300e5ffc6ca0a35⟩,
⟨553,0x1ac908083c41c207903501600ae038,13,0xcef14503ac867a95d81d703968734161a2de26038c0397ff⟩,
⟨569,0x3593a6f12583e01b40d806802a014009803501800ae041,38,0x30082de25b634f06c302290af014c4bf487b61020065851a980e300e339466383080b54391c67617f92fec3650ac28cf02f403b48bf28ec4012243d49478e56300c5ffcb0d0e68⟩,
⟨569,0x3593a6f12583e01b40d806803001500a004c01a80c0057,39,0x3ac874613031d5a4ae0ac992db1b0c361c2ae01080a6220403f397e90f122bf011c980719ca391c6760d942b0a33c0bd00ed22fd05f98bf28ec4012243d49478e56300c5ffcb0d0e68⟩,
⟨1046,0x6b274de24b07c03841a20a804c02180d4057,29,0x1e400000a901eb814417041fb45ea0c6c1bf62ed4ab1951d23a0329cb4d980e300e339418405aa1c8e33b0bfb8e56300c5ffcb0d0e68⟩,
⟨1111,0x6d43593a6fce8892c3f819a07a03841be0dc06d02a00f206802c015c092041,32,0x12ea271074a8a192aba3a806e914a625b44b7c96892902ac04c0cab492a61d642c145858a351cd05bc4c070ce5251e5614678050a1c8e33b0c0397ff⟩,
⟨569,0xd64e9bc4960f806d03001500a004c01a80c0057,65,0x1129252030988b5103816cc4120388029c12241a5417102d00f981fb43f385200f122bec57e04571b10142875e8dfb176a5644a9392b01a2208e420b0e231cb459c0b4d980e300e0c202d50e4719d85fdc6ca158519e05c74b8597a02fa03b48b980ec02fd05f98bf28ec4012243d49478e56300c5ffcb0d0e68⟩,
⟨569,0x6b274de24b07c03681800a805002600c0057,26,0x2f4021504b015e015587960a442af411c9649301c601cbff8ce5198e0c202d517f92fec5fa0bf317e51d88024487a928f⟩,
⟨1111,0x1f60e303dc1c20df06b031c16c086,4,0x2ad2510c76b9510⟩,
⟨1286,0x3ec0f7077837c1ac0b6,3,0x510cafc95ce⟩,
⟨1111,0xd64892c2000f707883a01b00d606a834016c0a805002180d4060,34,0x98192b828860c04af5891227aa55b4a0d13eb0a0c536c22b95932aa84b6ca7b0d871b0c0c202d50d942ee85e80bd617b81da45dc0bdf8ebf2fca3b1087a928f⟩,
⟨1512,0x1ac9d37e5244960c804c02400d40570280104070029,14,0x1fa8532085a15c814607ed05a02044b38180e300e5ffc6728bb5⟩,
⟨1512,0x1ac9d37e5244960c8054026012006a02b8140082038,10,0x17185310dba5fa43db05e8061016a8bf28bb5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2520,0x6b274de24b06d03001500a004c01a80c0057,38,0x17105310e205fa457e05e8176a54748e80ca708ae0c202d517e51d88517cad417c41da45640ac28a3f28e4580872d0e681d86024487a928f2c34575811c8e4719d85ffc6780d94⟩,
⟨2839,0x359226612587802000da06c03541a00a003d01b00c0041,12,0x168c3ac87568d2c1d2c564c69e0d871b0c601cbff8d94⟩,
⟨569,0x3593a6f12583681800a805002600c0057,34,0xab00e952ac6554858b8abd1c4e38904ec144728be5758ac8160204723968734161a1c8e33b0bff8d942b0a33c076197a01da45fa0bf317e51d88024487a928f⟩,
⟨2520,0xd64e9bc4960f806d03601500a004c01a80c0057,47,0x86040802ab122425b83db1449147e14b4576949a262a17909528b4925b6361c6c304162ce06038c038cf0061016a876117632f403b48b980ec02fca3b1004890f5251e2d70a6882391b28391c6760e56300c5ffcb0d0e68⟩,
⟨2839,0x1ac9d63892c2000f806d03041500a004c02180d6057,46,0x251023c098813644e20ab112782b985768a4e21c615e0155855929341e582910e3114c65924b3e980e300e339466383080b54391c6760ec22ec63b48b980ec02fd05f98bf28ec421ea4a3c5ae0e56300c5ffcb0d0e68⟩,
⟨3411,0x6b274de24b116070033819a07a03841be0dc06d03401820a004a01e40d406802c015c092029,33,0xeb21d18500c75690db301e475c5a48c26254a2d98576829c12241a5450407ed0f980b403f396702d366038c038ce521ea4a3cbfb8b5c29a2391c67617ff⟩,
⟨2520,0x3593a6f12583e01b40a805002600c0057,63,0x45c086d9048225044389680aed0e202d2487182170aca0ab4a4d05200f6c354c75e8dfb176a362090115912a4e4ac068889d8082c2c5c72b161a1cd06018b24980e300e0c202d517f92fec56146780ec22e3a5c2cb9a17632f403b48b980ec02fca3b1004890f5251e2d70a6882391b28391c67617ff⟩,
⟨569,0x1ac9d37892c1b40a805002600c0057,15,0x2154acb95902c04276011c8e5a1cd058687238cec2ffe3650ac28cf0⟩,
⟨2520,0x66e84960f206f83601ac0c90500264110086,15,0x3b40914925920b6418c7608ec32e503b48b920ebf2fca3b1087a928f⟩,
⟨3411,0x6eaf4df9bacbb84041f80f106002a013607902080e8036011,9,0x5b008141924344843a2fd05f985410ead⟩,
⟨2520,0xd64e9bc49610107c03681500a003501800ae041,43,0x3614a7b09d82112426c1eb8d5314dc20406fd8e081462065851a85aa2b0a33c0bba17a01da45f94762009121ea4a3c6b802391d705344aeb957619de3ac8aec0e4719d83650c038e56300c5ffcb0d0e68⟩,
⟨2520,0x6b274de24b08083e01b40a805001a80c0057,27,0x28c040807e70f1227606778eb22bb0575ca688eb8300e391c6760d942fd05f98bf28ec4012243d49478e56300c5ffcb0d0e68⟩,
⟨3417,0x1ac9d37892c2000da06802a014007903501800ae041,43,0x3b60ab692fb1c784ae05988e7116881ed875694db102037ec704159325b653d869e01961b0e3618b7f180e300e391c67617ff1b28561467817742f405ee076917701d7e5f94762009121ea4a3c6b80239⟩,
⟨3417,0x6b274de24b07c03681500a003501800ae041,40,0x23c62dfcac9948a16ba1a545828bd420a837ec5da8ebc2a3a47406538d59146a5a6cc07180719ca391c6760d942e165ca07690091251e35c08fc02392b0a33c072b18062ffe586873409d8⟩,
⟨3829,0x3757a6fcbb892c1c20df06002a013807d03c81a80ae040,14,0x7460eb214224c0c40807e725701e2457e16f1301c5fa0bf30e71⟩,
⟨3829,0x1ac9d37892c2000da06802a014007903501800ae040,29,0x13151692497477a8ead2b264b6c6c38d86300e391c67617ff1b2856146780ec22ec65e8076917301d805f94762009121ea4a3c6b80239⟩,
⟨2520,0x3593a6f12583e01b40a805001a80c0057,38,0x3c487ed24ba2f5082a0dfb176a3af0a8e91d0194e3bd46ac89d819ca391c6760d942e165ca076917e82fcc5f94762009121ea4a3c6b811f8047256146780e56300c5ffcb0d0e68⟩,
⟨3417,0xdd5e7442020f107081e40d6057,4,0x16762af4aeb8ceb⟩,
⟨3829,0x1a6f0f005382000f107083701b00a003701800ae04a,11,0x2e085c00c6c176a3510ab1951d194e36246c317f7⟩,
⟨2520,0x1ac9d37892c1f00da05402800c0057,42,0x53b8e710c323ab4300959325b634f077a8d592fd238c45ff0e271c4a38904ec0e562c3439a0c0316af2dfc6038c038e4719d85ffc6ca158519e05e8076917e82fcc5f94762009121ea4a3c6b80239⟩,
⟨569,0xd64e9bc4960da05402800c0057,19,0x49f8aeb15972c04276011c8e5a1cd058687238cec2ffe3650ac28cf02f883b48048928f⟩,
⟨2520,0xdd5e5dc49619a07e03e01c20da06002a014208003c81d80ae041,14,0x29892452fd215f44790a3116481a2451a96f1301c4a3c38b0ead⟩,
⟨2520,0x1babca4892c33410107c03c41c20da05402840f2057,14,0x55a124515f627606778eb22bb0575c9900eb82c92603894797e5⟩,
⟨6159,0xdebe9bc0f206c0350194088029,4,0xe541ccc4080ddf⟩,
⟨6160,0x6b274de10007e83c41b40d806a83401800a8050826c10c079035018008201b,60,0xe6a0cf01ae88460ef20f5cc0797f2149c1724489141a2a6a538861314082aba38f05bf8dd22bc652988f192df252a47f0948129e21b646706c793ec254c5660ac9968a301c601cbff97f71b283b08bb497a02f705f4076917301d805fa0bf317e51d8843d438b0a351c463968734161a⟩,
⟨6161,0x1babd37892c1f80e106d02a014208603c81a80ae041,27,0x10e81eb85cf2338204034988f202642a085a206891d5a5a28b78980e0b545cc076017e82fcc5f9476210f5251e1c585ae0a35⟩,
⟨6160,0x6b274de24b07c036815009803501800ae041,47,0xa3021682be0f6c0fd4290053205c637ec5da95272338604095315982b26604420b1670301c0c202d5158519e05f4076917e50e2c276011c97301d803b1004890f5251e36507238cec300e2d7051a8e56300c5ffcb0d0e68⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨6160,0x3593a6f12583e01b40a804c01800ae041,24,0x5c215e03cb052230205924c0718072ffe339466383080b545fe4bfb17e82fcc5f94762009121ea4a3c38b0239⟩,
⟨2520,0x1ac9d37892c1f00da05401800ae041,30,0xa510689254e23c8952124530202d70ac28cf02fa03b4838b09d81cac6018b0d0e6804725cc07600ec4012243d49478d941c8e33b0c0397ff⟩,
⟨6160,0x1ac9d63e52449619a07c03841b40a805082600ae040,23,0xb842bc07b60a5a52682f212cf15685924c07180719ca331c94783080b545f9438b0e56300c5ffcb0d0e68⟩,
⟨2520,0xd64e9bc4960f806d02a00c0057,16,0x15f64914928181013b05fe4bfb0d942e603b00bf28ec4012243d49478239⟩,
⟨6160,0x359210007e83dc1e80f107403841b40d806a82f01500a104d8260128086,23,0x547484614e22a203ae8aae95e32338478ca5314a4254c564cbff961a2e165da4bba17d01da45cc076010f5⟩,
⟨6161,0x3593a6f12583dc1d00d806a834015009804802180d405702080e0052020,22,0x21683f5051814c816802e310222ed48490eba2ce06038c0397ff061016a876210f52e165dd0769128f⟩,
⟨6161,0x6b274de24b07b83a01c20da06c034016c0a8050826010c06a02b8104070029,29,0x7a080026c82ab11e414b44b7119c2344467c8d498112c9259c0c0718072ffe0c202d5158519e05cc076017e51d8843d49478716⟩,
⟨6161,0x3593a6f12583dc1d00e106d03601a00b60540284130086035015c082038,21,0xbb521240b8875d053123525fa43db1811061016a8ac28cf02e165dd076917e51d8843d49478716⟩,
⟨1512,0x1ac9d37892c1ee0e807083681b00b60540284130086035015c082038,11,0x17a0a8e91d0194e60447238cec2ffe3b1087a928f⟩,
⟨6161,0x1ac9d3789984960fc07b83a01c20da06c02a014209804301ac0ae038,28,0x212455d45da8eba1d240b888d4949a0a4438c471383080b54391c67617ff2b0a33c0b8597741da45f3076017e51d8843d49478716⟩,
⟨145,0x6b274de24b06d02a00c0057,49,0x10922a3a2ed41710eba0a6246a4bf48afc0bd06044c08148523fe521051f944724fc51c8ad4145f2bac565cac8160213b01c5811c97e52f885dd0b858ec31d883b4804895851cb439a0b0d0cf0061016a887a928f1c8e33b0bff8d94⟩,
⟨569,0x24b0bc03f01f00db054026010007d03c81d80ae041,5,0x5300afa28c45920a37⟩,
⟨1284,0x3593a6f12584041f00e106d82a0130057,25,0x5040a601e2457e023919de3ac87568d592bb0575ca688eb82de26038c038ce51c8e33b0ae00e56300c5ffcb0d0e68⟩,
⟨1512,0xda86b274de21d0fe072038810007e83c41c20db06c026c10e079,20,0x176a1cbc810813b29da374871e0c2625685710aac161a301c601cbff97f72b244ad89590017⟩,
⟨2520,0x1b50d64e9bc4960f806c02a014009804381800ae041,38,0xae595f81bd03ac86f70cef1cee08e40990b441d5a17a0be897762ed65f58bd097a22f403624b78980e300e391c67612b625664ac89478e56300c5ffcb0d0e680a08365051b8091⟩,
⟨6160,0x3593a6f12583f41f00d906802a014009803501800ae005,53,0x12e0e1c1ed83d5980f28340640a0410d71ba4578c9f88e3c184c54d495a15c42ab048fcbdd97d12f225e8cbd097a22f403620b24980e300e33c087a8e4719d85fdcac9149825bc570095b12b325644a3c72b18062ffe14100488d941c463968734161a⟩,
⟨324,0xd64e9bc4960e106882a013007903501600ae005,8,0x28837ec5da951d1c8e33b0bff97f7⟩,
⟨569,0xd64e9bc4960f8054028013008703501800ae041,39,0x572cafc0eb21bd033bc73b8a1d047239c45a217d61d5a5e80c080d88028834444ec00172de26038c038e4719d84ad895992b2251e3958c0317ff0a08365051b80911c463968734161a⟩,
⟨569,0x6b274de24b07c02a014009803501800ae041,11,0x3620bd004161da408e495992b2251e14100488d94⟩,
⟨569,0x3593a6f12583e01500a004c01800ae041,19,0xb842bc05300dd41e5871882392c926038c0397ff19ca331c18405aa2ff25fd8ae00091⟩,
⟨2520,0x1ac9d63e6e84960f806d82600e806802b80e0052005,22,0x2798a22047815e015580dd0a605fa4b2496f1301c601c6728cc7061016a896f0e56300c5ffcb0d0e68⟩,
⟨6161,0x6b274de24b11607c02000f8074036c1a00c504c01f40d405702000e0052005,27,0x57a8a7c941a2832438c57e09d81d643a3050888102de26038c0390f5251e391c67617f92fec52607388e56300c5ffcb0d0e68⟩,
⟨6162,0x6b274de24b11608743e01c80c804001f00db06c03401920a8050026010e07d035015c080038,28,0x7ec3e0804c057821c656f829807890f6c604481015352c345924c07180719ca331c87a928f1c8e33b0bff97f92fec5260ae00017⟩,
⟨6162,0x3593a6f12588b043a1f00e406402000f806d83601a00a8050026010e07d035015c080038,31,0x57e06f415cb1d6433a473b8e8c144428205ea0dfb176a6048b78980e300e33947238cec256c4acc9478e231cb45f587388e56300c5ffcb0d0e68⟩,
⟨6163,0x4960db05402600f2039,4,0xf6c14c03f38565⟩,
⟨324,0x6b274de24b070834415009803c81a80ae005,7,0x2f205da81442a3a391c67617ff⟩,
⟨6162,0x1ac9d37892c45821d0fe07c03901c40c803e01c20db06c02a014009804381a80ae040,18,0x75698120bd0601c9478e4719d81410c098e231cb4051000b8e56300c5ffcb0d0e68⟩,
⟨6164,0xd64e9bc4961fe08003e01b609803e81a80b005702000e0052005,26,0xa2a896e296c3ac84e20e771d182bf05110a1113b02040b78980e300e5fe4bfb12b625664a3c7388e56300c5ffcb0d0e68⟩,
⟨6160,0x6b274de24b07c02a014009804381a80c0057,61,0x113c21b83d1ca0203f628345064576809821c656f829807890f6c6050a9a8ead247e604068898122f765f44bc897762ed65f58bb417222f485e8cbd097a22f405e946c40144002e5924c07180719e043d47238cec2b245260ae012b325644a3c2820d940472604c72b18062ffe58687340091⟩,
⟨6160,0x3593a6f12583e01500a004c01a80c0057,11,0x3620bd004161da4604095992b2251e14100488d94⟩,
⟨395,0x1ac9d37892c1f00a805002600c0057,64,0x15d4512477497682e2c5c8849e17a02f4a13646c403f3176a08f08e8009803160374387001705c215e0155882c1db256f829817e9149c2af43cb0e3110f021405319810302608e42821649301c601c6728cc7061016a887a8e4719d85fe4bfb0d9429304b78ae012b3256402449478e56300c5ffcb0d0e68⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨569,0x1a6f12585e01c20db068028013208704001f40f207603501800ae041,19,0x4304bd294471b0a419c79a0d111c102ed45920132161228d467290f5256c4acc959128f⟩,
⟨6160,0x1ac9d3784041e20e103c81a80ae029,3,0x42040807e7⟩,
⟨6162,0x6b274de24b08082a014009903c81a80c0057,22,0x11c8ed90f121ed8c080cef1d643ab4aec15762bae534475c16f1301c601c7238cec2ffe3650ae00091⟩,
⟨6165,0x1ac9d3787842000fd07883841b609b04c821c0f206a,29,0x1871bbe06406fd8dd21c78309893692b42b8855602f4180e300e5ffcbfb92b62564388c72d0e682c34005cbd0176b2eec5e88be897a1⟩,
⟨569,0x3593a6f12584001b60d0050026410e07903501800ae041,24,0x20ce25d479a09c41bf6382011c813216883ab4c0a8d882de26038c038e4719d85ffc6ca12b625664ac89478a35⟩,
⟨569,0x1ac9d37892c2000f806d828013208703501800ae041,22,0xca069517a837ec5da951d194e08e451a969b301c601c6728e4719d8365072b18062ffe58687340017⟩,
⟨6166,0x34de24b0cc03c41c20db0648280132087,9,0x144720ce3f4879a1535256c4acc959128f⟩,
⟨6167,0xda86c8f4de1fe08003e81e20de03e81e40d406802c015c092038,14,0xae595f81bd03ac86748e771d18288850416f1301c601c6728e71⟩,
⟨6167,0x6b274de24b0f084001f00e106d82a014009904381a80ae040,44,0x27ca43745750aed12e2438cadf87b70f121ed83f38980147e605c5ea0dfb176a605875697d62ed05cb4c0a97a42f425e80bd2980719ca43d47238cec2930570095b12b3251e3958c0317ff1c463968734161a⟩,
⟨569,0x3593a6f12583e01500a004381a80c0057,32,0x170431b00ca0dfb176a558c653926d1a2236206bb98170472005cb4d980e300e391c67617f71b284acc9590091251e60480c58e56300c5ffcb0d0e68⟩,
⟨569,0x1ac9d37892c1f00a805001a80c0057,29,0x7ed176a329c68888100a6c36206bb87b62fca5e8076c8ec41da408e4c0910f51b284acc9590091251e3958c0317ff2c3439a02cb018b⟩,
⟨1334,0x6b272ec1fc0c806302000fa07883701a00a004e021c0f20580248104062029,12,0x226a3d1c9f883f62b8855602168b051cd0601cbff8912⟩,
⟨1334,0x3593a6f12584001f00f106d834014009903581800b4029,60,0x194304c1fb13d52244538c7b193e5283c50545750ace2628497455e85361224053c3fb8bd4176a6058bdd97d12f5a5e00bb597682e2c5c88b9697a32f425e88bd017a51b1059c0b4d980e300e43d46ca159225bc570095b12b325644abc9478e56300c5ffcb0d0e682b7c005c76c8e31⟩,
⟨395,0xd64e9bc4960f805402800c0057,29,0x1990fee2f505da951d0a6c005c76c95be1ab21e58718823903165a6cc07180719ca391c67617f71b2857000488e56300c5ffcb0d0e68⟩,
⟨569,0x1b50d91e9bc3f810007e83c41b609b03c81a8052005,13,0x190301e374871e0c2625685710aac180e300e5fdc95b12b2⟩,
⟨1334,0xfe84001fe0fd07903c41d00d006483001740a104f027013008a,10,0xbe810d7236e46d08bd141c2f765d14be997d5⟩,
⟨1334,0xd64ea742000fd07883a01b60d006483001740a104f027013609803c81a80d005a02c0104070005,23,0x6400c38ddf1ba438f061312b42b88556029b0eb2168a2850c0718072ffe43d495b12b21c463968734161a⟩,
⟨6159,0x359226612588743f810007e83c41b60c905b8258122087,13,0xf521dbc5580af1954b25685560bff961a256c4ac89478f2f⟩,
⟨6162,0x19d1133092c45210007e83e81e20e807083241740a804b024410e028,12,0x1dba5010aa5937822e21ec48dc141123685eec3d58f2f⟩,
⟨1334,0x1ac9d37892c2000fd070836c1920a8050826010e07903501600ae041,47,0x503cab017b82bc6552cc0792b42ab05f4cc0904f612e225d423487ab01f2037409715bf0a605fa43db87b6102014d8b0d1649301c601c67297f72604526096f15c0256c4ac894787163026051000b8b5c2a6a391c67617ff⟩,
⟨1334,0xd64e9bc496100070836c1920a8050826010e07903501600ae041,23,0x11a406e85302fd21ed827987fa143a2c907388b441d5a14d873416492de26038c0397ff25bc1c58c098017⟩,
⟨1512,0x1ac9d37892c2000a804c021c0f206a03001640ae041,33,0xead026417a040817d12eec5dac3db17a12f445e802980d8f0afa3444b78980e300e391c67617ff25664ac894798130122388c72d0e682c34051000b8d94⟩,
⟨1334,0x6b274de24b07c02a013008703501800ae041,32,0xd680fd82e285bc085a234c0b187b60a5a14c01710bb50a6c17a05ae128f061016a898112de0e2c062c2820d9430263958c0317ff2c3439a00488017⟩,
⟨1512,0x6d43647a6f12584001fa0f1070836c1a00a104c01e40d406002b8100052005,29,0x63d0a0417142de042b07ec23bc8d30afc0a5a14c01708d111b1e5e90bea02392c9259c0c071807061016a898112de25664ac89478716⟩,
⟨6162,0x12584601c20db054028413007902b8100050005,6,0x8d3012e0f121ed8ae00716⟩,
⟨6161,0x3593a6f12584001f00db06c034019209804381f40d406002b8100070029,19,0x604481097bb2eec5e90bd197a22f40363cb0d0d9425664ac894780172a6a391c67617ff⟩,
⟨6161,0x3593a6f12584001f00db068032416009804381f40d406002b8100070029,29,0x15f8283437a0bdd8ce92fb22888c0a0d11302254d47238cec002e388c72d0eb21d18284473888102de2603872b18062c3439a0c0397ff⟩,
⟨324,0x3593a6f12583e015009804381a80c0057,48,0x1b8c0630674829c14440b4034a8bd4176a604448908ef234c2bf04ec0e711d5a17a040818120a6c05107118e5a2c9259c0b4d96f1301c601c6728e4719d85fe4bfb130225bc062c2820d9430263958c0317ff2c3439a00488017⟩,
⟨1334,0x3593ac712583e01b60a804c01ac0ae020,14,0x17085780a601e587189649301c601cbff8ce5198e0c202d515c0⟩,
⟨324,0xd64e9bc4960f805402600c0057,32,0x5c234442968d8f0f6c5f94bd004161db23b1076901440a6c1410b24980e300e5ffc18405aa21ea5fe4bfb0d9426044b7895992b201224a3c38b018b⟩,
⟨1046,0xd64e9bc496101070836c1500a104c81e40d4057,15,0x10e834483f814da1e243db18102bae601c7238cec2ffe570038b1250⟩,
⟨1284,0x3593a6f07c03c41c20d10350168052005,11,0x5505ea0bb52a3a329c3f38e56300c5ffcb0d0e68⟩,
⟨1284,0x1ac9d37892c2000f806d828413208703501800ae029,32,0x85202e41fc0a6d15f804c875698151b1e141040807e72ce05bc4c07180719ca391c67615c025664ac89478e56300c5ffcb0d0e6824a049486ca0017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1046,0x1ac9d37892c1f00a804381a80c0057,40,0xd142ed4613151d2aa4363cc0a868908740fe053695be0f121ed828204162c786038c0390f51c8e33b0bfb95c025664ac8048928f1cac6018bff961a1cd01c589281252232805100c58d94⟩,
⟨1046,0xd64e9bc4960f8054021c0c0057,52,0x29da4ad078f10212fa25dd8bb597a12f445e806c78f342a3a2ed470402e8017010b459d83f8026e2af46ac87961c6221e05318416002e59c0c071807061016a87238cec2b24570095992b201224a3c72b18062ffe5868734125024a405106ca018b⟩,
⟨324,0x6b274de24b07c02a00c0057,31,0xa3040807e708560af853487b61c620fd4bf28ed91d8810588ca014403163958b0d0e68300c59c0c0718072ffe43d49478d9425724c0896f0091⟩,
⟨395,0x6b274de24b0f083f41f20e106d81a80ae029,31,0x2ee463707ed2a9620445da94472a543444a328c2625624ad0aac17f7256c4ac894796021cb439a0b0d15d61c8e33b0bff97a02f8c5e88be897a1⟩,
⟨1046,0x19ba12584601b609802b8104052005,8,0x7de037429806ea2fd20c202d512de⟩,
⟨1284,0x34df976133092c3901c407d03a01b00d4068032410e010,6,0x78f0f9207e60fd887a928f⟩,
⟨1512,0xda86c8c4960fc07c83dc08203801b80a4048011,10,0xafd8de8110409e421682be2ce06038c038b5c⟩,
⟨2520,0x197712584601b609802b8104052005,8,0x1b20fbc29686e9061016a898112de⟩,
⟨1512,0x1b50d64e9bf37797612587e03901c407e03e81f20f107083501a00c90438104070029,15,0x17a0282096e288e518ca96952a2c043968734161a2ffe575809a8017⟩,
⟨3986,0x6b274de24b10e87e03e01c80e206403180fc07c83841b60d00540280130087035015c082029,39,0x44d49f6955b1e8e37481fb019b283210b4489014b10222ed42f409d8082c28dcb249670301c43d4bfb959229304b7895b128f2c0457587238cec1c463968734161a002e3ab4c0397ff⟩,
⟨6160,0x1ac9d37892c1a00c90540280130087030015c080029,43,0x1c3823383ef0a080374adf05302fd22bf0a238aba28c654a8b24980e300e0c202d515922604526096f12b62c043968734161a002e5dacbbb17c62f44362095915d60288391c67617ff1b284acc048928f⟩,
⟨6161,0xd64ea7737424b10e87c02000f107403841b60d004c01f40d406802d0124052005,29,0x155b184c3748022019b283216bc489004000d215c82ac85302c9259c0c0718072ffe0c202d510f5251e52607118e5a1cd0586809a82d0⟩,
⟨3986,0xd64e9bc4960d0054028013008703501800ae029,45,0x141a159c438ca428afc302220445da98101f243ab40c597bb2f8c5dd8bb597682e2c5c88bd217a32f445e80bd28d88300e339487a97f729304acc9590091251e580872d0e682c3457580a20e4719d85ffc6ca0017⟩,
⟨3986,0x6b274de24b054028013008703501800ae029,14,0x168005310222ed4a8e8f922d366038c038e4719d85ffc6ca0017⟩,
⟨6160,0xd64e9bf3ff9ba12587e03901c407c83841b60d0064826010e057,33,0x70e048e0aa023385600a0825c4a2394632a545924c071807061016a8ac912b6251e580872d0e682c3457587238cec2ffe14c0adf15bf01ba5fa496f0017⟩,
⟨6161,0xd64e6e84960db04c015c092041,5,0x2e30dd40c202d50530⟩,
⟨6162,0x6b274de24b06802a014009804381800ae028,38,0xa0d0ace21c652143c49811176a6040bdd97c62eec5dacbb417a42f465e88bd017a51b1043d4a4c12b325644a3cb010e5a1cd05868aeb01441c8e33b0bff8d940f6c1edcae00091⟩,
⟨3986,0x3593a6f12582a014009804381a80c0057,25,0xf612ea2ed438715752a3a4740c0905300f6c3e48b24980e300e339487a8e4719d85ffc6ca12de256c02449478017⟩,
⟨6162,0x19ba12584601b609802b80a4040005,7,0xfbc06e85302fd20c202d512de⟩,
⟨1512,0x6d43593a6fcdd892c3f01c80e203f01f20e106d8340192098043815c082029,21,0x5e813b05924c0718072b244ad894780170fba25b8a3195d62c043968734161a1c8e33b0bff952a⟩,
⟨1512,0xd64e9bc4960d006482a013008703501800ae029,43,0x57e4af1941a28ee438ca428afc0bd054b4bdd97c62eec5dac0c597a42f465e886c7952a21ea526095992b2251e5808aeb01441c8e33b06ca0e231cb439a0b0d18120e2c3e4800b80912c926038c0397ff⟩,
⟨6164,0x6b274df9bb125832015009e04e02600d405702080a4040005,16,0xc7a14082e285bc11a60b8c0a58b5c2ce06038c0397ff251e0c202d50bb5⟩,
⟨6165,0x1ac9d37892c1b60c804c02400d405802b80a4040005,29,0x63d0a0417142de042b05e025d46140c6e08a803281fb052d0fda0b84b4d83080b544c0896f12b6251e6048b24980e300e5ffc5da8811⟩,
⟨395,0x6b274de24b06802a013008703501800ae029,49,0xdd2033651dc75690e32f765f180c597a42f465e88bd00d8f1a226054a4291a615f860504088bb50bd043d4bfb930229304b7895992b2251e5808aeb01441c8e33b06ca0e231cb439a0b0d18120e2c3e4800b80912c926038c0397ff⟩,
⟨395,0x3593a6f12582a013008703501800ae029,14,0x168005310222ed4a8e818b2d366038c038e4719d85ffc6ca0017⟩,
⟨411,0xd64e9bf3ff9ba12583401920a804c021c0c0057,17,0x18102f8c5dd8bb597a21b1e54a895992b201224a3caeb01441c8e33b0bff8d94⟩,
⟨411,0xda86b274de24b06802a014209804381800ae028,62,0xbc017b9183e5048aad8dd2122406305bf956000ee00906038c2600f8023c2d783f609ac46984ba82e004761e2407b057230220ab45da819b2c785924c07180719ca0c202d510f52fee4ad894796021cb439a0b0d15d60288391c67617ff1b281c583db95c00a6056f806e97e90f6c4b780488017⟩,
⟨395,0x1ac9d37892c15009804381a80c0057,28,0x1ec25d45da95752a3a066c29807b603161c587c900172c926038c038ce521ea391c67617ff1b284ad8048928f1c463968734161a⟩,
⟨411,0xf004602000e106f03701a006002b80a403200a,5,0x2e11a221c586c78d88⟩,
⟨395,0xd64e9bc4960a804c01a80c0057,34,0x3f6857210222ed4a8e8ca7033614b43db17e52f403b647620ed203165924c07180719ca0c202d510f526044b7895992b201224a3caeb01441c8e33b0bff8d94⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨395,0x6b274de24b05402600c0057,46,0xa0d17bb159c5da0bd197a02f4a36208e8082c290a1c3838b0abd3024105800b8ed9149c1e58718887810a0298c0c59649301c601c87a949825bc570095992b201224a3cb010e5a1cd05868aeb01441c8e33b0bff8d94⟩,
⟨411,0xd64e9bc4960f9078836c1ac0d0054026410e060,68,0x104629a41fc068a01602ed4810815f189630a0ab0115b10f44f548b7917f122455b49f5941a2bf25440a21944728ee56a0a318ead2328494038b17bb2f5a5f18bbb17be2f0a5d5ca3c12b121845e8cbd097a22f405e946c7963c301c601c87a930225bc4ad895992b2255e4a3cb010e5a1cd05868bff95d624fa365092f0017⟩,
⟨1512,0x1bd7d37892c19c0c802b8140088029,14,0x5c00bfe1c4a2044671029b05340b40b4d96af17042ed463617f7⟩,
⟨411,0x6b274de24b054021c0c0057,48,0x8741a283c483f814da56f892807160f6c35dc2f417a42f90518c0c49447176a3098aba95632a3a4740aa90ca70336005cb1e180e300e33c087a97f72b804ad8048928f2c043968734161a2bac391c67617ff24fa062c0a20d94⟩,
⟨145,0x3593a6f12582a00c0057,25,0x14472aea518c6c797c42f403b480cd927d03165758b01014425644acc95b00911cb439a0b0d128f1c8e33b0bff8d94⟩,
⟨324,0x6b241e20da06c03541a00c905d02a4114087,19,0x4ce89f694e92bc652289aa10cb1ffe40247fb90d42ee85dd4bbc0f201e6e4f08b0d17ff⟩,
⟨395,0x35921f807883841b40d805481a8072019,7,0x57587438e1d0aca28fcbff961a⟩,
⟨411,0x19ba12584601760980480160070005,7,0x19c1fb070f061016a8a4d052f⟩,
⟨3986,0x35939ba12587c03501900c603e01c20d006482ec15209804381a80ae038,24,0x2bc641047ab0f8728323e108d8819b0452344072b0e68300c5924c071807278458687238cec2ffe005c79b92cf⟩,
⟨6160,0x44221d0fc03e41e20e807083681b00a9,3,0x51d89d315d6⟩,
⟨395,0xd64e6e84960e106d03401920a904c021c0d4057,26,0xc58f920a5e5c88ba897161e445ef00a210f5251e6040be417782eea5dd07900f372b0a33c0a9393c22c34391c67617ff⟩,
⟨3986,0x3757a6fcdd892c2020f107083601920bb054826010e079,12,0x1ef218a438b06490d122a087568afc2bae53444798bf2⟩,
⟨6164,0x6b2737624b11884001f80f106c03241760a9050026010e079,21,0x5c20c52221c3448a82168828d457e0ff51ef25868b45180e0b544a9494788f317e43ab4c0397ff⟩,
⟨6165,0x6eaf3760fc06001e4060020,2,0x3448afc⟩,
⟨2767,0x24b07903c41c20c906082f81780a9,5,0xacf272a2d7087a928f⟩,
⟨6166,0xdd5e7443f80fa07883841aa0c005e01e40d6057,4,0x1676528855e8d59⟩,
⟨3986,0x3593a6f12583681a00c904c021c0c0057,41,0x71630281a24a510afc1f24062cc0b0acf1cac604047992a729364a9095281442f905f44bbc17752ee83c887900f372a4e2fc87341806300e43d49478d9427840244b0d0e4719d85ffcac28cf0⟩,
⟨6160,0x8003c81e20e806d03401740a9050026c122087,8,0x1eac3e10823974e1e203b9479711b1⟩,
⟨6164,0xd6484001fa0f106c03541a00ba0548280114060,20,0x2bc65020af790d7283450649f617bb2fa24e4cbd197a12f403618acc15931b284f08b0d17ff⟩,
⟨6167,0x1ac90f006682000ff06d03601ac0d005d0280136060,6,0x94812db260636186c38d94⟩,
⟨6168,0x6b2433410007f83c41d00da06c03581a00ba0580280136060,13,0x10dc27da5028af5141a28325eecbd197a5302e5ffcb0d10f5⟩,
⟨6169,0x5e00fe07d03c81a00b0057,2,0x6708e8c⟩,
⟨6170,0x359221d08003fc1e20da06c03581a00ba0548280136060,6,0xc0c13932e5c4f08b0d17ff⟩,
⟨6170,0xd64ea7737424b07c03681b00d005d02a414008703401800ae049,37,0xca07ec309895c155425b64c0c6c30d872f40606875918191d5a6050c08169b2de2603887a928f2784005cac28cf00a142f506728e56300c58687340d941c8e33b0c0397ff⟩,
⟨6170,0x1ac9d4ee6e84960f806d03601a00a9050026010e06a03401800ae049,39,0x3608756819d1ce23098511018916fe13cc14e069501c00ab42b2852f30345924b4d96f1301c0c202d500172b0a33c07118e5a0a142f506728e56300c58687340d941c8e33b0c0397ff⟩,
⟨6171,0x8003f41e80f207883b01d00e106e034019a0ba05802a4114087,8,0x1fec4d54a4214a62fa25ee4a0c90e2⟩,
⟨6172,0x2000fd07903c41d80e807083681b00d506803341740a9050826c10e060,14,0x94812d1253c52986c797322fa05e8086a13933036566087a9554⟩,
⟨6170,0x1ac9d37e6e84960f806d03601a009804381a80c0057,53,0x17bb2f4655b46c7956c2ad23ac8c0c8ead303831b00ce955408a8309802b80ca05540f1829780fe0e2c6068b24969b2de2603894783080b545fdc9e10091002e56146780e231cb414286fd8bd4176a3e486728e56300c58687340d941c8e33b0c0397ff⟩,
⟨6172,0x36a1ac908003f41e80f107083701a00cd05d02c015208a04381e40d0049,6,0xc0d819d27845868bff8017⟩,
⟨6173,0xd64e6901f009804801a80d00570268124014005,18,0x14e0695055a159429883f603120328b4d980e300e3958c0317ff2c3439a05ea0ce5⟩,
⟨6174,0x10007883b01d00e106e03681a00cd06202e81620a905002280c004c,11,0x5510aa1956d1b103080bbe97b82f405dfc86a1393⟩,
⟨6174,0xd64ea7734824b07c03d01b80da06803101740a9050026010e06a03401800ae049,38,0xab48eb21b106064bd20c221d5a5ef0bdc981c283260780ce8c26303a6040b78980e061016a887a928f2784005c7118e5a0a142f506728e56300c58687340d941c8e33b0c0397ff⟩,
⟨397,0x6b2753b9ba12584001f00f405d82a413006a034015c092005,39,0x5f4c0c694aa1d5a30986e90e7103122864511029c09e61a5407002ad0aca14bc95392a42c925a6cb78980e300e4a3c18405aa2784391c6760e56300c5ffc5ea0ce51c463968734161a⟩,
⟨6175,0xf107603701a00cd06202e81620a9050826c12004c,7,0x44888980c162efe5c449c49393⟩,
⟨397,0xd64e9bf37424b07c03681a009804381a80c0057,75,0x5440a5a0c602bc64a748b4133a0a5c4484898156c182e3ac8bc017d62ef45c58c0c97b92f705ef475694193038607c636019d08a8309802b80ca0554119c1e300fe26501c58c0f018d29ea5644958181a0a1437ec7118e5a2c925a6cb78980e300e0c202d510f5251e5fdc6ca13c20122391c67600172b0a33c0bf48e56300c5ffcb0d0e6817a82ed47c90ce5⟩,
⟨3168,0x1bab08083c41c209803c81ac0b0057,14,0x2b28a280a6633bc73897e81d643ab46ac95d82bae3ae0b78980e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6170,0x359224b07882e81620a904c01ac092005,16,0x2fa2908716886110764e2c9c493952c926038c0397ff10a021e05270a63⟩,
⟨6171,0x4001fa0f407903c41d00e106e034019a0ba05802a4114087,2,0xc0d955d⟩,
⟨6172,0xdebe69013009003c81a00b00570268124014005,11,0x13c014e00e0055a159429883f601945924b4d8189⟩,
⟨6174,0x353a0cc0358124022005,5,0x35108a601f80c48c26⟩,
⟨6175,0xdebea7737424b06602601200790358160092005,22,0x1a483610b7216c012080fe055a159406c853107ec60780c48c262c925aa094783080b545fa47120bfe⟩,
⟨6176,0x2000fd07903c41d00e106a834019a0ba05802a4114087,3,0x606cacc1554⟩,
⟨6177,0x35921e108003c41d00d006682e816008a,9,0x15e32ab64380a0c97bb2f465e80bff961a⟩,
⟨6178,0x92c35010007903c41d00d006683041740b0054828010e040,9,0xaea2ec64d548708ff621884e9487a928f⟩,
⟨6178,0x6b274df9ba12584001f00f107083681aa0d005d02a414009804381ac0b0049,30,0x1fb17e6019c5fa0410982216766080871181f30205924c07180721ea4a3cbfb97f92fec4f0872b18062ffe58687340a6310a021e0c0d0017⟩,
⟨6178,0x3593a6fcdd092c2000f807883841b40d506802e815209804381ac0b0049,22,0xc100b3b303c144c1e300fe0e2c6088c0d1649301c601c87a928f2fee4f0800b8e56300c5ffcb0d0e68⟩,
⟨397,0x6b274df9ba12583e01b40d004c021c0c0057,36,0x2ecc5d3c3850f8a157a3cb88d886e8033603f82b2852f29366088630018d17a8395873418062c926038c038ce51b284f08048961a1c8e33b0bff80172b0a33c05da8f92⟩,
⟨3168,0x1ac911488743e01a808003c41a00ba05c02a4114087,15,0x454ca0215e321ae3cb0854134b269250687868ff627264f08b0d17ff⟩,
⟨6178,0x353b9ba125878034011008003c41c20d806a83401760b105482600c0049,15,0x3098aaa068a1b0c1c3c8bd11b1272a244887a92cf0bc816a8947949a⟩,
⟨397,0x3593a6fcdd092c1b40d004c021c0c0057,55,0x363c97415542ad44f54af195ea26965068a0c8ff63044528895385e425484f9063017a42f5a5e6cbe417c72f8a5f10ba293a2290252009da8e80274c5758acb95901d1c0634b1e180e300e16a887a928f2fee36509e100912c34391c67617ff2b0a33c05da8f92⟩,
⟨6178,0x1b50d91ea743f819a08003fc1fa0f407883841be0dc06d02e81360790340144092005,9,0x19d294c30989688bb9252031b09819569⟩,
⟨6178,0x6b274df9bb12583681a00ba05881e40d006002c015c092005,49,0x83d10722188bf90a4e0b921c586c418221d640650acc1593168a1a545828b09146a5cc8be817a015f843509c5938927264e544890e682d145a6cc070ce50b5443d494797f70122561467817eb1c625fb42850d941c8e33b0c0397ff⟩,
⟨6179,0x1ac9d3783841be07903501a00b00570268124082005,15,0x31b0ab48bb91d6406505a28695161228d4b4d980e300e5ffc67297f7⟩,
⟨3947,0xd64e9bf37624b07e83d01c20df06e03401740b005001e40d005802b8134092005,12,0x1ed62bf0c11928f1c625fb42850e4719d8601cbff8189⟩,
⟨3947,0x1ac9d37e6ec4960fd06a83401740b0050021c0f206803001600ae049,29,0xb4516123ac857e141c21885e8cbd28d881ed63098c0d95982b26339487a928f2fee4f08048961a002e38c42850d941c8e33b0c0397ff⟩,
⟨3947,0x6b274df9bb12583681a00ba050021c0f206803001600ae049,33,0x134b2bd43fd8a0d174e2f7a2ba086213a51d642bf0c0c8b051d5a3dac73416f1301c43d494793c201225868ac28cf00a1436507238cec300e5ffcc110017⟩,
⟨6180,0x1ac9d37892c1fa0d006602e816008703c81a80d006002c015c092041,36,0x2736511c76e17511b1c5ee4bde8c6e283a0b5c5dc8eb2053806505a28695161228d472d0e682d366038c038ce521ea4a3c9e100912c34391c67617ff03123098bfb8017⟩,
⟨6171,0x3593a6fcdd892c1fa0d506802e81600a104c021c0f206803001600ae049,31,0xfd829691a625924bb457e182401943098c0d95982b265a6c87a928f2fee4f08048961a1c6214286ca0e4719d803f838b1649301c601cbff8017⟩,
⟨3947,0x6b274de24b07c03681a00ba04c021c0c0057,47,0x674613141901945eec1fb17310a5a4a848d312c925da2bf0582981b01fc1c587b598222c925a6cc07128f2fee4f0804880172b0a33c0bf6850a1bf638c40c68bd4176a3e486728e56300c58687340d941c8e33b0c0397ff⟩,
⟨6171,0xd64e9bf3760fa07883681a00bc05882a413c09c04c01e40d006002c015c092005,34,0xce8c24184c53d4ab49823032c36208bd17a42e8a5f50be997d51d645288ac98b45160a2c2457e11b1272a39a067297f72b0a33c071897ed0a143650c0397ff⟩,
⟨1839,0x1b50d91ea742000fd07d03c41d00e106a83401780b003c81a0092005,13,0x72f027630986e9019d2bde38f0a0c97bb2fa65288c071807⟩,
⟨1839,0x3593a6f12583e01b40d004c021c0c0057,51,0x57a89a5941a1fec5eecba717662eca2bd89d28eb215f860645828ead0e5e606c95385e4259e4a909528f6b0a1437ec5ea0e561cd06018b78980e300e33942d5128f2fee36509e100912c34391c67617ff002e56146780bb51f2438c4bf6818d⟩,
⟨3947,0x6eaf37624b11887801f80fa07c83c41c20d506802c415209e04e026010e060,18,0xab0154b2ad255504410d871b0c25b8a23917a15f840488d8939512245640aeb1745⟩,
⟨397,0x1ac9d37892c1b40d004c021c0c0057,52,0x1b1e4ba0aaa156a2bd44f54af1934b283450647fb0f6b29424a9c2f212cf25484f90bd217ad18c05e6cbe417c72f8a5f109d11481276a3a00a3a13a62bac565cac80e8e0e5e5fb40c698070b5443d49478d9427840244b0d0e4719d85ffcac28cf0⟩,
⟨1839,0x1ac9d3783e019805a028012408c005,17,0x35117ce016c0ca029a17a83958b0d0e68300c5a6cc0718072ffe062461317f7⟩,
⟨3947,0xd6488b443a1f00f6071035010007a03c41c20d806a83301900ba05c02a4114087,16,0x27aa5080ac9940823ce578c86b935726964d248fe8ff627264f08b0d17ff⟩,
⟨397,0xd64e9bc4960da04c021c0c0057,46,0x57c139516b84044a239575254e4a909528f6b2f5a5da8be417c52f884e88a409480276a4e98acb95900e5e2e086360bb52ac655d8a8e9552194e0634ac28ce519e043d494797f71b284f08048961a1c8e33b0bff8017⟩,
⟨3986,0x1ac912584041c20db04c01e40b0057,19,0x14c057e0565164808a4b78980e29a23564ae00ead2bae33bc75915d81c8e33b0c0397ff⟩,
⟨6171,0x1babd37e6ec2020fc07883001620a904f0270130079,9,0x63d0db81924c0a91b112242a0857e0ead⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3986,0x3593a6f12584041a009804381e40c0057,71,0x4084a7311352ef25d306e9103621923e204278f501ffa4f684b7082310c41a3c337117a0e2c35d8bd117422e265c7c808181b150428d45270afc2fd63cdc2e98530176a33882be8bc81a223e486778e231d643ab46ac95d82bae534475c0e5a1cd05a28b82980e300e16a887a928f1b284f08048961a1c8e33b0bff930229304b78ae0018d⟩,
⟨6178,0x10007883841bc0dc06802e81620a904f0270130060,7,0x36208bd17a02e8046c49c99395⟩,
⟨6179,0xd6484001e20e106683241740b00548244114087,7,0x3e1caf190e2271c4f08b0d17ff⟩,
⟨6181,0x10007e83d01e20e806e032415a091,4,0x2fa25ee49f611b4⟩,
⟨6182,0x6603181740ac054827012c08e0468228110087,6,0x86581cf2e2244d400d0017⟩,
⟨6183,0x10007e83c41d00db06482b4136091,5,0x17d12f724ad48da13f1⟩,
⟨6179,0x1ac9d4ee6e849610006d83401920b0054821c0f206002c015c032014,48,0x652187430c8ead304e609881b0f5220465580aa58c26304616bc26b04f600b625d4234804101f21c586aa96560b5443d46ca13c225bc4ad895992b2251e3c4079703f60130159400b9649301c601cadf0e4719d85ffcb0d1498⟩,
⟨6179,0x3593a6fcdd092c1f00d004c021c0c0057,52,0x2a965580c1089751dd8362026c871601c003f85da98231e203cb81fb00980aca15e006e95be0a605fa4b24980e300e339466390f52fee5fe4bfb13c2002e4ad8c110f921cac6018b0d0e6825644acc94792de29304c080c680911b28391c67617ff⟩,
⟨6184,0x6b242000f107083341920ba05802a4114087,9,0xfff20ee578c871138e27845868bff8f37⟩,
⟨6185,0xda86b274de10007e83c41b60d006482e816e0b0054826c122087,16,0x2bc6502095a141a21ae5f54bde974c219c3e209cd90f5304e4f08b0d17ff⟩,
⟨6182,0x1b50d64e9bc49610007e83c41b60d606803301920b00548260122087,24,0x2e4a5c4c9101135304c40d87a910232ac0552ca239829304e43d49e117ff26044b7895b128f1e203cdcb0d1498⟩,
⟨6185,0x36a1a6f0f084001fa0f207883841ac0d406482c015208a,7,0x527ca4210d2219c5e84bd117a5⟩,
⟨6186,0x6d43593a6f08003f41e20db06803241740b805802a4136087,16,0x2810435caf193f125685068a0c974c2faa5ef480610ce21ea4f08b0d17ff⟩,
⟨6185,0x6d43593a6f12584001fa0f106d83581a00c9054826010e060,24,0x2e8a5f548bd14a7274a5228a42182a1b1060a4c13161a2b244ad8c14182225644acc96f13022930365087a928f⟩,
⟨3413,0x1ac9cdd892c2000fc07403781b80d006482c015209104381e40c0058,23,0x213c41185cf163419b83498a82168828d457e11a60e2c3554734168a301c16a887a928f1b283ab4c0397ff⟩,
⟨6187,0x35921e108003c41a00c905d02c015208a,14,0x9f694192bc6432cbdd90d221925e8cbd117a02f4a4f08b0d17ff⟩,
⟨6188,0xdd5892c43a10007883a01b60d006603241600ac05481f40f2058,18,0x4ba954b13a05580759140628145068bde90c921ae432cb78980e21ea526095b128f⟩,
⟨6189,0xd6488701d00b0054828413c09c04c0240110087,5,0x13a51e1a45e8ba61740⟩,
⟨6190,0xda869bc4620c905802a414209e04e026012008a,4,0x274a45e88671745⟩,
⟨3413,0x6b274df9bb12584001e20db06b03401920a904c021c0f2060,35,0x421c81294ed2bc64f70bde97792edc60b8c16182d1b1060ac6aa8ead305260a068890171e6e601c87a93c22c345ffcac9182225644acc94792de29304c086ca17ed⟩,
⟨6184,0x6d4364610007e83e81e20e806e034019a0b003c81a0092005,5,0x17bb2fa65064aac019d⟩,
⟨2755,0x1ac912583f41f40e106e03041740b0054824410e040,4,0x1586469879713a5⟩,
⟨2755,0x3593a6f12583f41f00d004c021c0c0057,50,0x70056509ac14b431e83f630382b0c57e00ca30483098c1416492d366038c0383080b545fdc9e10017256c608895912b3251e4b78a4c13021b285fb46fd8e3117a82ed46aa98231f243958c03161a1cd006340488e4719d85ffc6780ce5⟩,
⟨6172,0x1b50d6484001f00f107403781b80d606a034019a0c805d02c013008a0340180092005,13,0x1791247e5ee86c79419304206746ca0e56300c5ffcb0d0e68⟩,
⟨2755,0x1ac9d37892c1f00d004c021c0c0057,51,0x31b8aa58bb912ea06504db0b861b8c068c613181c1ce23ab45618bd41bf62ed46aa97ed1c62608cc110f921cac39a0c03169b2de26038c038ce519e043d4bfb8d9427840244b0d0e4719d85ffc00b95922604526096f12b625664ac80c6928f⟩,
⟨3413,0x6b274de24b08003e41c20db0680324152087,2,0x80b952a⟩,
⟨3986,0x6b2435210007e83e41e20db06802c015209b,14,0xaf195f928344ad09e417ba2fa25d44ba7174d27845868bff9622⟩,
⟨4119,0xd64e5d849610007d03781b80d006683281740b805802a410e06002b8124032014,37,0x17852f70456ca0d156a2ac030a04ba808f01ee578c1fb071626961d007970f3a1e5836207fb0f0d30424388b24980e300e43d49478d94278458687238cec2ffe005c2b90ce5⟩,
⟨6172,0xdebe6e84960db02c015c09a0490100064028005,10,0x2d784d6008808ec1701649251e0ab418405aa⟩,
⟨4119,0x3593a9dcdd092c2000db06802e015209804381800ae049,34,0xba88f0d2f4a3cb86c4070e0e2c607061310170ae40374adf05302fd26038c038ce52784586800b92b6255e608895912b3251e4b78a4c13021b28391c67617ff⟩,
⟨6179,0x1f00d404001f20f1074039c1a00cd05d02c015208a,4,0x2f884e40870141a⟩,
⟨6177,0xda86b2753a24b07c83781b80d406803341940c805d02c015209c04381800ae049,46,0x5dc82a3170431b0609915b26b0502089097802ed65e1486e17162f725ee8bdc17bd30463748af18d1126964d247970f3a1e580b5c6c78ff61e1a6084871169b301c601c87a928f27845868aeb0e4719d85ffc6ca13a6⟩,
⟨6180,0x35921e108003c41a00ba05c02a4114087,6,0x63017bb2ea25e8cbd017a5⟩,
⟨6184,0xd6484001fa0f9078836c1a00ba05802a4136087,15,0x3180bdd97d32fa052a09aa8ff61f2443d49e1161a2ffe4ad895913a6⟩,
⟨6185,0x21d0c806301a00cc05d02c015809c0488228110087,4,0x206c3d4089a90d7⟩,
⟨6187,0x35939bb12584001f40f107083401980ba05c02c01520a104e024410e07d,33,0x9750d1e552c5a315601d6455a8af515e327da60a4a0d14192f745c48541174e2e9a5d3057e0f0d1e204698797168a301c601c87a928f27845868bff8716⟩,
⟨6189,0xd6486a02000fc07c83bc1da0e806602c0152087,11,0x5f18bd7139027aa578c9a593491fec5ffcb0d13a6⟩,
⟨6190,0xd64ea7449623011688742000f907783b41ca0c805d02a411008703501600ae049,32,0x9ec134c0e98c7629fa31b07591171280c502873b8b8621ae432c9e40dc627da57c8af58de22c346038c038cf021ea4a3c7238cec2ffe006800b976f⟩,
⟨2776,0x3593a9dcdd892c2000fc07c83bc1da0cc06403041740b0054827812008804381600ae049,34,0x56c12e203a62bd88af93e52ad45020a878fff2bd44f54af1982e0034005c9d30e312ea05d44b8b975e2e985eb4ba697662e9e60b49e1161a1c8e33b0bff8b5c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6190,0x6b2753a21d07883bc1da0e505d02280d40580268124088008,12,0x18d82ee4a03029e21ae37189f68de22d366038c0397ff⟩,
⟨2776,0x6b2753b9bb12587c02000fc07c83401980c805d02c01520a104f027013009004381600ae049,30,0x14d0bb9170431b0ab515e3305c0b5c56c117a2e885d40ba6182d28345064b4d980e300e43d494793c22c34391c67617ff1c6206246130017⟩,
⟨2755,0xd64e9bc4960d004c021c0c0057,60,0x2ac0456caa5940415e8435c57b0b5c1e743cb09a4935522f43b70bc290c62ed05d14ba897b92f745ee0bde8ad830563ab4c140d111b10363cc1218212fda405c5da8d5530444e98aeb0ac3300e43d4bfb8d9427840244b0d0e4719d85ffcac9130229304b7895b12b325644abc0c6928f⟩,
⟨2776,0x92c13c09c04c0240092009,6,0x1fb052d05540ab418405aa⟩,
⟨397,0x6b274de24b04c021c0c0057,46,0x578939516b84cc080897510a604e802b90d1105342b603978ffe17040624a238c6c176a3098aba95632aec54748e81552194e2b0c95b12de2604063400b969b301c601c672928f2fee36509e100912c34391c67617ff⟩,
⟨2755,0x1babd37e5dc49622c08083f01e20c005882a4130079,8,0x303652682f212cf21a816a887a928f⟩,
⟨3413,0xd64eb1c2020f107081a80ae019,11,0x8a42b2857819ca331c72b15d6300c5ffcb0d0e68⟩,
⟨4119,0x1f00e403c41d00d806b03541a00ce066832417c0ba0580238114086,12,0x27d24364a0b915526f83b6076b94db29ca3b00bb80ebf⟩,
⟨4119,0x1bd7d4ee6ec4960fa07883a01c20df06a83401920ba058027c10c08003f81f40e805902b810407401d,23,0x208c426086d166225d430e954b184c405c636156022d44a8097d96fe2e0a33c087a97742f703b489478d11⟩,
⟨1663,0x34df9bbcbc04041e20e106d02e814209b0430180074038,11,0x10ec1fa867f23381c5876217301d8043d457e14d1⟩,
⟨4119,0x1bd7d4e892c1f40f107403841b40d506803241800ba05802a414009c04c021810007f03e81d00c005902b80e8070018,31,0x19b8205082307862130613108916625550a7b0d3c1b0a405c28092902d145bf8bba17a01da45cc07600a8215f85fa429897e51d8843d49478d11⟩,
⟨1663,0xda86c8f4de24b08083c41d00e106d03541a00c905d02c015209804301d80e806002c815c070018,43,0x1db8260896e20ee3b281e183f50876196032484f70c50405c33f948d2cfa5fdcba60ed22f983b002990a8215f85fa429897e51d8843d494794d109e2174c6711705301c16a875915d81d703ab4aeb9807⟩,
⟨1663,0x1ac9d37892c2020da06802600c0057,52,0x112623c833f8bb516482a085848a3515f85fa42988d551586388c6778e711ab23ac87568e562bb0575caeb14d11d70601872d0e682d145bc4c07180719ca5fe4bfb0d9427840244b0d0e4719d85ffc76117e82fcc5f94762018d21ea4a3cac28cf0⟩,
⟨2195,0x1ac911804001d00e106d0358152078,7,0x4e9872a8e872c3439a0c0317ff⟩,
⟨2755,0x1babcbb892c4581fc08003c41c20d505882a4130079,15,0x605437114a215f6526895385e4259e4a9086a1395122416a887a928f⟩,
⟨3417,0x1ac90f004001fa0f106c03541a00ba054827c136060,6,0x94f0d8f3028564c87a8d94⟩,
⟨4119,0x2000ef07403841be0d806b03541a00c904f826c10c060,12,0x29b653d876c0d8625f64a78bba17a01da45dc075f90f5⟩,
⟨6171,0x1ac912584001de0e806d03401920ba04f826010c079030015c03a019,25,0x2de156834f06c38d8f202e549cb24980e300e5ffc18405aa1b283b10bd00ed22e603b0087a928f2b0a33c02b2857d⟩,
⟨6177,0x6b274de10007883b41be0da06803201740b0050027013609104301e4080005,27,0x67489a8dfb1c4644f055e9109169245a8bff8e5a1cd05868761171d2e225d8c76917e82fcc5f9476212902e603b0087a8bb5⟩,
⟨6171,0x6b274df9ba12583681a00ba04e02600c0057,53,0x12b01b10361cc10800003f41c4038b023c04b00b881568bb53036126830092902c92603818405aa2f405cc0760141928342b0cac297d01d84601cbdc0ed20aca15f429897e92fca3b10449867f1d86063487a928f278458687238cec2ffe02446ca0cf0⟩,
⟨6177,0xd6488901fe0f107783b417408a,6,0x86c93ed281457a8bff961a⟩,
⟨4119,0x1ac912584001b40d006482e815209f04c02180c0057,42,0x5988d3c15683a307388d8f1b0e3ab480b8d592a4e5924b7f180e2f405cc071e0eb230425068a0c8ac311263b0cac28cf02fca3b10be80ec21b285ee076913c22c343b007238cec21ea4a3cc0397ff⟩,
⟨4119,0x3593a6f12583681a00ba04e02600c0057,50,0x9830ab415f83ab45a2981919e82f506fd8bb5202e38c4c0d92902c925bc4c070ce52ec65cc07470cef1d646084a0d141915865614bf28ec42fa03b08bdc0ed21d80601c449867f1d86063487a928f278458687238cec2ffe02446ca0cf0⟩,
⟨6171,0x6b242000fe07883a01b40d6068032416009e04e826c10c060,20,0x29d2536caf1950a281e4ba06b915272ffe58686ca17742f405e7075f90f52b0a5068bdc0ed2⟩,
⟨6178,0x6f5f37597712582600fe07902c015c09201c,15,0x83800004d301c0159432f84d60a6216c0bf49649251e0c202d50cef⟩,
⟨2740,0x1ac9d37892c1b40d005d02600c0057,52,0x260c2ad057e0ead168a606467a0dfb1c6260885ea0bb530364b10314101719de3ac8c1096492de2603867297632e603b00747141928342b0c4498ec32b0a33c0bf28ec42fa03b0887a8d94300e5ee0769018d251e19fc9e100912c34391c67617ff⟩,
⟨4119,0x6b272ee24b07e03c41c20c905d82a4130079,16,0xdc4605457e08f3159e2fc8b0d18072ffe4a9495212cf0bc816a8947949a⟩,
⟨1663,0xd64e9bc4960da06802600c0057,40,0x15c24e9457e0b05176a405c2be94a20a5a526895385e4259e4a9055a0ac3112619fcac28e68300e33c02d50d9427840244b0d0e4719d85ffc7610ec32ec65f4076917e51d88063487a928f⟩,
⟨2740,0x4601a80d303c81de0e805802a4110086,5,0xed426fc4de083e1077⟩,
⟨1663,0x6b274de24b06802600c0057,54,0x75d952a234c3a1c57e05650ac8085c16b8ab41a221c58a0d0d8f1b10355471890d40a5a3b6495912b325bc5260981067f2c926038c0383080b545fe4bfb0d9427840244b0d0e4719d85ffc7610ec32e165d30bd017b81da45d1c75f97e51d88063487a928f⟩,
⟨3413,0x32920980480124014009,4,0x7ea14c815502ad⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2755,0x6b274de24b06d02600c0057,49,0xe271d2a2f9ca2382a420f82f4456188932b0a5a6cc07180719ca33c09e100912c343b08761974c2fa05f9465395522aec3aecb858ed22ac02e0863615632fee35545da951d23a019fc6ca0e4719d85ffc762018d21ea4a3c18405aa⟩,
⟨397,0x3593a6f12582600c0057,26,0xa23907c2aea435095b149815863aeca8e91d00cfe5d30b858ec31d843b480c690f5251e36509e100912c34391c67617ff⟩,
⟨1290,0x6b274de10107883840ae049,25,0xa7d1c4e38905198be7145014285ea16f1301c339475c0e711d5a575c6778eb22bb0601c72b15d6300c5ffcb0d0e68⟩,
⟨1663,0xd64e9bc2020f107083681b00d0054826410e057,28,0x26964da08388faf1f62511082997be28623c1cba8972d2ee840247910fea176a1428aec15d627845868bff92571e6647e0ac28cf0⟩,
⟨2755,0x11083d01c20d806a8334192094,3,0x4790a729554⟩,
⟨4119,0x3593a6f12584001e20e106d03601aa0d006482a4132087,36,0x2ad45580ab6954b27aa2b0caf1934b26b841c47d7944720a65288bde17d12f5a3c1cba8972d254e4a909f217782eea3c880a20fea21ea4a3c9e1161a2ffe495c79991f8⟩,
⟨6171,0x3c41c20da06c02e81620a904d8264128088,8,0x248a4150b99172821a84e4c87a9257⟩,
⟨6171,0x6b241e20e106d03601740a904d8264128087,11,0x4914b970fca2e983c34c0d93c22c345ffc92b8f33⟩,
⟨6178,0x35921de08003f41f40f107403901b40d806b03401900bc0528278128060,22,0x97415ea2a9e55b4aae8d8f26ae5e90bdd91e52ed65f50be997d22944564c6ca158526b8578cb0d17ff⟩,
⟨6187,0x1ac9d37892c4621de08003c41b40d606802c415209904381e40c0058,55,0xa74637018c18500aa86e30dfb0d140fe055e8afb302a2c14c110df62bc64d2c8388faf0e2c511c82990bc1e0e5d44b968e682c785a6cc071807061043d49e1161a2ffe495c00b8f33176a405c952149b0bc816a8953981b23f056146b80d94251e24489ca91b1⟩,
⟨6191,0x6b274de24b11804001b00d506803201760b103c81800ae005,42,0xab48d8f18d8555022a0c2600ae03281550eb207ec606457d8dfb160a3ab4c0b14a22faa5e94734169b2de26038c0383080b545fdc6ca12a429364a9c94793952362391c67617ff01222f446728bb5⟩,
⟨6187,0x3593a6f12583681a00b104381e40c0057,63,0x31b8614029d0554068c0c603f81ba437ec71198151d5a4d2cc0b14a220e25f447d7979c0e2c511c829982b21783c1cba8972d305e2f4472d0e682d366038c038ce5061016a887a93c22c34495c00b8f33176a405c33f92a429364a9cc0d91f82b0a33c06b8018d1b284a3c48913950122391c67617ff⟩,
⟨6191,0xcdd099849611007082ec1420990480124060005,13,0xa50bda31b803e0c2800ee1a281fc149a21ea4a9c9478716⟩,
⟨6187,0x1ac9d37892c1b40d0058821c0c0057,56,0x26d857a8afd888212dc2bf0c1795e31f624cfc9a594a2288e414cbe391dd1d003c1c7cd14732744565c72a8e87305646c49ca89121cd06018b1e180e300e4f08b0d1257002e3ccc5da90170cfe4a9095192a7303647e0ac28cf01ae006340488d941c8e33b0bff928f⟩,
⟨1663,0xd64e9bc4960da068021c0c0057,53,0xca184c0fe00ce8afc1bf6388c5829419302c52885ea125011265ee8be8925c1f945d44ba7174d1e1a60ac953949b2548606c5da90170cfe47e06b815851cb439a0b4d980e300e3394678128f2fee36509e1161a1c8e33b0bff9257002e3ccc048818d⟩,
⟨4119,0x375624b07e03c41b60c005882a40f2020,8,0x148429b43449815272e2448a4c15c0⟩,
⟨4040,0xd64e9bc496101068021c0c0057,58,0x7d11404288e40188ff154b282e414cab014f92a223ec4b9617581e3c3fa48108f2821065d40ba617c32f6e5de48688fe31e7e405c38b0fc824da2ed472b050a2bb0575caeb14d11cd06018c0390f51b284f08b0d0e4719d85ffc92b8f3301220634ac912b625664ac833f928f⟩,
⟨1663,0x6b274de24b068021c0c0057,18,0x9290d8f1b1060907e412b22566526033f90f5251e391c67617ff1b28495c0c68091⟩,
⟨4040,0xd64e9bc49610106d03400c0057,38,0xc0a88f325704914923924c0e2c41888530bb51cac1428aeb95d629a239a0c0318071b284f08b0d0e4719d85ffc92b80911d865ca076917301d805f94762067f21ea4a3c6b8018d⟩,
⟨4119,0x1ac90f0066833010006d03581a00ba05c026c132060,10,0x948122925b648186c38d86248a3650ac28d70⟩,
⟨6166,0xd64e6ec4962300cc03f01e20e106d03601a00c905d82a4132079,15,0x605438b08f3159e41888530bf2300e4f08b0d17ff24ae4a94952128f⟩,
⟨4040,0x6b274de24b06d03400c0057,42,0x570939515f82c145e88bb5302c5288a4d12a72548405c4498fc81ae05614734180719ca33c06ca13c22c34391c67617ff24ae06340488ec32e505d8cbd017d01da45cc076017e51d8819fc87a928f⟩,
⟨6166,0x35921c80d403a01c20d006482c0152099,11,0x578c9a5937c20e4495884610a624da5ffcb0d1257⟩,
⟨1290,0x3593a6f12583400c0057,27,0x49486c40d8f0a142ed4c0b10d425644acca4c0fc82f405dd0ba60ec21da419fc87a928f1b284f08048961a1c8e33b0bff818d⟩,
⟨1663,0x6b274de24b06d02e80c0057,58,0x948122225b6511c77a8e9517fc389c7128be705480b5c903106117a2491444990d42e605e80ba617281d863b087600ed230365a6cb57980e300e339487a928f2784586892b8091194e5548abb1560170431b0ab197f7176a54742850e4719d85ffc6ca0d7023f05614678018d⟩,
⟨3829,0xd64e9bc2000e807083681b00cc05b82a413208702b8140092046,9,0x14720e5e3c1c79980172c3433946781257⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1663,0x3593a6f12583680c0057,48,0x1bf60a907188bd10554526844983f52fca3b0c7620ef5288e55d495c92a70bc84b3c33f8d702d366038c038ce519e00c202d510f5251e4f08048961a031a329caa911d02aec2e0863615632fee2ed4a8e850a1c8e33b0bff8d94⟩,
⟨3025,0x3593a6f08003a01c20cc05b82a413208702d0140092046,7,0x3c1c9d0127d0e5e3ccc00b961a⟩,
⟨3829,0x1ac9d3783e019006a02d014008c008,12,0x54837ec5ea0e562c3439a0c03169b301c601cbff8bb5⟩,
⟨145,0x1ac9d37892c0c0057,41,0x13a024fa3bd41550e3107ea3b647618ec417a2511caba92b9256c4b78981067f170431b05da95632aec54748e81552194e14280c693c201223650b0d0ce5061016a887a928f1c8e33b0bff97f7⟩,
⟨397,0x6eaf53a2210c604041fa0fb07603801b00d5068032416209003081600ae020,19,0x44888fe113a23c83058a728c2618581ab83548ce61d645728b1395982d96603875c1780⟩,
⟨397,0xd64e9bf37424b0e486302020fb06d03601a00c905d02c415009804801e40ae005,42,0x5c87b707ec5fa029885332fe204047118a420baa389c3448e921d5a063438117e91cb439a0b0d1670301c601c2d517f71b6c56146780e8e19f402446728912284c50c07238cec2ffe5dd4be51774⟩,
⟨1290,0x69bf3760a804001e40c205a,2,0x40007b6⟩,
⟨1663,0xb0038010006102f016009a020,3,0x30b035706a9⟩,
⟨397,0x1ac9d37892c31810107d83681b00d006482e81620a804c021c0f2057,43,0x5e249b68c662c4a31b07590c7519cc351033f8c262bc65394a748f3a1e583cd88100f23031a5b2cc0718072fee36d8ac28cf0002e54d467d14310e04142875c0ce51e7c391c67617ff21ea4a3cb0d0091⟩,
⟨3025,0xe483f41f40ec06c035419a0c4,8,0x240052948f315552b305ddcbe89775⟩,
⟨4040,0x33fd9a4cbb846015009802c015c04000a,5,0x7b705c25fa029897e6⟩,
⟨255,0x37af9ba133092c1f409804001f40c205802b8080022005,11,0x13e032f00ff0d52028c23116562d9616a89478db6⟩,
⟨6187,0x1babcdd092c1f80fa06002e815009804802000f206102c015c060005,17,0x17f114843f2053703f601fe25d44e086891d5a5924b78980e061016a8bf48702⟩,
⟨397,0xd64e9bc49618c08083681b00d006482e81620a804c021c0f2057,35,0x40805e894e5184c19fc6730eb22c2460ac0c687021e7c50c0a1309122c345b2cc07180721ea4a3cbfb8db62b0a33c000b95351c8e33b0bff8cfa0a143ae00488ce5⟩,
⟨6187,0x6b2439210107e83ec1e20e806d03601aa0d006683101740b0,21,0x156a2bc6308899d0c4223fa3a4c8f314172b94589cacc16072ffe5868bba97772f945dd0bde1778⟩,
⟨6191,0x1ac90e484041f60f107403681b00d506803341920ba0580244114087,16,0x1f1c578c86b955b27d25060a61148d30565394bff961a2f945dd0bde1778⟩,
⟨6192,0x1babd37892c3f410107e83ec1e20da05d02a013007903081600ae04d,19,0x1e243680708102019fc7138ce119cc3a4c759162729ac5b2cb78980e1b6c142875c0ce5⟩,
⟨6191,0x1ac9d37892c2020fb06d03601a00c905d02c0150098048821c0f2057,35,0x32286150c7518b4582861c148d1d5a60c0a9f8c26305e5f28bc2977a2ee83c8c79796cb301c601c87a928f2fee36d875c158519e054d47238cec2ffe33e80488ce5⟩,
⟨6187,0x6b242020fb07883a01b40d806a834019a0c905d02c0114087,18,0x812901a2bc6435caad93e92c4a5060a4697bc2f945de0bba182b20405394bff961a⟩,
⟨6191,0xd64e9bc49610107d83681b00d006482e81600a804c021c0f2057,38,0x1fb053108b415943528a28187039c475696121d64339c673067f184c60ac381182f2d965bc4c07180721ea4a3cbfb8db62b0a33c0a9a8e4719d85ffc67d17e90a143ae00488ce5⟩,
⟨6192,0x1c908083f41f40f106c035419a0c4,2,0x5e89607⟩,
⟨6193,0xd6488c445821d10004041f80f807883a01c00da06803341920ba058026c122087,18,0xa60901a1f1c4094af190d72ab64fa4a0c14c623363da4bff961a21ea5c88b9997bc⟩,
⟨6194,0x6b2737424b11884041f40e806d03601a00cd06482e816009804381e40c2057,38,0x27984691450159406c853107ec03fc381183112ea27047388ead30605f78bbb97782ee84080a7296492de26038c03928f1c8e33b0bff8db61d70561467800171d1c33e867297e9⟩,
⟨6195,0x1babd37892c2020fd07882a013007903081600ae04d,18,0x4080abd0f121b40384067f19c23398759161229ac5b2cb78980e1b6c142875c0ce5⟩,
⟨397,0x6b274de24b11884041b40d806803241740a804c021c0f2057,30,0x6450c2a18ea31b8aa58975187027047569833184c60c8c17818d0a1433e8b6596f1301c601c67297f71b6c024475c15351c8e33b0bff9716⟩,
⟨6191,0x6b2753a0fe07e03ec1d00da06c03541a00c905d021c100061,22,0x61f0dc61a5634a861c0df6184c578ca7294e920405dd8be60e99291a5868b7f180e1d5a3ac8c0397ff⟩,
⟨6194,0x8a01e80d806a833418809d,3,0x479896a11fc⟩,
⟨6196,0x334811c04e026012007d0308080030005,4,0x13e0fd82810531⟩,
⟨6197,0x35939ba125830015009c04c024010007d030815c060005,20,0xcf21590541078905c21604c1a07022fd25924b450ce5061016a8bf401aa2cac6038c0397ff⟩,
⟨6198,0x6eaf37624b07e030015009804802000c2030,8,0x7ec1b3c20e86800fcc2bf03db0db6⟩,
⟨6199,0xf407403601aa0d0066832413a087,4,0x2eee60c881014e5⟩,
⟨6200,0x3593a6f12583f01e80da06c03401920c005d02c415009804382000bc057,33,0x3f60a6211682c086a50cfe30e06131837306a1c08bf498361e7c2448b0d16cb301c339487a928f2fee36d8048958519e0005ca9a8e4719d83ab4c0397ff⟩,
⟨6201,0x4700fa061010007402800c,3,0xca430c8625⟩,
⟨6202,0x1ac9cdd092c33419007d03a01b40d806803341920c005d02c015009c04c024410e08003e81840bc057,50,0x800097103aa2938ab005ca18501edc3c489750cfe0b8407c05810bdc1408c1c90d722560dd081b12270e2c3d387b48f2f2c925958b4516cb301c601cbff8ce5061016a887a8db600345dd081014e52b0a33c03339290251e0374bf48017⟩,
⟨6202,0xd64e6e849619a0c803e81d00da06c034019a0c906002e81600a804e026010e08003e81840bc057,21,0x3f60c0203fc31289750d5c03e02c098340e0460e8bf496492cac5b2cc0718072ffe33946db0017⟩,
⟨6203,0xdd5e6ec1f80c0054020004001b,11,0x173c46986930d005a28c0707e60f6c2a0857e0ead⟩,
⟨6202,0x6b2449619a0c803f01f40f407403681b00d006683241800ba05802a013008704001840bc057,17,0x3f61ed21b3c20e871630762bf0c1d18370b544a3c6db158519e03ab4c0397ff⟩,
⟨3913,0x69bc43a19a0c803e41d00da06803241740b0050026c122087,6,0x86b8f501dcc3d2487a8f2f⟩,
⟨6204,0x34de19a0c805801fc0f907403801b40d806803301920ba058026c12208704001840b8057,20,0x253c4bac6310f52204631b061506a50e2c3d24a9f979b2f0a5de8bba0f231e5e33c061317f7⟩,
⟨6205,0x6b2737424b04c024010006102f01700ae04d,14,0x1fb053108b41604352867f0e045fa4b65980e300e5ffc6728db6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨397,0x3593a6f12588c42020da06c03401920ba054026010e057,40,0x7ec1b3c216983b15f81ed8c1b183d307830e0613183a307060bc6730eb21d5a5354b0896102b2e3a1c0c697332e445b2cc0718070b544a3cbfb8db601223ae0ac28cf02a6a391c67617ff⟩,
⟨6191,0x1ac9d37892c2020fd05402600ae04d,13,0x183319f43958b08161a1cd06018c038ce51c8e33b0bff8091⟩,
⟨6195,0x1a9d0e703401940c604701840be057,4,0x18d8318863a8d44⟩,
⟨6195,0x1ac9d37892c46010106d03601a00c9054026010e057,37,0xafc0ffc2cb43db0dc6307a60cc6950c381d5a60bc6fb153f184c578ca7294e91e743cb08100f941e445e28bbf17792c34601c67297f701223ae0ac28cf02a6a391c67617ff⟩,
⟨3025,0x3593a6f12584041fa0fa06c03541a00c9054026010e057,11,0x40805e894e5184c60bcb0397f72a6a391c67617ff⟩,
⟨6198,0xd64e6e84960c005d82a013008003e81840ae030,16,0x11282a083c482e10b021c1829796492d146038c0397ff19ca0c202d5149b⟩,
⟨6198,0x6b244960fc06002ec15009804001840ae030,8,0xd9c60ec57e18360b543ab4c0397ff⟩,
⟨397,0xd64e9bc49610106d03601a00c9054026010e057,34,0x2b28a280a5e33bc738850a19f43ac872b14d729aa60d87568bd111e64a9c0c6983317e4586873418062de26038c038ce5251e391c67617ff01223ae0ac28cf0⟩,
⟨3025,0xd64e9bc2020fd07881840ae049,18,0x6740e271c4a2f9c6708eb21cac5848b08161a1cd06018b78980e300e5ffc75c0bc7⟩,
⟨6195,0x4620f105d02c412208a,3,0x43708db91b3⟩,
⟨6202,0x34df9d112584a01800a803c8124080030,3,0x1f303c48abd⟩,
⟨6204,0x69bf37424b09403201800ba05702b015009803080c0042005,12,0x9f601a45210811279c1e2455e86d00e104a3c18405aa⟩,
⟨6206,0x1ac9ce8830015008003c81980b0040,5,0x7fa0f122af4bff8e68⟩,
⟨6207,0x6b241f80c00540260100079030815c092005,13,0x533022e5fa0c1f0b05179239a0b2496f1301c601cbff8bc7⟩,
⟨6208,0x35edac9cdd092c18009804001fc0fa06102f0160092041,17,0xc0b1d3231b85e08bbc12ea1a7c33f868f0da02a08b4516cb301c601cbff8db6⟩,
⟨6209,0x99849607f03e81840a2049,6,0x74c8c0b17822ee86370bbc⟩,
⟨6210,0x1ac9d37e7444960c806002a010007f03e815c080005,30,0x410884e0ea4061c6f0018c04de37182e987dd02a627144ba98410fdc0b4040881350f122af4b381705301c601cbff8ce50b542ed46730091⟩,
⟨6211,0x1af6d64e74049609804001fc0fa06102f0160092005,6,0xc2089750d3e05d03840db6⟩,
⟨6207,0x6bdb593a6f12584041900c005402600ae005,36,0xeda61042e9826f0fdc234c3f302d01022052c09a87b61c626100c21184319cc3ac8b088e87307e59c0b82980e19ca16a875c0bc71d5a2f445da80911c8e33b0c0397ff⟩,
⟨6207,0x35edac9d37892c2020c805402600ae005,26,0x3cb07f717ce610cc0c8ce61d643958a6b94d5307e3ab45e88bc7176a586873418062de26038c038e4719d85ffc0488eb8⟩,
⟨6212,0x3593a6f07f03e010007503481840ae029,14,0x6740e251bca20403fe16f1301c601c6728e56300c5ffcb0d0e68⟩,
⟨6213,0xfb83c41d80e806e03681a00cd06202c015e04c,6,0xa0b94062f763088be097bf⟩,
⟨6214,0x1a42cff83f81f00f107603a01cc0dc06d03581a00cd06202f8160096043813006c02e,12,0x282e5018bdd8c222eb65d644b1959a308a40004310971⟩,
⟨2111,0xdd608083f41f60f107782bc0fe07b02080fc06202d,4,0x2818582c41f8e9a⟩,
⟨2111,0x8083f41f60f107782bc0fe07b02080fc06202d,5,0x140b2c18210074d883f⟩,
⟨2112,0x67f846210107e83ec1e20e806803341920c405d02a012208a044021c0fe07b02080fc062028,19,0x421cbbb10042f744564a0b883f0ef4437089590362e44581c55889121e9c18f83db8658⟩,
⟨5131,0x11803b01d00dc06d034019a0c9062024410e04c,6,0x61015431f205e10bbf1779⟩,
⟨2112,0xd64e90849610107e83e01d00dc06d034019a0c906202a013008703381840b00570260104050020,63,0x5ef0a0b9778280c3e4086e1560225630a081b08402e44502c7a70696030018f8bf407b7308c13d867404d31bd82e506fb164919ca33c087a928f002e581c6730ce10cdc2ac432c069c122423c833c89750d1e2a1c5140a3519de3958c03161a1cd05bc475c0eb22c2453587238cec2d146038c0397ff⟩,
⟨5132,0xd64e9bc49610107e83681a00a804c021c0ae041,50,0x6740e251bca378c4201844149c23c833c8a87145017283680a352d1416a8a9a92b0251e53d4ac28cf00a140244a6b0c26305e5fdc6778ce11d6458487238cec1d703958a9498062c3439a0688818d307e005c68c8ce52de26038c0397ff⟩,
⟨6214,0x6b274de24b07f03e01d80dc06d03401920c406002e815009804382000b00570260100050020,59,0x258cacd1000308a43708959036253a3d386fb0f7e0c7c378cbae972209ac13d8514140b0f5c25c02348565022003641fb03f3148414ccbf300ce02e829bcbf407890f725924b78980e19e043d494797f92fec024400b95351c8e33b061317f719de3ac8c038e56300c5ffcb0d0e68⟩,
⟨6212,0x1ac9d3783f81f008003081600ae029,14,0x51418440fce33bc6708eb21cac6018b0d0e682de26038c0397ff⟩,
⟨5132,0x6b274de24b08083f41b40d0054026010e057,27,0x6118a4d87080f126110a06182f2c24581ca6b0e4719d85ffc0488eb81a224ac094794f52b0a33c0a94818d307e005c68c8ce5⟩,
⟨6214,0xd64e9bc4960fc07c03401920c406002a013008704001600ae041,51,0x5de080d108710c40fcc3db843a2fd040942988533149c37a008088f219d239dc4080e230cdc19e42e506d0146a2ca85920b3b15043968b4516f1301c16a887a928f1b6c005ca9a8e4719d85fa42850e56300c5868734009119ca3ab4c0397ff⟩,
⟨6215,0x1ac912583e01800a803e81840b40580200080032005,11,0x388c08081101cb439a0b0d1649301c601cbff8db6⟩,
⟨6216,0x35939d106002a010007903081680b0040,7,0x1ff03c4983e2de26038c0397ff⟩,
⟨6214,0x6b274de24b07e03e01a00c9062030015009804382000b0057,16,0x308e14cc38417e8309061186728091002e3958c03161a1cd03ab4c0397ff⟩,
⟨6215,0x6f5c10007f03c81a40ce05e02c015c03e01b,7,0x13702698a9217285bc4b828cef⟩,
⟨6217,0x3593a6fcdd092c1f80d9068032418209804a021c10007f03c81a80ae020,48,0x20643d48894852b2ac00fd81f98c2801fe3a6453e8dd51b8c611c968050209f4189461306ae0cfe5b2c2d510f52fee36d800b92b0251e33c04ba89c119cc0244c0c8a330a6215945140cef1ce23ab4b78980e300e5ffc68897e9⟩,
⟨6218,0x6d43647a9dcdd668c1e80f107403241880c105d028012208a044021c10007f03e81e40ce06102c015c08001b,34,0x863887a267418acb8f171d2d044124b208f4e037829ec31e04d31ba4611c5490b941ba8006800b89c13032174cb828ce6146615945140cef1ce25bc4c071807⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨397,0x3593a6f12584041b40d0054026010e057,74,0xc1897de184c5ddcbbc17742ef230e08438a78204a37546f40dc630940fcc38104200e2c612471187962fd014c429785330aca28cc514181919de6110759142629ae2d70c230e711d5a5030bf4850a1cac54a490114f52b2234440c698061cb439a0b0d16f12dfc6038c0385aa21ea4a3cbfb8db601223ae0ac28cf02a6a60fc00b8d1919ca391c67617ff⟩,
⟨397,0x1ac9d37892c2020da054026010e057,34,0x1fb06cf083a2bf03ff07b60d4a60f46950c381d5a31d4c178c6c184c5468a8c11c6194e0634c1f80172d966038c038e4719d85ffcbfb8db601223ae068c8ce5⟩,
⟨5132,0x3593a6f12584041fa0da06482a0130057,62,0xa0b95061224421c33c82d7150e085c5140531146a1c1cbf48c2318405554a8c14e519de61202850cfa184c3ac872b182f2c245840b0394d62c3439a0c0316492d145bc4c07180719ca0c202d517f701223ae0ac28cf01d805dd0bbf97b81da45fa0bf317e51d88063487a928f2a6a391c67617ff⟩,
⟨6193,0x6b274de24b07e030015009804302000f2057,54,0x76709630cce4dd82d80de8156221884b882df19d239dc71186930cdc29387e40531146a2c9059d8a8214dc526838397e9309027042850cfa1cb439a0b0d16492d145bc4c070ce519e00c202d500912eb25c9075f97e82fcc5f9476210f5251e3ab4c0397ff⟩,
⟨6205,0xd64e5dc4960fc06002a013008003f81840b4041,21,0x6580b601a4c16f85640b0214c4bf4983b0d9e2a08b45180e061016a887a928f1b6c3ab4c0397ff⟩,
⟨6205,0x3593a6f12584041f80c0054026010c057,29,0x2e10b0214c438397e90f122bf0c1e8eb22c223a1cc189649301c601c67283080b54391c67617ff01223ae0bf417e62fca3b1087a928f⟩,
⟨6205,0x1ac9d37892c2020fc054026010c057,30,0x2b2853114505fa46778e710a1433e87590e5629ae5354c1e8ead2c3439a0c0316f1301c601c6728e4719d85ffc0488eb82fca3b1087a928f⟩,
⟨397,0xd64e9bc49610106d02a0130057,9,0xbb528182f44c1e818d1c8e33b0bff8091⟩,
⟨5132,0x1ac9d37892c2020fd06482a0130057,70,0x921179203aa558076e90001ea030a043104f6122425c44ba8ab10cdc11a4097016201f0006816b869c150e12a000b82170f6e28a0adf8ed90a601730c220cef30901428c098cfa184c3ac872b182f2c245840a6b161a1cd06018b24968a2de26038c038ce519e00c202d517f71b6c024475c15922b804ad80c6928f2a6a391c67617ff⟩,
⟨6191,0x1ac9d37892c1f80f806d830015009804001840b4005,20,0x1c46040459d85300b9861202850cfa1cac601872d0e682c3416a89478db62b803ab4c0397ff⟩,
⟨6207,0x1bab12583f01b60c0054026010007f03081780b0041,18,0x2d786250cb01ab8c1d86930d942a0851b968a2d9660382d5128f1b6c4c0896f0ead⟩,
⟨6219,0x49611806d8300150098030815c080005,8,0xa706048298078915f816a894795c0⟩,
⟨6191,0x1ac9d37892c2020fc06002a0130057,25,0x5300b0260ecc1f86ca309633987591611305e5924c07180719ca16a87238cec2ffe024475c130225bc063400b983d⟩,
⟨397,0xd64e9bc49610107e02a0130057,24,0x145033bc738981319f43ac872b14d729aa60bc756961a1cd06018b78980e300e33947238cec2ffe024475c018d⟩,
⟨397,0x6b274de24b08082a0130057,8,0x176a50305e8818d1c8e33b0bff8091⟩,
⟨5132,0xdebea742000fd07883a01c00da06a832418008704001fc0f206102c015c082020,36,0x22444b447c814a627d8305c61117d12f005dd8bbd17162f725ee8bdc17bd2832244833c955d29ca2a1c69e0ca7184c28a035706a90cfe33bc673168a2d965bc4acc0a35⟩,
⟨6191,0x1bd7d4e892c2000ff07e83c41d00d5068032418008704001e40c205802b8104040019,32,0x2f785de0a0d1087122455b081186792ac053945438c29184c28a033f84f309e425d416b846901b203e010b96492d145b2cb7883080b5436d800b8a35⟩,
⟨6205,0x6b274df9d1cbb04001fe0fd07883681ac0d006483001740a804d821c10007502080e8070020,33,0x115928143d6480210dc210e6094a7a92b01e465dd8bdd17bd07ec0fcca0e843a12242ac433c869c150e3968734161a2d146038c0397ff21ea54d4acc1585⟩,
⟨5132,0xd64e9bc4960fd06d03401920c0054026010e08003c81600ae041,52,0x2f785de0ab6908707e655b0811845c2ac031b8aae94e5185230984ba86a90cfe27106738a28307a5fa0298852f0a6660bcb6596f121ea5fa451a85ca251e16a8b450eb228181b402850ce52b0a33c0a9a818d1b6c0244bfb8e4719d86038c0397ff⟩,
⟨5132,0x6b274de24b07e83681920c0054026010e08003c81600ae041,18,0x63a8c6c0d525468653940c0da05b2cc0718071c8e33b0bff97f71b6c14280488ce5⟩,
⟨5132,0x3593a6f12583f41f00da064830015009804382000b0057,66,0x80001d918444370bde17b9281660948dc955d29ca34f061306ae0cfe25c027904f60f721ab43d7046901b2159417083f612ea290829997e6019c05d03840a6f29365fa0c24140c0034005cb2496cb301c601c67283080b5443d494797f72ff25fd86db0091031a54d47238cec2b3056146780e56300c5ffcb0d0e68⟩,
⟨5132,0x1ac9d37892c1fa0f806d03241800a804c02000b0057,44,0x2bc65020af7941a28321ec43d591b4238c0f5c15402170aca0b84bf4053129341c1cbf317e52f703b10769140c2fd2142872b161a1cd06018b24980e300e339418405aa21ea4a3c048818d2a6a391c67617ff⟩,
⟨4137,0x6b2753a10007c83801b00d5068032410e08003081780b0020,9,0x10291a783098357067f2d966038c0397ff⟩,
⟨6191,0x1ac9d4e84001fa0f907883a01c00da068032410e08003081600ae020,21,0x155d2a7e55b463517ba2f0e5df0ab61023205431b07590c7519cc351081498072ffe56146781529⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨6191,0xd64ea742000fd07c83c41d00e006d032410e08003081600ae020,10,0x63a8c6c0d525468653982f2d966038c0397ff⟩,
⟨6205,0x34de24b07c83c81e20da06c03401920980438184082021,17,0xf492ee85ccc79f0f231e443c941fb03f30d9c107436790f5251e36d8a9a8716⟩,
⟨3913,0x34de24b07c83c81e20da06c03401920c004c021c0c2021,18,0x7a497742e663c8c7928f3e1f280fcc381070608401c1c57e183d21ea4a3ca9a8716⟩,
⟨6205,0x3593a6f12584001fa0f906d032418009804382000b0057,17,0x3f6083a1b3c57e0702238c3d24c17961a2fee36d804895351c8e33b0bff9529⟩,
⟨6207,0xdd587d83e010007f03dc1e20e806b03401800b6040010406e020,9,0x91228341a20afc899028863ac8b45180e⟩,
⟨6220,0x10e03f41e20e807283541920a4,4,0x267257bca749598⟩,
⟨6221,0xdd5ea744cc24b0e403a01b00d5064831810006102f01600ae020,8,0x29ca3098a6d867f0d5a5b2cc070db6⟩,
⟨5132,0xd64e9bc4960fd06d03241800a804c02000b0057,39,0x2bf03678707309a339875915102bf6578cc261354288e56a0a3d14602fca5f10bba0ec31d883b48c1e952928185868c0390f5251e5fdc6db0091031a54d47238cec2ffe5660ac28cf0⟩,
⟨6205,0xd6487242000fe07c83c41d00da06c03581a00b0,10,0xafc9443283456a0a3097bc2f905ef8bbc1774⟩,
⟨49,0xdebe9bf37424b0e403a01b40d806a83401920c0054026010e0800308104040018,19,0xc422d0c2607e60b5ca728f23204043d4bfb97e80a66005c2e5128f0b545a2829897e9⟩,
⟨6207,0x3593a42ce887242000fe07c83c41d00da06c03581a00c00400104070020,20,0x108c208033c886f307e1a20489183d1d645a28c0718072ffe5ef8bba17bc28c256a0be41778⟩,
⟨6207,0x3593a6fcdd092c2000fd07c83c41b40d806b03401920c0054026010e0800308104040018,29,0x133a2bde53a4af195fb307e4d5051f95a828f45f20bbc17750062293829785ca2c345a28c0718072ffe16a894795352b305614bf40533⟩,
⟨6222,0xa0030010004101d80e004001b,3,0x1a4c2e78a50⟩,
⟨6207,0x1ac9d37892c2000fd07c83c41b40d806b03401920c0054026010e0800308104040018,27,0x3c8cbbb82d72f8e09b0a31875d1064208c42306790d10234cc2701350fcc1ed8c1f961a2ce05a28c0718072ffe16a8a9a8017⟩,
⟨6223,0x69bf3a397612587202200e806d03601aa0d0064830010e06102000e8052020,12,0x8b402ac2148c2607e65394791902021ea4a3cbfb8017⟩,
⟨175,0xd64e7472ec24b11883e41e20c005d02e416209802000e8052005,11,0x2bc03203f6122460cc87a928f157a5fa457e0a42⟩,
⟨6207,0xd64e9bc49610007e83e41e20da06c03581a00c906002a01300870400184040018,31,0x60f4a0e80af28f45ef0be417782ef2613c298852f09f65fa43c48afc307e3968734161a2c786038c0397ff0b544a3ca9a95982b0a5fa02998017⟩,
⟨6224,0x6f5f37424b06002a0130090040014009e0410100070030005,15,0x23021d039d07ec199c29884f80b945fa4b1e168a0b544a3cbf40533⟩,
⟨6224,0x6f5c4960c00540260120080028013c09a0410100070030005,17,0x645104613dc42303f60cf202ac34408d3309c1f983db18502c785a282d5128f⟩,
⟨6207,0x1ac9d37892c1fa0da064830015009804382000ae020,41,0xab08520fd829884fb2fd21e2457e18500c3831b061306a52a3454608e30ca7307e58f0b65980e300e33c02d5128f1c8e33b0bfb8db6031a34447438ce32ffe5fa02998581281833940488017⟩,
⟨6207,0xd64e9bc4960fd06d03241800a804c021c100057,18,0x1fb041d0d9e2bf038111c61e9260fcb0d0e4719d836d86888e8719c6503004897ff⟩,
⟨5132,0x6b274de24b07e83681920c00540260100057,47,0x1a204c808d31d646138afd86cf2bc625b857e184c2fd24d5051f85312b5051e8a3017e52f883b0c7620ed2307e3a1c2c08ce31a225030b0d168a301c601c67285aa21ea4a3c6db0091031a54d47238cec2ffe5660ac28cf0⟩,
⟨6207,0xd64892c2000ff07e83d01d00dc06803241800a804c021c0f206102b8100040019,40,0x22b24000a0510dc2f7a4bcca0e8f4e02f460943d7063e148401c026b0a6f29365fa023487890f7203642b282e11cb439a0b0d1649301c601c18405aa21ea4a3c7238cec2ffe005c67d0ce5⟩,
⟨6224,0x35939d1cbb04001fe0fd07a03c41d00dc06d03401920c406002e813608702000e8062029,27,0x4a74948115a2260401081b1046210e3d40bbb10dc2e446094b9897ba2f7a0fcc1fb141c283a10a448917ff1cb439a0b0d10f5⟩,
⟨6224,0x6b274de24b07e83681b20d0064830015009804381e40ae020,58,0x9481130253a40d88ad17222e625ef4823141c283a3d408db93ce304a1db803202d702840a30c2808100fce1e2455e8a422fd014c429784fb0a6660fca7a92b01cb439a0b0d1670301c16a8947818d2a6a391c67615982b0a33c000b8eb21b48601cbff97e915f82cd4a060091⟩,
⟨6207,0x1ac9d37892c1fe0fd06a83401920c0054026010e07902b8100040019,30,0x6370c2a2a98309835384f22aaa34f02348975307e036407c05652c925b2cc0718072fee36d80c695351c8e33b0bff9598002e33e80488ce5⟩,
⟨6207,0x3593a6f12583f41b40d0064830015009804381e40ae020,41,0x3f601723cf8489141d2f785de0c278789157a5fa0298852f09f614ccc1f98501cb439a0b0d163c2ce060382d510f5251e54d47238cec2b0a33c000b8eb21b48601cbff97e915f82cd4a060091⟩,
⟨6207,0x1ac9d37892c1fa0da064830015009804381e40ae020,37,0x42904f40fd80320135102014c427d8789157a260007c017512ea5530ab0151a2a304718c1f97e91d642bf06d20b352c9259c0c0718070b544a3c7238cec2ffe0244a060017⟩,
⟨6224,0x6b2439210007f83f41f20f107403601aa0c9,14,0x99d15ef29d2578cafd93542b5051e8be417782eea5ffcb0d1598⟩,
⟨6225,0xd64e9bc39010007f83e41e20da06a8340192087,13,0x17c72b503cecafd95ea2bc653a479190202ffe5868a9a9529⟩,
⟨6226,0xcdd092c23c09804801840ae04f02080dc038018,9,0x3fd07ec194026f853109f05fa42d5128f⟩,
⟨6227,0x1ac9118888443a1fc08003fc1fa0f907883701b00d506482dc136087,14,0x90011e4294853a4af1901e281443709f612a62ffe586887a9598⟩,
⟨6226,0x3593a6f12583f41b40c9054026010e08103c015c082020,51,0x2ac21683f60a024b64c2987b630a45f14be20e8028c65180a2500f8288e25d4aa6011e18d85580613151a2a304718653985130a03ac859b961a2c785924b2b165d301c601c94797f701220634a9a8e4719d85660ac28cf0002e54a474397ff⟩,
⟨272,0x6b274de24b07c83681a00c906002a013008702b8100040019,36,0x1e5e15f879197772f8e518c0bd0a4214de526c71187890f72044017085811cb439a0b0d1649301c601c67283080b5402440c695351c8e33b0bff958519e0005ca948afc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1406,0x1ac9d37892c1fa0da06803241800a804c021c0ae020,37,0xaf307a6140a3d17c82ef05de4c2787892fd014c429784fb0a660440b1e180e300e16a89478091031a54d47238cec2b30561467800172a523a1cbff97e915f86148c1f940c⟩,
⟨6224,0x359227e12583301800a804802040fe06102b814009e04d0200080032005,26,0x1fe83f609ac2ab82f785ee1d2a29bc30e09750f121a9c07c02e10b025924b2e96cb301c601cbff8ce5061016a86db0c75⟩,
⟨6227,0x12584401800a804c02400a004d0200080030005,12,0x15610a43c483f62fd014c427d85330b544a3cbf48afc⟩,
⟨1406,0xd64e9bc4960fd06d03241800a804c021c0ae020,27,0x5530759097530a003e0c298c6c2ac03098a8d1518238c329c2bf1852307e58f0b24980e300e391c67617ff2fee0244a060017⟩,
⟨3913,0x1ac9d37892c1f20f106d03401920c004c021c0c2021,3,0x3d24a94961a⟩,
⟨6207,0x35920ff07e83c41d00da06802e81600a004d8244110087,14,0x77310dc2e443d40b9897bd208c5070a0e97ff1cb439a0b0d10f5⟩,
⟨1406,0x6b274de24b07e83681920c0054026010e057,43,0x290827d93ce00d246dc8d98912307e3ac84080da41cac3d248e303f30e041c18210070715f81e2455e86c70e101c582bf00172c3439a0c031670301c601c18405aa21ea4a3c04895351c8e33b0bff940c⟩,
⟨6224,0xd6488702000fd07883a01b40d506482040c2041,16,0x2bc66130afd93542b5051e8a948eb21d0e2cdc59a961a300e5ffcacc17c4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<98 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0035006800cc0190030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8c0e807100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c029805a00b2016002b805600aa0150029005100a0013c027004d0098012c02500490090011c02300450088010c0210041 else 0x17e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880ff016002b805680ac015602a8054854c0150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c0490090011e0238046808c011602280448088010e02180428084010602080408080)) else (if page<4 then 0x1f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce60d0c2980e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2607006800cf019c0334c0f00cc0196032806480c8018e031806280c40186030806080c0 else (if page<5 then 0x27a04f009d813a027204e009b8136026a04d00998131026004bcc1e012e025a04b0095812a025204a00938126024a6048092012302440484090011f023c047408e011b0234046408c0117022c045408a011302240444087810e021a0430085810a0212041c08301050208040c0810101020003f807e80fc else 0x33605d80ba817402e605c80b8817002de05b80b6816c02d660d40b5016902d0059c0b3016502c8058c0b1016102c0057c11c815e02ba05700ad815a02b205600ab8156082c27600aa80af02a8054c0a9015102a023bc0a7814e029a05300a5814a029205200a38146028a35800a181420282050009f813e))) else (if page<9 then (if page<7 then 0x36606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e0678c0d019d03380668c0f81990330065cc2181950e5e06500c98192032206400c7818e031806280c48188030e06180c285030308060c0c10181030005fc0bf017d02f805ec0bd1842309605e40bc0177 else (if page<8 then 0x3e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4 else 0x46808cc1190231046008bc117022d045808ac1150228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f4)) else (if page<10 then 0x4ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047008dc11b0235 else (if page<11 then 0x5640ac41580d55055e0ab815682ac05560aa815482a8054e0a981528ef505480a8c15102a105400a7c14f029d305c0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b8276 else 0x5de0bb817682ec05d60ba817482e81f900b9c17302e505c80b8c17102e105c00b7c16f02dd07de0b7016d82da05b20b6016b8ad805ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b3)))) else (if page<18 then (if page<15 then (if page<13 then 0x65c0cb4196032b30720ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f0 else (if page<14 then 0x6dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f else 0x75c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f)) else (if page<16 then 0xa080fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af else (if page<17 then 0x85e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105420a041308241044208040f081c1034206040b0814354c2048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f0 else 0x8e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845d08b8116c22d045908b0115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430))) else (if page<21 then (if page<19 then 0x96212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d02398472 else (if page<20 then 0x9e013bc27704ed09d813ac27504e909d0139c27304e50a0e139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2 else 0xa6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e2c5828f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c284850800621408280850009fe13f827e86b409f813ec27d04f909f013dc27b04f509e813cc27904f1)) else (if page<22 then 0xae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a9604402a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29a8534 else (if page<23 then 0xb6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857d0af815ec2bd05790af015dc2bb0575 else 0xbe417c42f805ef0bdc17b42f605eb0bd417a42f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb984a0bac17542ea05d30ba417442e805cf0b9c17342e6183b0b961728c2705c90b90171cc2385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b6))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xc6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f3 else (if page<26 then 0xce019bc337066d0cd819acc27866a108019a433406670ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a0633 else 0xa6c6124356982f309a1ab035586aa0d521aa035386a60d4a1a9035186a20cfe1a84350069f0d3c1a7434e069a0d321a6034b86960d281a4c34906910d201a3c347068d0d186054345868a0d121a2034386860d0a1a1034186820d021a0033f067d0cf819ec33d06790cf019dc33b06750ce819cc3390671)) else (if page<28 then 0xdd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c3f486c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1acc35906b10d6040a435786ae else (if page<29 then 0xe561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087001e921bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed else 0xed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cb8396872c))) else (if page<33 then (if page<31 then 0xf581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d else (if page<32 then 0xfda1fb02f407eb0fd41fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad else 0x105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd18440ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee)) else (if page<34 then 0x10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac2150429885210a22140427884e109a2130425884a109221204238846108a21104218842108220fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d else (if page<35 then 0x115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c183a112e225844a889411242244448088f111c2234446088b111422244440887110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f else 0x11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c211822300c1b08bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af)))) else (if page<42 then (if page<39 then (if page<37 then 0x125c24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ee else (if page<38 then 0x12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c4498092f else 0x135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f)) else (if page<40 then 0x13de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af else (if page<41 then 0x145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10021008a45078a0e141a28305058a0a141228205038a06140a1a545020132140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f0 else 0x14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c604c51e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c))) else (if page<45 then (if page<43 then 0x15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b else (if page<44 then 0x15d42ba45740ae715cc2b945720ae315c42b845700d6116922b7c56f0add15b82b6c56d0ad915ae2b5856a8ad415a62b485688ad0159c2b345660acb15942b245640ac7158c2b145620ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a60f8c240ab315642ac45580aaf155c2ab45560aab else 0x16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c600cb0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516086100c088b0316042c045800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb)) else (if page<47 then (if page<46 then 0x16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce0c280b37166c2cd459a0b3216622cc05978b2e165a2cb05958b2a else 0x17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b) else (if page<48 then 0x17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a02f3c5e70bcd17982f2c5e50bd117922f205e38bc6178a2f105e18bc2178261045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab else 0x1850309c6130c251848308c6110c211840611460f8c1e183a307060d8c1a1832306060b8c16182a30506098c1218223040607940b181c30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea)))))) else (if page<73 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then 0x18d231a06338c6618ca31906318c6218c2317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c29 else (if page<51 then 0x195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a else 0x307033946720ce319c461186709819181a338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa)) else (if page<53 then 0x1a38346c68d0d191a30345c68b0d151a2814286898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf6305833d467a0cf319e433c4678018d0afc5030c188cef19dc33b46760b1719d6062c6750ce919d002446738ce6 else (if page<54 then 0xa0a35746ae0d5b08bc35686ac0d561aa835486a88d501a9e35386a68d4c1a9635286a48d4808ae351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d else 0x1b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb18171aea35d06b998181ab235c86b88d701ade35b86b690171ad835ac6b518221ad235a03e50d671acc35946b218141ac635886af8d5e))) else (if page<58 then (if page<56 then 0x1bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d99 else (if page<57 then 0x1c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd9 else 0x1cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c078438ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e19)) else (if page<59 then 0x1d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e08931cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e58 else (if page<60 then 0x1daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba15683ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e97 else 0x1e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce60fc7730ee51dc83b8c7710ee11dc03b7c76f0edd1db860a476d8eda1db23b6076b8ed6)))) else (if page<67 then (if page<64 then (if page<62 then 0x1e9e3d387a68f4c1e963d287a40f471e8c3d147a20f431e8460ac0a2182418c03dacc100f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f15 else (if page<63 then 0x1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b50f6930203da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad9826301e3d687ac8f581eae3d587aa8f541ea63d487a88f50 else 0x1f9c3f347e60fcb1f943f247e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f9630363e547ca0f931f223e407c78f8e)) else (if page<65 then 0x201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb8c1b982830543fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf else (if page<66 then 0x209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b30a240a88141027204c4094812102320444084810101f203c407480e0d572036406880c9018202c405480a101320244044c169010201e4038806900c else 0x211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b))) else (if page<70 then (if page<68 then 0x2190431c86310c52188430c8610b332182430085f90be217a42f085d90ba217260cc85c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b else (if page<69 then 0x220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc4394872182121c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d03046433c86710cd2198432c86510c9 else 0x228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107)) else (if page<71 then 0x230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147 else (if page<72 then 0x2388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236860948d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a609c8ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187 else 0x24064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a856191e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c5))))) else (if page<85 then (if page<79 then (if page<76 then (if page<74 then 0x248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e48189029204 else (if page<75 then 0x25024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b981624ac495492a125324a44944928124f249c4934926124b249449249241247248c1a6c9229244 else 0x25804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c9510f9225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a109419282)) else (if page<77 then 0x25fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b48c1912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c1 else (if page<78 then 0x267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c0855262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c089809300 else 0x26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f984c))) else (if page<82 then (if page<80 then 0x27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a9159e4ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e else (if page<81 then 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd else 0x287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050c1e941328245044a08140f281c5034a0514092810501ca0314052808500ca01140128004ffc9ff13fd)) else (if page<83 then 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca21050628825100a1f943e else (if page<84 then 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d else 0x29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378c1814dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd)))) else (if page<91 then (if page<88 then (if page<86 then 0x2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc else (if page<87 then 0x2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c else 0x2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c)) else (if page<89 then 0x2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc else (if page<90 then 0x2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc else 0x2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c))) else (if page<94 then (if page<92 then 0x2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c else (if page<93 then 0x2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc else 0x2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc)) else (if page<96 then (if page<95 then 0x2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c else 0x2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c) else (if page<97 then 0x2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc else 0x6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 19, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6227) : wantedMask i=outRhs i := by
  by_cases hh49 : i<3136
  · by_cases hh24 : i<1536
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
    · by_cases hh36 : i<2304
      · by_cases hh30 : i<1920
        · by_cases hh27 : i<1728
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
        · by_cases hh33 : i<2112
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
      · by_cases hh42 : i<2688
        · by_cases hh39 : i<2496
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
  · by_cases hh73 : i<4672
    · by_cases hh61 : i<3904
      · by_cases hh55 : i<3520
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
        · by_cases hh58 : i<3712
          · by_cases hh56 : i<3584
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
      · by_cases hh67 : i<4288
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
    · by_cases hh85 : i<5440
      · by_cases hh79 : i<5056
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
      · by_cases hh91 : i<5824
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
        · by_cases hh94 : i<6016
          · by_cases hh92 : i<5888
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
          · by_cases hh96 : i<6144
            · by_cases hh95 : i<6080
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases hh97 : i<6208
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6159, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221) j)) : ∀ i<6227, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
