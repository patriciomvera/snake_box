import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<96 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060304b332880454200c070908025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,528) else (if page<2 then (0x33e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070201872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c02018071103050700,529) else (0x32b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040332c701af0f3a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d080304180602019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b060301e118060303338d03d8380319010408080231881f1c044557290703048731e3042537410807080201872d02a52d32a8045c35080303c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f0408050a00,546))) else (if page<4 then (0x1c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020270c050800,582) else (if page<5 then (0x3050202021b060401d603050210080719080332c7605e29040432fd28580827050433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a022eef02b33d43412e0603318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac0976030202111014050a00,597) else (0x1010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080132a4200180410f0f050c33090131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070233c6280f06220811070231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022eef02b35d2308392e070232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a064017050301b728081804023485120807110f06022e33e776060417060401ef010801bd2001b608120807120e090202a301af11030501da071f190724050700,587)))) else (if page<9 then (if page<7 then (0x1009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c0a0202e8019e2eea039f20280710085c0a0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34b2042054111f070235a60b0107051c060233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432140050700,577) else (if page<8 then (0x1c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b06010181060900,366) else (0x32f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f02080800,606))) else (if page<10 then (0x1f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060230fe03d20f3a040301af1435030330df039b2908110503019d31a9724e2e0a060330fe03d20f32040430a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e040333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210711081000,566) else (if page<11 then (0x1c12e0907050a060101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d0701083802026201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e0180703023c080700,400) else (0x33b0010132bd010104a6010104a20101049e0101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f38018621050536ef1008070811060336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050430bf02b71001a8040501b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a070104872f9f02d9201802050910031c0a07121e1610013192740c052a11071911150a0134e80a0e3004027c0c05052e011f011e09025b32f5107e3b050333ef0f071208071917080230a403e102380710060234f20e082104033493550a190717060334e80a020501c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a0a0900,461))))) else (if page<18 then (if page<15 then (if page<13 then (0x2001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e30b0200,521) else (if page<14 then (0x100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152902020d0700,418) else (0x20a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110e020f0900,405))) else (if page<16 then (0x30b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b3374009050202e9019d2e31c2202009183f0a1708070d0101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350a0918100600,550) else (if page<17 then (0x40438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f85048a020330b801c00197030320200202200103101010030133946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb68582010070233fe071a0f1805035b019d5b31f63f0a0e070302e9019d5b31e61f0918160a07090f110d00,446) else (0x3a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f090220010310080202020638110400,480)))) else (if page<21 then (if page<19 then (0x39f0106039a01060397010603920106038f1806011130060134a57e070301171d0a080236a136072101190707020180350b350406060236f00906011c03012108014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b221040333c9071131070722302017070b0201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e31804031130140700,478) else (if page<20 then (0x2eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b28060102f0435d230401019d2f8603a3077005022eac03a31003042eef02ea211f0927060303a310081f40050230a303a211081f310f1908012f85028b43250b370e083f030608180d0130a303a317086110060117308501825e030417080802070a1c41020610013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a21806011130160700,447) else (0x10010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602328801c10711312d33070402a531a4420608101607065b33de06290a200603318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f0701121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c30180700,488))) else (if page<22 then (0x45038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050133d970070f13050220010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a648381810190900,474) else (if page<23 then (0x338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c0309181a0600,401) else (0x4001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110301b0300,471)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x2d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f2003060134a10a060d2a0a37021e0900018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e02020808301d0400,502) else (if page<26 then (0x318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d319101804045031807015b01cb2fe301c01f250401071020290c03318a01800e290a20060234881b023c5f200a0702173185018d0208290719070902018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050233cb1608018927050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f09050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a000180010132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e02201f0400,554) else (0x328a01042eef03b30204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010531db010502043703032eef03bb020432880105020c2f0303202020030134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018001034008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b070113381070072106002c30fc0183019f1f070f0c1e01050c020c600f0102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070133d809080760050333ca0e11083f0f112208025b33c6100d2a0a3707010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a200900,480))) else (if page<28 then (0x1af12020501b70a020501c00130070705060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c84877030107070a070b150a07110e700b012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f06016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f04303032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a0403400315180307264008010180023e0301018001032001032f8501cd01ff140a04060202023c03010180010320080202020602020404380301028f31ba1807091c230918170a360c010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c4f20210600,424) else (if page<29 then (0x400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c0102380802020404020140020225040003941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e05240900,401) else (0x31c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf08270400,421)))) else (if page<33 then (if page<31 then (0x1803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010201b430a302f5022c050230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020332ff10020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a5f280900,454) else (if page<32 then (0x319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020334d0010433f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f07015a32f106781f09012e08012d35b8020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080133d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e290b00,460) else (0x32bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b0204338705018008022c0600,416))) else (if page<34 then (0x33b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf060a20070201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf01802e0400,515) else (if page<35 then (0x19d2f8603bb030402f04b1f0303019d32b81018040332a9180a1504031030020231f201d429020c0c24070234a2093769040334ac3505051748060334a2404821171006012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100001f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232f31b1040111621070231ff01f00f031e0719300800,503) else (0x601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f08024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a33703032f8a02c93014330503019d2f8603ad022b3010310800,421))))) else (if page<42 then (if page<39 then (if page<37 then (0x1b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b0602018730e31c02ca0711310707081a0b0207030e270302050710190a0201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb203957c0402712fb2019501f5030c0c105c04360b00018001014201014001010a010101a501024001020408330300,592) else (if page<38 then (0x35a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c33902121060360800,498) else (0x1b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070101b633c60906013069070235aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a060202e832932807071a06032d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a080910170a370900,537))) else (if page<40 then (0x35a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080135aa20204811050301f807050c040301fb04080911050233d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c120f060233d401f8071110010e11080101ff03020c0720060201fb04111116050233cd7c07071811080908015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b40370700,525) else (if page<41 then (0x30010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060133ac01043381067a030232fb40710302019d309101c03f09010710055b0a0231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030102f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050230fd02b11809060188060330fd02b1180f790f1220380900,498) else (0x1fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101872c33a419250a1205130701280c0201fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402020202403b0400,506)))) else (if page<45 then (if page<43 then (0x1c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c0202cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd901803e0400,576) else (if page<44 then (0x34d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b100716070132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c04404081060400900,537) else (0x33f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a410700,402))) else (if page<46 then (0x1b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408450400,382) else (if page<47 then (0x31e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189200402081802021b02d1019903031b03cc021c040310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f014051480600,360) else (0x40c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030101db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330a0a023201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d20490700,504))))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then (0x4b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf1402070f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100c044d0400,423) else (if page<50 then (0x39e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a3046703025a30f31c01e1020c100b1528380b0233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f0400,339) else (0x1f931e8071118080711070702270c0231a802a3010c10610718080235ad7e06010b0d0a07011801021e020803010401011e0102180802020602020130e202e97e0721050201f80106030401f902041110050233cd7c071d0401570700349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a3180402540500,395))) else (if page<52 then (0x2eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070030fe03f402010180010133d84159030133d80908484105012eef02b33d43081722070106022003011c01d201f906051d06011c010135aa2020480e140601080103021010570400,391) else (if page<53 then (0x338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0a09021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef03ad02415b0500,490) else (0x23e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da190215111739600900,483)))) else (if page<57 then (if page<55 then (0x5935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c0202080870610400,351) else (if page<56 then (0x33e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070001800101019d31d930203f050132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e0102080802020602670300,375) else (0x34d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020330a30104432eac039d030333b40c024104017131e04020266b0600,381))) else (if page<58 then (0x35d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af09400402319902b0180707042d31080133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff730200,466) else (if page<59 then (0x1a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f0703018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c7c0a00,499) else (0x2be0a0e030601c1030b02080504328101e010030507060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a200406018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708090101870b00,533))))) else (if page<66 then (if page<63 then (if page<61 then (0x2d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010131e801e10f2116020f070301cf0107019f29110804042d31f202b8030e2a060107071f0b0202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e00e020807410101870900,466) else (if page<62 then (0x711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f030431d0281703070717080a01870a00,535) else (0x1e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a051c0f01870800,428))) else (if page<64 then (0x18419d40201018419d3020110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c30070401c0032d03042d32fb01df0305338701d0020501c31c1108040331c401b60a1f120504070402a5030801c107073a01070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f110717011807010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807301201870900,467) else (if page<65 then (0x1d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00,578) else (0x380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c0705041801880a00,440)))) else (if page<69 then (if page<67 then (0x4010102018b020031a502a50e02023330070102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040333ca02090319021503020202070c0401b531cd01fd020903090f0315030202030611100330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120202001890400,502) else (if page<68 then (0x2bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706018b0700,429) else (0x20200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04018d0400,374))) else (if page<70 then (0x200103101010030140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408018f0400,420) else (if page<71 then (0x2a10303152905040402c70904031904061e090102b937040c040301ed1804031904060604140a0102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907140503030309090c0f1d1f080140010310021e030101f00f03060734060201f0030c091f1c060240010310041c0301400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320201001910400,403) else (0x1a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a8180403113001940700,421)))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then (0x1ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090110010232812001c0071107190710090101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e02023808020238010318060201970400,402) else (if page<74 then (0x1e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb071113142801990800,376) else (0x2f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e0204019b0400,419))) else (if page<76 then (0x2021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f019d0700,466) else (if page<77 then (0x1b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e030140041c01a10400,360) else (0x2b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b709300b040301a60700,417)))) else (if page<81 then (if page<79 then (0x32b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010333e0010310010302ba010402ab09020308200202021e0202041c020201f8070315040301ff0302131805025a30a402cb070817020f20090102a809030903211b070102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f01a90700,443) else (if page<80 then (0x1f10608050537060101f00f03021c05025b32b301f1020c050402aa020b0109050301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f08200701030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010503050410080f110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c0401ad0300,407) else (0x1ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a1107070101f103030108092c070201c1030408090c200702210401fb041805041705050a014001030204020232a701fc0102060501350803319802b1010204110f03180201040c014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f0302043801b00700,431))) else (if page<82 then (0x401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11110801328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d01b70600,487) else (if page<83 then (0x101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101ff0301180c14060131cd01fc01020c150609080201fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b052006012501fc030b010c040b1a090101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080131a102a801020903161d080230bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f02001bb0300,478) else (0x1f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208182001c10400,310))))) else (if page<90 then (if page<87 then (if page<85 then (0x10100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c80700,341) else (if page<86 then (0x601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e03012001030408080301041c0401cd0400,317) else (0x2100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806011110050133cc1c04070401040f0c0401d60500080102042002011e0101101002011801021c040801d50400,365))) else (if page<88 then (0x4040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041801df0400,315) else (if page<89 then (0x1e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c030102060801f10400,295) else (0x1c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec029d0200,278)))) else (if page<93 then (if page<91 then (0x1af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca02c70200,278) else (if page<92 then (0x197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed0200,278) else (0x6f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c038d0200,268))) else (if page<94 then (0x5701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017303b10200,217) else (if page<95 then (0x3301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd0200,214) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff0200,256)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6137 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6137, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1685,0x6b241e20e807001e40ae020,72,0x62418301a195720eaa4b7c2f491d6057c5c9c892115323600f8086692002fa0218c31317d21bb628a838210dd217e0be486d10cf0d2a1a5831c0747109419786d9872014c6124c501065d1342267c65c0b0919863324b0496452cbe59e0b6f17f82fe25fa45928b20164e2c988cc9374296635a0a15095a12a0571056c8cca198e19c04750cc8⟩,
⟨1686,0x8c42000ff07c83a01b60be05e02e016e0ae056028013208a,13,0x17c0251a5eb8934146a28fe50707d310b51d385d24b8c9450⟩,
⟨1796,0x36fdb2312508c02000ff07c83c81e20e806d82f81700b7,12,0x28fe5288a1715d92bae5784a27946a2f8a5ee4bd99450⟩,
⟨6137,0x10007f83f41f20e806d830417c0b7,9,0x14be28725eecbe017af2f5c56aca279450⟩,
⟨6138,0x6dfb59224a07f83e41e20e80700364162099,33,0x2d8280637f83c406260c5e5fe486d10cd0d2c0bf4b958704249c4970b0497f12fd223a85928b2028102c9c5930ad927ba4f049ba14b31ad02540a1515c4⟩,
⟨1686,0x23110e84001fe0f907903a01ac0be05e02e016e0ae056028013208a,4,0x1f623a7034b1719⟩,
⟨6139,0x353a1f008003fc1e20ec07401840a204d,5,0x1559187a55685fe0c79⟩,
⟨6140,0x1ac9d3702a011606401c00c0048008,8,0x1b3409746ff87892cbe5fe0bf897e9⟩,
⟨6141,0x19a211884401b00b8050026412005002680c0040008,5,0x34404260f802f317d0⟩,
⟨6140,0x1ac908003fc1fa0f907883a01b00d606082f81780b805b82b01500a004c824011606101c00dc060020,37,0xd9904ba37f83c417d22ffa5fec5fc17e12ff836d899513240e4246d815c89c9205052d48f291d62ae45fe4b08962b2cbe5fe0bf897192f665eecbd797a52f625124b0497e9⟩,
⟨1685,0x35920f107403800ae020,56,0xe26094015183e0101a1e20be80a2a0c4c18903a3884a12be18bc33197fc219a437c86d06962e565eb8bd994492ff4398034a8670199238c4b048cc32cbe5fe0bf897e911d42c945901408164e2c988cc93dd27824dd066414b31ad050a84ad09502b882b646650cc7⟩,
⟨6140,0x4ce23107d036c1900be05e02b81580a80480104060021,13,0x6c024f64a040a912682838005c85a8e9c285425684a806ee⟩,
⟨6142,0xdbf6c8c46010007e83e81f20f107402f01700b7,7,0x575ca26949528d45844bd997bf⟩,
⟨6143,0x34df9d107883201820ba05882280d4037,8,0x5b00bf03ca90bc11d44f749e09374⟩,
⟨2669,0x3593a9d07f03801b60bb058827c0ae021,33,0xe9b14da499c9408b27164c1bb873009771bee25e07189609198639e853d06bb0d542b64a5996f22ff026884a80cbb1d165fc4bf48d68283850a8ae20cca⟩,
⟨2669,0xd64e9bc1fc0f107403801b2057,45,0x126322a249ec8ea06ae14da5070bff97e116402c9c59313c128541bb8be917d007c010208cc8cc812f039e853d06bb0d541a54a5996f22ff0268865d8e8b2fe249709270e6012ee2540ae20ad9199435a0bf48cc7⟩,
⟨2669,0x6b241fc0f107403801b2057,45,0x115124c6475094086af28381890be994032fac29b492e0b20164e2c989e0942a198e18a4be917d007c010208cc8cc81cc025dc73d0a7a0d761aa834a8ad929665bc8bfc09a212a0571065d8e8b2fe25fa46b40cca⟩,
⟨2669,0x35920fe07883a01c0057,44,0x2ff83ec484c8e9c2e325eb8bd9944914da39e87300a7a134432ec4bb8e8b19925824b7917f82fe25fa44750b2028102c9c593119927ba4f049ba0cc81ad02540a1515c4198e1bb835d86aa0d2a2b64a598cca⟩,
⟨402,0x6f5f3a226707c032015008003c81a40c2005,2,0xc90ddd⟩,
⟨402,0x35920f107403801b2057,50,0x8580fca2e28492c7b8019200303a748ea03df0d5e5f4431217d3131225e84cf8e2d2ff433acbf80e312c12330cb6f17f82fe25fa459013dd27824dd04a815c4198e1bb835d86292fa45f401f004080d2a2b646b41199199052cc6650a6d⟩,
⟨2441,0x35920f107403800f2057,44,0x24e8454c84c12000d5e393031217d3140426244bd09a11970330c66496de2ff05fc4bf48b2516402c9c5931374285425684a815c4198e1bb835d86292fa00f80204069515b235a08cc8cc8296633285368192⟩,
⟨402,0x1ac907883a01c0057,27,0x1a58bd717b3289239804c4819214da1bb834a8cc719925fa4b048b25164050205938b2615b24f749e08cc8296650a8ae20cca⟩,
⟨402,0xd6483c41c0057,19,0x267c5848e2d2be237780c909501ad05710bf80e312c12330c56c8cca2dbc5fe0bf897e9⟩,
⟨1685,0x1ac9ce883f81f00f105b01600ae02e,21,0x7d90f38252841b93dd26e83320a5989771ad832d858c8e8b2fe238b4bf80cc32c122b6466517e9⟩,
⟨2009,0x1b2307f03e010007903a81980c2057,5,0xcbd1bf236e46db97f1⟩,
⟨1685,0xd64e7441fc0f807881600ae02e,46,0x4a0941c0f2a1a545928b2727ba4f049ba0cc8296625dcba287dc197456206e50cc92f5232f87430af9032413902608b640fb228085078cce2dbc3314bfc0cbb1ad832d858c8ad91c5a5fc0661960919943a2cbf897e9⟩,
⟨2441,0xd6483f81f00f106c82600ae020,51,0x43588650afc0c4c5f4834a97ba291e57486e507d9109c5c9c6c2865e0c60561c65f0d6c14c63a1865b0a0215f22c646628a0f1c5a330c66496092fe058e0b3c16de2ff023a85901408164e2c9856c9199199052cc665019219d63a2cbf897e9⟩,
⟨2669,0x6b274df9d1cd203f41f20f106e032017409804501840ae020,31,0x3241f0154a027a145ca470017058c5ee874d82fc0f2a42c085e165f2ff05fc4bf488ea164c2b648cc93dd27824dd066414b319940648bf08b86⟩,
⟨3262,0x35939d107f03f41f20f107403781b80db06402d813008a030815c06c020,51,0x22c1d1044103760f80a7f135e284c47f800d851728d43f1800b82c820d65ec0bd40e9c05fa5c4cb7e172b2f785ee8bdf949228fc29b4b088cc92c565fe0bf897e911d42c945901408164e2c9856c919926e83320a598cca2fa625245c3094a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨3271,0xce885002500b605702b015008003f812408203c01c00d8060020,12,0x4bc1f5014a071310600bd03ce081b106e213832f094a⟩,
⟨3262,0x1ac9ce883f81f20f107403781b80db06402d813008a030815c06c020,26,0x411875a0f381f246638a5e1d0c32f85c3094a129a597cb3c17f811d44f749e09374199052cc5858ad919943a2cbf897e9⟩,
⟨3262,0xd64e7441fc0f907883a01bc0dc06d832016c09804501840ae020,40,0x5cc0bf439f96e22f7e1c905121492104a240cb088e891cf419783318a7a12ec25e032b896b1344256865f0cba2cd859e0b7917f811d450205930cc829662c2c56c8cca19763a2cbf897e9⟩,
⟨2669,0x3593a6fce883f41f20f106e032017409804501840ae020,6,0xbe98a6d280452cc6650cc8⟩,
⟨3271,0x334614006402a013c09c04c01fc0c204101c00c0030005,6,0x2ff04f20c605f4c3120152⟩,
⟨2669,0x6b274df9a307e83e41e20e806f03701b60d006402dc13008a03f81840ae020,52,0x14f03860507155a198e5778a260e4e24f624c47e3001705905ee89340e9c05fa5d24b9594922ffc50d4a3f141c14da2e187189609198659e0b7917f82fe25fa44750b25164050205938b2626e83320a5997d216162b646650cbb13b2362c0c91611⟩,
⟨2669,0x35939a307e83e41e20e806f03701b60d006402dc13008a03f81840ae020,39,0x331c93d8fc6003049a074e172b2f9e5ff828b82c60f9251f8a0e17d30f3a500c18017d614da38c4b048cc32cf05fe0bf897e911d42c945901408164e2c9856c9374199052cc66517d2⟩,
⟨3271,0x3757a6fce883f01e20c806082e816208a03f8184082020,16,0x14543810518813d0cc6005c3e48e9b0f2a42f0b2f97f811d44f749e09374⟩,
⟨5173,0x19a311883781b60c805f02ec1500a004500e006001e,6,0x31201521f8c005c74e172b⟩,
⟨6138,0xcd1847023011006f03701b60c805f02f01760a8050026012008703e818409204101c00c004001e,19,0xd78875821309e45c841478441013c5c9c1f00fc62502145c31217d300dc05480388017⟩,
⟨6144,0x334994908c026012005802480e0040016,6,0x14f023907be145cbe897cf⟩,
⟨6145,0xd37e6ef292128054026012004901d00e006002e,7,0x97814a87d40e301e6c17f8e08⟩,
⟨6145,0x3757a6f07e03781b80db06402f81780bb054028013009004501fc0c205802080e0060020,25,0x11e809c84a04c0006242fa66004b940e9d1d325fe842706300cc658acb22965f2cf02bf0b1c17f814bc3a185c30a49⟩,
⟨3271,0x6b274de0fc07883781b80db064026011407f03081600ae020,46,0x53c0b62072809fc3a8808600f8022c109828f088200601f017cf0a2e5f4c179879b141c15283e498011492331c5c3162b2d125bc84750b20164e2c989ba17d215f858e0bfc17f12fd2466466414b316162b646650cbb⟩,
⟨2669,0x35920fe07883a01b209804501840ae020,62,0x12e8b71015e04a8bfd0805051c02c800c0e9d109c0f80be786300cc6145c16307c914925f4c704879d28060c00beb0cc714bc3a185368cbe1b0836006c28cc32c565914b2f96781c5423a85900b27164c4dd07458e672a3056604c481922fa42bf056c8ceb2c705fe0bf897e923323320a598cca⟩,
⟨3262,0x1a6fce883c41900c105d02c4114037,6,0x5150e04147e5ffc9ee93c1⟩,
⟨6142,0x6b273460fd07c83c41d00db06402ec16e08a03f815c06e020,30,0x2be06470c48054894085cd002e49a074e17fe28fc38c4b048cc32c985fe0bf897e911d42c94a040b27164c4dd066414b312b42b64665141c⟩,
⟨6143,0x5000fe07d02080dc060020,5,0x65e163429784ad096b⟩,
⟨2669,0x1ac907f03c41d00d904c02280ae020,28,0x197c500cbff0e862ffe50a84a80d6c14da5f4857e0ad92c7059e0bfc08ea23323320a598cca19d63a2cbf897e92a3056604c48192⟩,
⟨6142,0xd6483c419009804581840ae020,24,0x4081f5022082b70f100f80be905170a1414641640b860d2832e856c919926e83320a598cca1e3c0be4be990df⟩,
⟨671,0x19a208c026012008b02c015c070020,6,0x14f81ff07c01464be802f9⟩,
⟨2441,0xd6483f81e20e806c82600ae020,27,0xb608700dfe0f105f4814f895a12a035b0bff02f914da54604c48ad92c705fe0bf897e911d446649ba0cc8296633280c90ceb⟩,
⟨2669,0xd64e7441e20ba03c81840b0057,20,0x1454381051f87da0fb81e546618cba2dbc5fe0bf897e927ba4f049ba0cc829662c2456c8cca⟩,
⟨6145,0x67441e20c105b02c406c028,5,0x8230eb81e709ba094d⟩,
⟨6146,0x1ac9ce883c416c07903081600ae036,20,0x106e206c42b88300fb41f70c008cc319745b78bfc17f12fd24f749e08cc829662c2456c8cca⟩,
⟨6147,0x1ac908003fc1fa0f407883701b60be05e02ec13e08a,6,0x7e517ba1d345248a43147f⟩,
⟨6148,0x35939bacd183fc1e20dc06d82280f206102c015c06e020,26,0x4bd18030c4818e032f0e4c14c628084d096782dbc5fe0bf897e911d450205938b26199052cc5078b0915b2332853697d2⟩,
⟨6149,0xff06d82f81780bb05b828013e087,3,0x47ac7c2941c⟩,
⟨6150,0x8c01600ae038010007c032005,3,0x115426200d7⟩,
⟨6151,0x669049411c06d82ec1360980100060022005,6,0x185007b01b613c893d85cd⟩,
⟨6152,0x364610007f83f41e40f106f036c1820be05e02ec16e09a,8,0x294250c0be297ba24d049a4a3f941c⟩,
⟨6153,0x1ac9cd2036c17609b04c02400b005701c008003e005,10,0x1f018070a2e601866516382c8a5fe0bf897e9⟩,
⟨6152,0x6b273740ff07e83c41bc0db05d82dc13008a02c015c070020,26,0xa5094302f8a5efc74e00173012189094098082c1250205938b2615f82b64b1c17f82fe25fa48cc8cc829663328a3f97d3⟩,
⟨6154,0x35939ba07f83c41bc0dc06d826011407903081600ae020,30,0x4988e9c2e925f14a508e4e15f23a18c04141c30046010b6f0b2528102c9c507947f14da5f4857e0ad92c705fe0bf897e923323320a598cca⟩,
⟨6155,0x33760a804001e40c205a,2,0x67797d6⟩,
⟨6156,0x35939d107c03c419008002c015c074037,26,0x168076405f02e183900dcf1bba28084ce89a12cbe5b78bfc17f111d44dd066414b3141e38b4bf817e91986582456c8cca⟩,
⟨6157,0x6b274df9d107f83d01e20dc06402ec16409404001e40b0057,27,0x1c848dd02d02f7e1d9017c149229022b8456e8b86198632e8b2f97f82fe25fa44750b2528102c9856c9374199052cc6650a49⟩,
⟨6157,0x35920ff07c03c41b209804501840ae020,39,0x28147048ddd301a5070c01180c23c055f8a8a95723014602c5248a6d1612283c7168cc319743324b0497f026e85f4857e0ad919d658e0bfc17f12fd2466466414b3199436146c20192⟩,
⟨6158,0x19d109403c41900c105d02c4114041,13,0xa2a1c0828fc09e80171d361e54a0190bc11d44f749e09374⟩,
⟨763,0x1ac9d4ee6eb3460ff07e83e41e20de06e036c176098045015c092020,32,0x14830f41f015590a2e528000b82c82f803a6817d86242f745218c0194be2c2258acbfc17f12fd223a8a040b27164c2b648cc8cc829663328a3f97d3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨5254,0x34df9a3094047023011006f03701b60c805f02f01760b605702b01500a004c024010e07d030810407e03801b00c0052020,9,0x81b106e20c0316813d2ff4005cbe90b86⟩,
⟨6159,0x1ac9cd265241e2098030815c092020,12,0x59a0bb8220851707be5f3c4751199199052cc66517d1⟩,
⟨763,0x3593a6fcdd668c1fe0f907883781b80db06402d813008a030815c070020,33,0x1486300218bcbfd0e9d301e198c74302fb2fa658acb1c164511d42c805938b2623324f749e09374301c5f48664165f2ff05fc4bf494b315b23328bf08b86⟩,
⟨5254,0x19bb06402d8150030,3,0xba817f8e08⟩,
⟨763,0xd64e9bf3460ff07c83c41bc0dc06d832016c09804501840ae020,12,0x300225683e482fb290c2b644751374199052cc66517d2⟩,
⟨6138,0xdbf6c8c4cc24a08003fc1f20f207883a01b60be05d82e016e08a,7,0x24c474e174928a0507038209d9⟩,
⟨763,0x1ac907883a01b209804501840ae020,44,0xce00601f017cf0a2e1e74297894a06005f4c17d94862ff42924c0715982a3060346c20d851b1638c4b048cc32cbe23a85929408164e4dd00c909892fa42bf056c8ceb2c705fe0bf897e923323320a598cca⟩,
⟨1327,0xd6483fc1e20d906482280c0057,42,0x946148924d25f0085a978c2f165e406ae15871d0c2be44d095a81c5a543c6b0950b2a30330c66496092fe05b78bfc17f12fd22c80a040b27164c2b649ee93c1199052cc0c90ceb12a050a86b60cca⟩,
⟨6157,0xd37e5d84521e008804001e20ec07403841b80da06403101400900450180060020,12,0x2a6255686ae0bf517e254fc5fc066f170c5f84bb697a5⟩,
⟨3221,0x1ac907883a01b40d904c02280ae020,66,0x5a079d1bba60341f005172fa60548078933c264c005cbc791ba1d385ef8bde97bf292452047430b183018538cabe11e02afc3254acc157219ea32e864c8cc92c5623a85928b2028102c989e09374032425684a80a492838603829789892fa42bf0675963823323320b2f97f82fe25fa4a598ad9285435b017d8cca⟩,
⟨6153,0x359223107d03c41bc0db06402c813008a02c015c070020,25,0x17d302a4602400b943524d03a704750b20164e2c989ba180e2fa42bf0b1c11991990597cbfc17f12fd252cc56c8cca⟩,
⟨763,0xd6483c41d00d904c02280ae020,38,0x90e87042efe6024a3f95a82afe3254a0e180e0a5e2568a1509501ad80becbe90afc199238c4b048cc32c70597cbfc17f12fd22c94a040b2715b2466466414b3199406486758989⟩,
⟨2441,0xd6483c41b209804581840ae020,22,0xbe9029f14da283c71695182ffc330cb0497f015b258e0bfc17f12fd2466466414b31994064867590da⟩,
⟨763,0x6b241e20e806c82600ae020,39,0x8006ed82a31c5a0f80a8c051705b00b148700dfe0f105f4814f895a12a035b04c497d321be0be417d8ceb19865824bf80ad92c70597cbfc17f12fd223a88cc9374199052cc6650192⟩,
⟨1685,0xd64e7441fc0f807881840b0057,21,0xa6f0fb2213866206951c5a330cb0497f02dbc5bc8bfc0d8b03242c2c56c8cca19763a2cbf897e9⟩,
⟨2441,0x1b7ed6484001fc0f907883a01c20da06c03581920c105f02f01700ae05602a014008a,41,0x15572ab44b249db9121296e4a14a0f11b625f44ca0aeb8f091e1e477ca7214d329ae3bf47fb178f2ec45e60bc317b22f625ebcbd714691cb242d474e172b29685610a2c95722fd25824a858e67⟩,
⟨3221,0x36479d108003e41e40e806c03041740ae05602a011407f0308104060020,14,0x41b0a2a109c25ac5188663297451243e497af0f2a42c4bf897d8⟩,
⟨6157,0x37579bacd187841f20e806f036c1b00c105d82c411407f0308104070020,13,0x6400cc61890a5d0fc62f603a70b95978d2f2023a85900b27⟩,
⟨6160,0x6eaf3a20e106e836c16c0ae056024011407f03081780b004101c00d8060020,22,0xa8001810360f7c41b8446109c2fe03318e860d1a550cad30d172d725fe058597e112945f44be98949⟩,
⟨6157,0x1babcdd668c2000f907403841bc0dc06d83601a00c105d82c411407f0308104070020,3,0x4be8c068b20⟩,
⟨6157,0x1b23cd183e41e20e8070836c1b00d006082ec16c0b104501fc0c205e02c010406c020,22,0x72c94be2c22198c32006242b524b88c0698100f9260044a497f111d42c94a04119927ba4f04be90e67⟩,
⟨6160,0xd6483e41e20e8070836c1b00d6064830416209804501fc0c205e02c010406c020,42,0x8e911b625784ce4a74144c25f43fd8498978f2ec4505474e17492f645ec4bd797ae2f665070a24980d164a2c805938b262a1655fc64a97d215f858e0bfc17f123324dd09e093dd281023a8b0497e9⟩,
⟨6160,0x6b241fc0f1074032413008a03081600ae020,41,0x14921cb251f8ac396110cc625ac4ad1810192a2624733869519763a2c6648e312c12330c4750b25164050205938b2627ba4f049ba019205f65f4857e0ad92c705fe0bf897e923323320a598cca⟩,
⟨6161,0xfe04001fe0fd06e03541780bb,3,0x5248ac29481⟩,
⟨6162,0x35939d107f83f01e20e806c035419208a03c81840b0057,43,0x3fd4bb08e9c29a65f08be28bf829445f8473d079d14b0576472707e41b5236d86058af91c9029784ef8aef19663a1866196092dbc5bacbfc17f12fd250205939374199052cca858192141e2c2456c8cca⟩,
⟨6163,0xd6483c41d00d5064826011407903081600ae020,66,0x27905ec300443a03120ff303fe43f8aec95d725ca3c5415c91df29a6535c97d0efd1fec5e3cbb08e9c05fa5c08b9297be2f7a5ef0bdd17bf29245614a409587302433247189609198659e04750b2028102c9817d950b032460405078a6d2fa42bf0b1c17f82fe25fa48cc97d330162c2456c9374199052cc6650cba⟩,
⟨6163,0x6b241e20e8064826011407903081600ae020,18,0x65995a61a2e6028ad415723026602c5848cba19922b649ba0cc8296633280c91810⟩,
⟨6164,0x36fdac910e87201fe0f907883a01b00d5068032418a087,10,0xaf513492bb2575c78a8f1329ae3bf4bf49609⟩,
⟨6139,0x33461f00b004001fe0f107603a01980b604f02000c205c02c015c06c020,9,0x68d2ff62fe032317e10c4825284a497d2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨6139,0x35920f1074032413008a03081600ae020,71,0x1cd8099079b0c4a1890317895a2ff636686830b0a1d0c36d8a0895432b4c345cadc94a025f43f18a3f97fa2af055c8c0a0ff6002e5e94bb117c0216a3a70b9597b12f5e5eb8bd9946028c83980c09981015f833247189609198658e0b2f96b92ff05fc4bf488ea164a2c80a040b2715b246649ee93c126e83320a598cca05f6362ca858192⟩,
⟨6160,0x12808803c41820b6058826011405002080d8040018,23,0x206c41b807c0720084c099008b051c006017f03e02f9e145c3e497d330022524475119927ba4f04be90519⟩,
⟨6163,0x1ac908003e41d00e106d83601a00be05e02ec16e0a0,13,0x12642528569c97d178f282a5ec8bd797ae28385124bf49609⟩,
⟨2441,0x36fdac907f03e41e20e807083601ac0c906082c413008a04001d80c20500208080030016,30,0x48184b10cbc25ac4ad1810302632544c48e8b2c1258acb2f966c2cf05fe0bf897e911d42c945901408164e2c989ee93c126e8542cbe90519⟩,
⟨2441,0x1ac907883a019209804501840ae020,73,0x73609521e6c48306241b3449a03178d061b6c256894a15a62b7260407e312fa28fe5fe8abc157230283fd8bb117c0216a3a70b9597b12f5e5eb8bd9946028c8262473005191972137c6310ce2197033682b297fb2a1632e86648e312c12330cb15965f2cd85fe0bf897e911d42c945901408164e2c9856c93dd27824dd066414b319940bec6c58192⟩,
⟨6139,0xd64e7441e20c805b026011406102b80d804000a,22,0x22083e03020145c5c302c62fa62528c00948615b258acb2f97f82fe25fa4475119926e83320a598cca⟩,
⟨1267,0x35939bacd186781e20c805d82dc13008e04381f40c2057013008003c00a,22,0x5c3079d059a04cc27997d32c8a597cbfc17f12fd223a85900b2715b246649ba0cc829663328be90017⟩,
⟨6160,0x66ec2500c80540104060005,4,0x27a1e6c70417d6⟩,
⟨1267,0x1ac9cd186d833c0f106402ec16e09f04c021c0fa06102b80d804000a,21,0x4f31e621d3c49d8f850c9c2c945939810002e4dd0a5988ea1990597cbfc17f12fd22b64665141c⟩,
⟨1267,0x1ac9cd188c444221d07f03e41e20da06c032013008a030815c06c020,42,0x8dd133a23b44af02c604f30b9a4990ad20e86291a5130498941c2ff658245938b2603246038be9165f2ff05fc4b9597492e3e0bf474e0e592b0855c86648e6728102c9466414b315b23328bf497b4⟩,
⟨1267,0xd64e68c1fc0f907883a01b409804501840ae020,36,0x1cf4523053d066312d626884ad04f32f5e5eb8a310e592b085164ab90cc92c125bc8bfc08ea164a50205930cc82966064817d898916162b646650cbb1d165fc4bf48e67⟩,
⟨6139,0x6b273a20f106402d813008a030815c06c020,12,0x301e0bf85c317d32ff62528a4308ea26e83320a598cca⟩,
⟨3271,0x6b241fc0f107402dc13008a03081600ae020,48,0xc601f24312079d14bc60406638e86002e52387e317bb1d385caca058d811b045ebcbd9981328925824b3c08ea164050205938b2626e8064817d980e1312597c74584f30d2a5f4857e0ad92c705fe0bf897e923323320a598cca⟩,
⟨1267,0x35920fe07883a013008a03081600ae020,34,0xa5f0e5928fc561cb08866312d62568bfd8cc709e6399c34a8e8b199223a8592940803240becc0717d215f858e08cc89891990597cbfc17f12fd252cc56c8cca⟩,
⟨3271,0x674446217809403e01900be05c02dc1640a804502000f205802080e806c030,14,0x3b202d01b9e2e183900ddd1404333872709311d380bf4ba48a0f⟩,
⟨6159,0x35921fc08003fc1fa0e106b03541780bb,4,0x29245614a409587⟩,
⟨6164,0x1ac9ce883fc1f00f106a832016e08a03081600ae036,35,0x37745c309df13bc3a18c0797bf198e2c245078e2d198632e866496092fe05b784750b2528102c9c593137403242924a0e180e1990597cbfc17f12fd252cc56c8cca⟩,
⟨6164,0x1ac9ce883fc1e20e806d032016e08a03081600ae036,23,0x24c474e174928b25140c0a1572199258245929408164e0648a0e180e1990597cbfc17f12fd252cc56c8cca⟩,
⟨6138,0x35920f1074026011406102c015c06c020,38,0x6598d1730106028c058b09141e38b4bfd15a830285fec65d17f01c6258246618b2528102c9c9ba0d8b03246038be90afc2c7046644c48cc82cbe5fe0bf897e929662b6466504f3⟩,
⟨6139,0x35939d107c03c419006102c015c074037,9,0xb09301838b466196092fe05fa456c8cca⟩,
⟨6152,0x6eaf3759a30cf03fc1f80e105f02ec14009804381840820370180080030011,12,0x24e83f0c97284f20c4802783178e862c8a5fe0be98017⟩,
⟨1267,0x1ac907883a013008a03081600ae020,45,0x14be2902561cc0403e00a2e03c400b97bb1d385cacbd797b328c85fecbe9948613b25fe82798a49301c5f4857e0cc92c70597cbfc17f12fd223a85928b2028102c9c56c919926e83320a598cca05f6362c0c90989⟩,
⟨1267,0xd6483c41d009804501840ae020,40,0xf82014109839002640a38045801807c05f3c28b87c914925f4c3ce940306005f58be90b860a3231885cc856509e6262465d0ad92c56597cbfc17f12fd223a88cc9374199052cc6650192⟩,
⟨2441,0xd6488b42000e807083601ac0d00648280114060,8,0x29c855c87fa8d5a1ab03a6cbb1978f⟩,
⟨6138,0x1ac907883a01b00c904501800b0057,50,0x58c897b1d163df878790601ff45d8474e0dca2f1a5e40aeb8d5a291e561c7430af9134238b4a0e144921785ef8bd917481312542c66497f01c62582466196de2ff05fc4bf48b25164050205938b2619902b64a59819212a050a86b60cca⟩,
⟨6152,0x1ac9cd187f41fe0fa07883701b00c804501800ae020,35,0x18902be12e51a3c60406ae85cd002e5e3c9340e9c2f7c5efcb2608ea164050205938b2626e806484a8141c301c5f48664165f2ff05fc4bf494b315b250a86b60cca⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨6152,0x6b241f00f106c032013008a03001600ae020,45,0x17c5301256a0a5115722bb2603ca18148f30105204ac38e8b1d0c2c6458c180c1c5a330c66496092fe050205938b26032425684a80a4928386038be90afc2c704664664165f2ff05fc4bf494b315b250a86b60cca⟩,
⟨6153,0x35921fc0f004001fa0f907883841b00d605e02c4140060,4,0x28163568a471587⟩,
⟨6154,0x6b274db9ba0f004001fe0f907883a01c20dc06c03201700a004c02401140600180080030005,21,0x66f170a2f4861e838901164b94a9f955018f235746a916092c565fe0bf897e92fbe0f8028b97d3⟩,
⟨6152,0xd6483c41d009804501600ae020,56,0x62401ec27900db2578345cc050e8b2ffe2978743180907c0145cbe980f13020005cbc797bb1d385ec8bd797b328926020bfd17d92fa42bf066496092c705914b2f96782ff05fc4bf488ea164a2c80a040b2615b246649ba0cc82966064817d8950285435b02798cca⟩,
⟨6164,0x35939d107f02dc15007903b017808203a01b80c0040016,19,0x1cfc3a884a7104a240c32f07ae14f02c644b5898f1d1659b0b3c16f22ff05fc4bf4895a⟩,
⟨6165,0x1ac90ff07f02000ff07e83c41c20d605f02f01760b7,8,0x29445764a181481291e561cbf49609⟩,
⟨6166,0xd6483c41d00c904c02280ae020,73,0x5e041811c061e807c025434c800c0e9d07c05f3c31207510a2e5f8431c08fc10945f4c3ce865e14161eb87240a5e16302c3c743181530285f4828c85621c5a2924a2490bc2f885ef8bd909892a16330c66496092fe058acb3c17f82fe25fa44750b2028102c9c593119926e83320a59819205f650a84ad09501ad813cc56c8cca09be32dc65c9808⟩,
⟨6167,0xcd10460130090045015c070020,5,0x7000300bf8be797d0⟩,
⟨6168,0x1ac9ce883e01e20c804c01640ae037,29,0x3e0051c145c10017d30f3a377418017d6170c15745d28cba1932597cbfc17f12fd223a88cc9374199052cc4ad0ad919945f8cbef97d9⟩,
⟨6169,0x6f5f3a226706402a00b2057018008003200a,4,0xf3a2e181620556⟩,
⟨1267,0x6b241e20e804c02280ae020,59,0xc4803d84f201b60f8095e0d170a2e6028c0c8e8b2ffe2978be98e863020602400b978f2f763a7017e97b22f5e5ecca2498182fb25f48c0b981630102568a1509501ad813cc66496092c705914b2f96782ff05fc4bf488ea164a2c80a040b2615b246649ba0cc8296633280c902fb⟩,
⟨6152,0xd64e68813009004581600ae020,9,0x54a053e146456c8cca2c705fe0bf897e9⟩,
⟨6153,0x364610007e83c41d00e106e03601920c105e02e016c0a804c0240116078,22,0x82e91df23a43a4c86911b62ec4506cb7e172526545ec4bd797b3297a3964a5d16111e3c4368a858e60⟩,
⟨6154,0xcfe82e816c0ae03f810407e036,4,0x106c28a84270a31⟩,
⟨6153,0x35939fd08003c41d00e106c03581920c105e02e016c0ae054026012008b03f81e00c204101c00d8060020,7,0x6024ac3866330145fc4bf490da⟩,
⟨6166,0xd4ee68c3c019c0a004401e20e106e03601a00c1058826011607f0308104040018,31,0x8301a18c3d101a28a896e884e1462189032f06300bfc13c897d10d211d42c80a040b2621b41f2415183e00a2e5f4c86f91990f105f489ba0b0b⟩,
⟨6169,0x35920f107402600fe06102c015c06c020,57,0x6400c1e198c89595871b0e6058bc797252e565ec8bd9944a30123324b1596782ff05fc44750b25164050205938b2627ba0bec86790bf2fc21a50a8597fe03245f603e48ad9058c1e209ba02f91bee37f871896091986398053697d23010466466414b31994436827997e9⟩,
⟨6170,0x3593a9d110878033810007f83841b80d8068032418a0bc05002601160300100060022008,17,0x34417f00830a698c3d2af0555827912fa21a45824b1597f82fe25fa4be990df⟩,
⟨6169,0x1ac907883a013006102c015c06c020,67,0x20d851514390c5a18ecab9066329c8561cc0d105d0c1e3a4c86a97622f805bf0b92972b2f625ebcbd717b328c05190745981919925824bf888ea164a2c80a040b27164c4f7417d8f1e2fc21a50a8597fe03245f603e48ad91cc029b486d17e905460f8028b82c605f25f4c86f87882fa460208cc84f326e83320a598cca⟩,
⟨6171,0x19d1cbb05002500f106082c411607f030810406e020,13,0x80d145420941ff865710b62c2c47510da0f104dd01f01199⟩,
⟨6169,0xd6483c41d009803081600ae020,61,0x1587303418bc82e860f1d265d8886516fc2e4a5ec4bd797ae2f665180a320e8b30362764c0c82a307c0145c73002c614da1e20be9180819925824b2f96782ff05fc4bf488ea164a2c80a040b27164c2b648cc82fb1e3c436817c97d321be362cbf0869426e83320a598cca2a165ff82798192⟩,
⟨6153,0x1ac907883a013007f030815c06c020,58,0x320060f0cc644acac38d87302c5e3cb92972b2f645ecca251809199258acb3c17f82fe223a85928b2028102c9c593119927ba0bec86790bf2fc21a50a8597fe0324398065c17e91bee142878f0e312c12330cbec07c90f105f4828c8565303232e82799374199052cc56c8cca⟩,
⟨6166,0x1ac9d4e84001fe0f907883a01c20d806802e0162098048022c03000f,10,0x61e8c2e07124354bb8172b2f5c5ecca3210df⟩,
⟨6153,0x6b241e20e804c01840ae020,41,0x180930363a2cc0b021505461e201f017d21cc0145c28c8c6219701594c0c950b2fc25ff834a0cba2c56597cb3c17f82fe25fa44750b2515b250208cc9374199052cc665019205f65f4c86f84f3⟩,
⟨6152,0x6b241e20e804c01600ae020,54,0xa72157220ba35606ad0e932f1e5d88b7e17b22f625ecca248e601bb607ec15183e02a16145c16c02c521c037f83c417d230103324b0496382cbe5fe0bf897e911d42c8056c940823324dd066414b303240bec78f02f92fa6437c2798950285435b0c048cca⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨6152,0x6b273440f107402600ae020,38,0xb9284882f6608aca24828d0aba0f8028c97d019743264b0496382ff05fc4bf48b2028102c988cc8cc829660bec17c97e32fbe3ad878f04f3285425684a80d6c30122b646651808⟩,
⟨6166,0x1ac90f007202000f107403841b00d60648280110060,6,0xa72157220ba35606ad150b⟩,
⟨763,0x35920f107402600ae020,48,0x5b06058749978f2ec45bf0bd917b12f6651247300ddb03f60a8c1f00517058843806ff07882fa46020a1509501ad86024be990df05f23c7827982fb19925824b2f97f82fe25fa44750b2015b250208cc9374199052cc6650192⟩,
⟨1267,0xdd5e688494231074036c1b00d006482f81780b805702b014009904802280c2020,26,0x93397630b9a51f8830030a1d0c3e2403d91dc092c065081785e6216a424884a97192c8a5fe01f000181e223a74be797d0⟩,
⟨6152,0xd9183f00f207203201840b0041,2,0x5778b09⟩,
⟨1267,0x35939a207883a019208a03081600ae020,41,0xe601dee6020a468db62e2a57488178ffa1f124180bdf97b32ec813cc7d68f111d3a5f3cbe80cc319925824bf897e9164a2c80a040b27164c2b648cc93dd27823320a598cca2a16493417d8192⟩,
⟨6153,0xd64e7441f00f1074032413208a03081600ae036,32,0x25f456a068b957219666048c0a97c52f7e5e4084c980214da2c2434a8e2d19863324b0497f02fd22c80a040b27164c332056c94b31994542c9268192⟩,
⟨6162,0x46210007c83a01b00d0064828013208a,7,0x3e2481790601f663c4474e1719⟩,
⟨3221,0x35920f1074032411406102c015c06c020,31,0x603464a8cbb1d165190a2494592f666048c048cc92c125fc4bf488ea164a2c8056c940827ba4f049ba0cc829663328a85924d05f60648be904f3⟩,
⟨1267,0x35920f807883a019208a03081600ae020,42,0x74e17bf1f5a5248c020e4c2902561c501180b14da25e84d08b090d2a38b46618cba19925824bf816de2ff05fc4bf48b25164050205931374199052cca85924d05f60648be904f312b4325456c8cca⟩,
⟨1267,0x1ac907883a019208a03081600ae020,25,0x17ff1d163a18a3214ba2f6660482798c952cf05fe0bf897e911d42c945900ad928103320a598cca2a16493417d8192⟩,
⟨1267,0xd6483c41d00c904501840ae020,32,0x1c262c18aad0e4c1d0c517ca3114ba2f665e9cc090e6019c432e066d04f3249a542cb7597f82fe25fa45928b2015b2502066414b319940bec6c58192⟩,
⟨3221,0x37579a212508c41c20db06402f81780bb054027012006101b00c0040005,25,0x760051c5070106926818ca1734a3f031206143a185c300d800f617f81f0019402b017a4be80ad92c565914bfc02fd⟩,
⟨3221,0x1ac911883e01e20db064027011406102c015c06c020,32,0x198e5070c0117d2192a597cb6f17f82fe223a85928b27164c46649ba0192161238b4bf817e91986582456c80171d38292485a93dd27823320a598cca⟩,
⟨3271,0x6b244620f106c832013208a03081600ae020,36,0xbd817a431317d22ff6325452492271f8c42d474e17252e5659e0bfc17f111d42c805938b2627ba4f0466414b324ae36145848e2d24ba0648bf817e91986582456c8cca⟩,
⟨2009,0x6b244cc0fe07c01980c2057,14,0x66207d91d165b78bfc17f1161238b4bf817e91986582456c8cca⟩,
⟨6146,0x6b243fc1fc07e83e01e20de06e036c0c2057,20,0x29405764ad587d91b94575ca4797e91c6258246619408164e2c986640ad9296633286c58192⟩,
⟨2526,0x35920f106c832013208a03081600ae020,44,0x294251fc3ec87961c9c36a03f88b8615f2277cc040b0f13bc3a18c0117c52f7e331c5848a0f1c5a36106c2925d24ae330c65d16092fe05b78bfc17f12fd250205938ad927ba4f049ba0cc8296633286c58192⟩,
⟨3221,0x6b244620f8078832013208a03081600ae020,41,0x5ec0c4c1798c0195872fa425e84bb97fb192a55c852491d6216a424884e1095199259e0bfc17f111d42c945901408164e2c989ee93c1199052cc0c909de161238b4bf817e91986582456c8cca⟩,
⟨3271,0xd6487f01e208003c819c0b0057,17,0x148f2b0e57485778dca1b50330c66497e92c1250205930cc815b252cc6650192⟩,
⟨6139,0x1ac90ff07f03880ff07e83e01e20c804c821c0c2057,18,0xc0115a82ae43eb0a6814b6291e561c6648b25164050205930cc815b252cc6650192⟩,
⟨6147,0x1ac90ff03fc1f80f103c81840b0057,28,0x1cf4528852c15d91c9c36a46db0af91c9029784ef98081d0c330cb0496de2dd65fe0bf897e928102c9c66414b3141e2c2456c8cca⟩,
⟨3221,0x35920f8078832013208a03081600ae020,41,0x11e2292440a0a408e9521645c50b7b8e991d2e5fecac398030fb2331cbe297bf2eb432545848e2d19863324b0497f02fd22c945901408164c2b648cc93dd27824dd066414b31994362c0c909de⟩,
⟨6139,0x1ac90fe03f41f20e106d83581820bb,3,0x51f8a5f1587⟩,
⟨6145,0x6b273a223107c83d01e20e8070836c1b00c806082ec1620a404c821c0fe07d030810404001f,28,0x2638533ca26140b2a7e24acc0998010f9218c0bff96782ff05fc4bf488ea164e2c987d8171916405eb8bab17af28c450205928a5e⟩,
⟨6145,0xd6488c41f20f107403841b00d606403041620990450184082020,49,0x12fa28184a50a50126228fe3a2cc0086242fa4065074317fb1f8c5054be018102f5c55c800b91db23b8518872c8fb0216a3a70849109c212a5cacb8c96452cbe5fe0bf897e911d42c945938b2623324f749e093741cce426c5901408⟩,
⟨6148,0x66883f011c08003e41d00e106d83601780b805702b014009904802280fa061,12,0x2160489cb8a01941f5c006074e97cf2fa042408f11462⟩,
⟨2526,0xd6483c41d008a03081600ae020,54,0x5fc153f2fc260344a5180e2fa460105740d9a162032ecbff8b0a1b9439307458e86284c5188a3214492974497ca2c97b32f5a600464a89de19925824b22965f2cf05bacbfc17f12fd223a85928b2028102c9856c919927ba4f0466414b31994064817d84f3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1267,0x6b241e20e804501840ae020,40,0x2fa42528c0217ff1d163a18a32144929745164bd99801170c39805cc8cb819d627782798cc92c125914b3c17f82fe25fa44750b25164050205930ad923324f749e08cc8296633280c902fb⟩,
⟨2526,0x6b241e20e806482280ae020,48,0x25ca21787458a0b2f9e5ffc58c0e9d1d0c38b07d69587257851246ad8d581ab45eccbc80cb921325fe8926950b19863324b0497f02cf05fe0bf897e911d42c94590140826e83320a59819205f650a84ad09501ad813cc56c8cca⟩,
⟨3254,0x359226707f01e40b0057,7,0x2c6465b0e8b2fe25fa456c8cca⟩,
⟨6138,0x1ac911883fc1fa0f107083581820be05e02e016e0b10500264114060,23,0x5030a500d5c2f825e30a448f80252a49a0a3f157223c850707c190b51d385d24b8c960928104f749e09587⟩,
⟨4247,0x1ac907883a013208a03c81800b0057,43,0x425c84c0fa62e8a3a6cb8c144e216242f0aeb9815291e5f14bdf97fa196c561c7430af9199238c4b048cc32dbc5fe0bf897e9164a2c80a040b27164c2b649ee93c1199052cc0c9142a134225406b60cca⟩,
⟨4248,0x1ac912508c41fa0f1070836c1ac0b104c82280f20760300178040016,30,0x313049c250217344b5926830283a2ca3f17fa2c985fe0bf897e911d42c945900b27164c2b649ba09501492507085a93dd278252cca150d6c⟩,
⟨4248,0x3593a6e11883e01e20d8064026411406002f015c040016,47,0x18988f586381d1619786ee97ff14bc277c58c0e86213055c88eb141c1f06424885a8e9c199259e0b6f17f82fe223a85928b20164e2c989ee93c126e83320a5981922854256856c89a11c5a5fc0bf48cc32c1225406b60cca⟩,
⟨6145,0x1ac90fe07802000fd07883841b00d605e02c4140060,9,0x15722b0a56a4a4895b2281635746ad1587⟩,
⟨2526,0x6b241f00f107402280ae020,62,0xa9f8d5b17f04b940a806260eaa005c5c2863810941df43cf8e8b0cbc37743d717ff14bc277c58c0b0f1d0c6004bdf979021305f785c30ba5196e137c67590971c5a330c65d0cc92c125fc0b3c16de2ff05fc4bf488ea164050205931374199052cc0c902fb285425684a80d6c09e62b6466509de⟩,
⟨1267,0x35920f107402280ae020,37,0xe862ffe600474597bb0d2c5ebcbd717b32892426c92e89de285425406b604f319925824b3c17f82fe25fa44750b25164050205938b2615b24f749e08cc8296633280c902fb⟩,
⟨1686,0x35939d00cf03f41f00f106c832813409904701840ae03f,23,0x6008be097ba24d649a8ad58e8b0c8018988958d8524ae5fc4bf48b20164e3320a598ad91994561c0c90cc9⟩,
⟨2012,0x6b2433c0fe07c03c413208b030815c07e03c,37,0x83621981e7851506260fb828c442706300fb225dc7458cba2cf05b78bfc17f111d42c809ee9374199052cc6c58192141e2c2456c8cca14da32e071697f02fd2330cb0490da⟩,
⟨2526,0x1b23d3702a011608003c81c80cc058,3,0x1f686ff8789⟩,
⟨4248,0x19a211884401b00b8050026412006102680c0040008,4,0x2ffa11181f017d0⟩,
⟨5302,0x6b243f80ff07e83c411608003c81600ae04c,15,0x5f845fc09de296c331c66197e928104dd066414b31994561c0c90cc9⟩,
⟨6148,0x359223107f83f41e20d806a832413208b03c81840ae020,41,0x9de1b945f84aeb8bf829ae47208e117be2f7852d884c02b9205056148eb0e312c12330cb1597f82fe25fa44750b25164046649ba0cc829662c2456c8cca2fa429b465c10da2e32561c0c90cc9⟩,
⟨6148,0x1ac911883fc1fa0f106c032413208b03c81840ae020,19,0x5e3093592fa2b5656a0ab918042a162c8056c9408199052cc66510cf21ba561c0c90cc9⟩,
⟨1686,0x359223107e83e01e209904581840ae020,53,0x17ba292449a8ad595a82ae447588f110281d2a601034b158719922c94a040b2623324dd00c910cf1e3c42fc86e97192df81f7032f0a0f161223a8b3c17f82fe217f827797250af45f485368cb81c5a5fc0bf48cc32c1243685900cc829662b64665172b⟩,
⟨1686,0x1ac911883e01e209904581840ae020,23,0x182c6598e860d2c13bcb9297f116403320a59857a16122b6466517d214da32e071697f02fd2330cb0490da⟩,
⟨2012,0x1ac90ff07f01f00f106c82640c2057,19,0x60086c292572b0e600c3ec8cc716122b646650d8b197038b4bf817e9198658240c90cc9⟩,
⟨6148,0x6f5f53b9d007f83841be0d805c028013208b04001840b005002680c0040011,14,0x15c82150bc60e043010626187a1a3497295561a3c58acb5c97d2⟩,
⟨1686,0xd6483e01e209904581840ae020,48,0x2b0a5244ab9140b30044be8c0207dc296c561c63817e1300627783ec8cc72f8a5efcbc8069607c05f40be90a6d161232e07168cc319925824bf817f82fe25fa44750b25164050205930ad923324dd066414b3199443686c58192⟩,
⟨2526,0x1b7ed6489284620fd07c83c41d00e106b02c413208b,51,0x4d20840920c20da3aa48e091b6205057a886a91e523ac39b0ab915a925f4575cbc793312f685044a058e7a291e5ec8bd897af2f5c52f4a490e592974561cb0897e92c122c945901408164c2b648cc937429663c7886d0e6724ba5c64b959713⟩,
⟨3184,0xdbf6c8f53627e0cc03e41e20dc06c03541a00ca06483041700a004c823809c04c,15,0x555c89b15d72102535c5e911c124865dc0bd797ae20505610a5a11d6⟩,
⟨3271,0x4001fc0fc07083781b80db06c034014008b,7,0x437893517b42f164be886790dd⟩,
⟨4620,0xd6481fc0bc057010007c022007,10,0x1b201d603cc190056c8cca2c985fe0bf897e9⟩,
⟨5302,0x1ac9ce808c41e209c04c822c0fe07d03081600ae020,44,0x2fc230f44a292dd22564330313120c08901a34001060b07c006502f317d02fa45914b5c8b2516402c9c8cc93dd278252cc86790da217e497434b01922e562c2865d97ff11d43320b3c17f82fe25fa456c8cca⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5302,0xd6488c41f80f104e026411607f03081600ae020,51,0x77010302be054600081a183e003281798be807130c4820348660a2a301428c442706300cc61f243c417d8296c58acb22965f164a2c808cc93dd26e852cc86d02f921be497434b01922e562978bff8e8611d43320b3c17f82fe25fa456c8cca⟩,
⟨6146,0x6b243380e106b02f013a08b,2,0x86912bc⟩,
⟨4620,0x6b273a023107e03c413208b03f81840ae020,61,0x755145421503e48c3d145e29ac33197e13014251496e912b2198207031303432418075400103e003281798be817d22c565914b790b2516402c9c8cc93dd2782433c86d10bf24ba1a58b958b0a19765ffc74308ea2cf05fe0bf897e918c432e4a5b18022e4a06485930cc815b252cc6650cc9⟩,
⟨4620,0x359223107e03c413208b03f81840ae020,51,0x754001034307c006502f317d00c4820348660a2a301428c442706300cc61f243c417d824183188a5b17ff2c565914b3c17f811d42c94590119927ba4dd086d10df24ba1a58b958a5e1d0c5fc4bf498022e4a06485930cc815b252cc6650cc9⟩,
⟨3184,0xd64e7404622210f007381fe0f106e026411607d03081600ae020,46,0x5c28c70187a55e061712fa088c11202208c790d1a182c1f006460bcc5f4031317d21c62582466197ca2d725fe0bf897e9164a2c80a041199296642fc86e97df1d6c3c7892e86962e322c2856c8cca21aa33200c9172b⟩,
⟨5302,0x1b50d91ea773442310e603c41c20dc06c02e0140099048022c0fa06102080c0052020,21,0xdb41b4c2c18aa40e1317d654fc5fc10980546182c1f005e62fa058acb7597f82fe242f886e8b0a⟩,
⟨3184,0xd6488c44421fe0fd078039c0fc078837013208b03081600ae020,60,0x20500ae48ee025d128836f0756142e28a01c4c41b080d145418b431d862f0c4852d833197e11bee1f248700dfe0f105f606380e312c12330cb2f97f811d42c945900b2715b246649ee93742966332878f10da21be497434b17192e925cdc74310d51d164830bf897e919900648b95976b⟩,
⟨5302,0x1ac907083741ac0cd,3,0x55c8aa09543⟩,
⟨6147,0x19d00e705801fe0f1070834019809e048022c10006102e01600ae020,13,0xbd2185c1118224068d07c01918be806262fa45f7c75b0f1e⟩,
⟨4248,0x334423108803601700a004c82400c204d01800a404000a,4,0x51c0f8084c17d0⟩,
⟨3184,0x6b244622210ff07e83c01ce07e03c413208b03081600ae020,42,0x61e8c2e17f81a34323062421302fe0bf090e00f10600ca5b0d811a2e31c0664962b2d725fe04750b25164046649ba14b305f2437c92e869616143a1856c8cca21aa3a2c90617f12fd233200c9172b⟩,
⟨719,0xd64e7404620f104f026411607d030815c0a0020,44,0x51c1d6c1a18215108207540eb0a2a00040f80316863b03281798be802cf0c4c5f48b1596452ff05fc4bf488ea164a2c808cc93dd27824dd086d02f924ba1a5858518022e4a06485930cc815b252cc6650cc9⟩,
⟨6147,0x6d43647a9d11087802000ff07e03e41e40e106e03401920a004c81840b8041,10,0x6d314d716044704921958423ac55e097d125d⟩,
⟨719,0x6b244620f107401840ae020,73,0xe7a1a1050f84160836101a28a8316863b0c5e189084c0bf8296c361cc01950b0cc62e18bf087c921c01e20bec02cf1bee34186310b9919b431c0be017b42ee05ebcbd710d528c05190745920c16143a184ef172b199238c4b048cc32c565fe0bf897e911d42c945900ad9281046649ee9374199052cc66510da05f2437c6c5925d0d2c13cc0c902fb⟩,
⟨3184,0xce804401e20d006082f014009e045814009e0300100070030008,5,0x21507020ea031317d2⟩,
⟨719,0x35920f107401840ae020,85,0x81e106c206cbec0c70129828a83058c6514800ae45830a5820c030f49710e1329a244d86638beb17c654fcaa18bf815d05f846cd094516202978bff8b0b29fc37287430e4c1d165098abf94ba28be5178a3114642892497ca2c97b32f5a5dd4bb797642eb40b3c92e869619925824be5162b2cf05bacbfc17f12fd223a85928b2028102c9856c93dd27823320a598cca032415e817d90da217c42fc86e84f3⟩,
⟨3184,0x1ac913388c41fc0f104c81e40ae020,29,0x5e62fa417f8c0a065e0cae32dc26f8ceb12d62c6465b0e8b2cf05fe0bf897e911d42c945901374199052cca15095a15b233284d08950⟩,
⟨4248,0xd6484001fe0fd07883841b80db05f02f016e08b,12,0x291e5ee8ae9126a289c56ac86e15a82fd2582486790dd⟩,
⟨2526,0x6b244620fd07883a00ae020,41,0xd542378419c4e4902823c856148eb12572ae442606380e2d13bc561c66497f02fd238c4b048cc3164a2c80a040b27164c2b649e09374199052cc0c902fb09e62540a150d6c059e3328b8c96fc⟩,
⟨3184,0x6b241c20d904c81f40ae037,14,0x58c099e1c5a49746758cc32c125fc056c8cca2dbc5fe0bf897e9⟩,
⟨4540,0x6b241f80b7054027811607902080dc060020,14,0x31306380f1019783d70b18161e59e0bfc095a14bc3a18bf897e9⟩,
⟨4620,0x4421980c404001fe0f907903c41d00e106e03601700b10500264116060,7,0x4758814157820ce35746a91460⟩,
⟨2526,0x359223107883a00ae020,59,0x3ac8aab14c91ab63a54833902829c84758ab91439241850b8bb117c02f685d6cbd897af2f5c5180a248e60237831c074597ff1d0c277886616fc2e565c6466496092cf05fe0bf897e911d42c945901408164e2b648cc9374199052cc0c902fb1e3c43682798950285435b01678cca⟩,
⟨4620,0x1ac90fe07801fa0f104c822c0c0057,24,0x196c38b484c125d24ae33acc00958719863324b0497f02fd22c80a040b27164c332056c94b3032450a86b60cca⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨719,0x1ac907883a00ae020,45,0x150b1b9e356c3c492e50f5c46f04ef8b18161e38b4a248e8b18e05ffc743120c2f7e5eccbc809de12b450a84a80d6c059e13cc17d8cc32c125fc0b3c16de2ff05fc4bf488ea16402b64a041374199052cc6650192⟩,
⟨763,0x6b244620e106b02f81780a004f8274134087,8,0x2ae4476897111b21f865c94b9592bc⟩,
⟨1267,0x35920f107402600c2057,51,0x4b8897d0e2c2f200beca8c150b1cc0604093a180b2804006074e86252fa60f7c95e05170a3013c46618cba19925824bf8165f2ff05fc4bf488ea164a2c80a040b27164c4dd00c906ee0d7617e029a062907c0102056c82cf23323320a598cca⟩,
⟨2526,0x1ac9cdd08c41c20d605f02f01760a00480184082021,11,0xbec93a06af0c485f4c31497d007c0102074e06ee⟩,
⟨4620,0x359223107883a00c2057,34,0xc09124d2a163980c08180b13bc005c85a8e9c19743324b2f97f82fe25fa44750b2028102c9c593119927ba4f049ba0cc803241bb835d82cf29662b6466504f3⟩,
⟨1685,0x35939a30ff07f03c00f8078826410006102e01600ae01e,28,0x25f4502c97295b22b0e1890a408a6d1966602c3ee06951c5a330c65d0cc92c125fc0bf48b2015b250209ba0cc8296633280c917d2⟩,
⟨1267,0x1ac907883a00c2057,46,0xaad0e132a162c18a430e4c1d0c5124369945f28c452e892e8e670d2a5f14bdf97b32f4e5e4090604f32fa00f8031484080dae1b6cb0496eb2ff05fc4bf488ea164a5020593119926e833200c906bb059e52cc56c8cca⟩,
⟨1327,0xd64e7441f00f107403640ae03a,18,0x2978cb6301833ac37706bb059e52cc56c89501ad813cc6650e2d2fe05fa46619609⟩,
⟨1685,0x1ac9cdd08c41c20d605f02f01760a004c0240082021,9,0x2fb24e8189031506bd2fa63a7037706bf⟩,
⟨1747,0x1ac9cdd84001e20e8070835816e0a8050022810006002080dc060005,15,0x5ec84c494492a303980a8587ae30201e6c70416092cbe5fe0bf897e9⟩,
⟨1747,0x1ac913388c42000f107403841ac0be05e02e015c0ac05402801200800300104060021,21,0xfc32b524a2436017fc244e55c88f20f831f541a543698017216a3a70b92972b2e321bb84a8142a⟩,
⟨1327,0x6b273a20f807883a01b2057,26,0x3f88768147e26742978ceb2dbc5fe0bf893dd27824dd066406bb059e52cc56c89501ad813cc6650e2d2fe05fa46619609⟩,
⟨1327,0x35920f807883a0130057,48,0xc483530a85862a0d7a6060be9899e14163a18c00852f134238b466196092fe05b78bfc17f12fd21a944a817902f7e1b4c6b604f30d7606489ba13c127ba2c98593940816402c944750cc90d7e2b643791199199052cc66502cf⟩,
⟨2012,0x11683781b60be05d828013e08a,3,0x3f1874d972a⟩,
⟨3251,0x35920f1074027c130057,71,0x36683e9028805280b483ce8300170a5f8461e955018f2311c5b08d5c14f4569c73d12670fb84b8894096892de41aa8bc817d912f033ac4d10e8b0e0851647188cc312a05070c07151828925824bd986d30d764dd09e093dd164c2c9c5900b2511d43324a0401920a5e1bc88cc86ee059e3320b2f97f82fe25fa4a598ad9285435b02798cca⟩,
⟨4620,0x337409e04c0240082021,4,0xc541890be986bf⟩,
⟨1327,0x1ac907883a0130057,41,0x2d80f360bfcbeb120c196654604bc14490e08516429797f12fd238c4b048cc312a050a8bd986d31ad813cc35d82cf03244dd09e093dd23322c98593940816402c94a5988ea19902b646650cc9⟩,
⟨1796,0x1ac90f007202000f107403841b00d606482e014009f04c8258114060,7,0x5c5c74d11e41e223540c0b150b⟩,
⟨1796,0x6b243c01c808003e01e20e807083601ac0bc05c02dc1620ae05602a014009f04c82400d20600240104050021,10,0x8a992740d825f486ee8796170c1c1090006ee⟩,
⟨1796,0x1ac907c03c41d0057,53,0x150b1ab4373c95e079d0d801b0838207f1161e28285059801174a33ac4d090971c5a330c65d16092fe05fc4bf486ee0d4a2540a1517642f205efc3698d6c09e61aec167819226e84f049ee9199164c2c9ca040b20164a52cc4750cc815b23328664852f⟩,
⟨719,0xd6483c41d0057,29,0x144924ba1c1029797b30da650a86b604f30d760b3c66497e92c1223a85928b2028102c9c5930ad923324f749e09374199052cc6650192⟩,
⟨1267,0x35920f104c01840ae020,45,0xb20ec80f8000b97d20a2e1428c0b84552ffc124c2708dba2fa627b06670dc3147e602c5848cb815fe32e8b1c165f2dbc5fe0bf888ea23324dd066414b31bbc283c71695f1059e38c4bf817e91986582456c8cca⟩,
⟨1327,0x1ac907882000c0057,37,0x17bb2f1852f46ad0e4c19d627b06670b20281052cca05140e1990561c74309df1bbc283c56c96de2ff05fc40c90cc9134225406b60cca1c5a57c41678e312fe05fa46619609⟩,
⟨1747,0x22907482b01500a5,2,0x993133b⟩,
⟨1796,0x35920f106c82600ae020,60,0x5b037f83ca94032160507098c06d3243a5df0a9002fd2fa45ef4bde17ba2f7e1464a5e845a1c98124c4fe0ceb2c7023a85929408164c4f749e093742966503866415871d0c277c6ef0a0f15b25b78bfc17f103243324a1509a112a035b02798cca1c5a57c41678e312fe05fa46619609⟩,
⟨1267,0x1ac907882600ae020,40,0x2ae45614ad594912b645eecbc60d5a0e083a2c58c852f09e62c80a040b2629665028a070cc82b0e3a184ef8dde141e38b4af882cf1c625fc0661960915b23328b6f17f82fe25fa40c90cc9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1267,0xd6483c4130057,42,0x4ef17bf14da52f4c0586d71c9814bc4f606f20d7613cc65d0b2028102c9c593119926e852cca070cc82b0e3a184ef8dde141e38b4af882cf1c625fc0661960915b23328b6f17f82fe25fa40c90cc9⟩,
⟨1686,0x1ac907881840ae020,19,0x36e86e18c9519702bfc34b0cba15b233286ef0e2d2be20b3c71897f02fd2330cb0484f3⟩,
⟨1796,0x1ac907f83f41e20ee070836c1ac0c105f02f01700b70588280132060,8,0x2f8a5280bfd15ab2b504260a041587⟩,
⟨1267,0xd6483c40c0057,44,0x2f765e30a5e8d5a2b0a495cab907041d162c64a15052f1ad82c945901408164e2c98a59940a281e503866415871d0c277c6ef0a0f1c5a57c41678e312fe0330cb048ad919945b78bfc17f12fd2064866484f3⟩,
⟨402,0x6b241e2057,42,0x70497d2170c5f4017083e016c436e820406d2199c370c17c0857106028fc34b0b0919702bfc2798e2d2be23778167819226e846646640cba2fe038c4b048cc315b252cc66516892dbc5fe0bf897e9⟩,
⟨719,0x6b241c009803c81840ae020,59,0x233834885ec0c8c13c8312117922f84bb48531189170c1d907048f1e2fa40f8028505190a2e1168be98493087a382051f94c80ff0526050109fe12ee26844cf896f12f432e0b1c16782d725b44b6f17f82fe22c2070f81922fd238c4b048cc312b4254056c942c28545710a598cca⟩,
⟨1267,0xd6484041d00e004c01840ae020,59,0x3a8c7fa0b8626884d5040287512fa40f8028c851717321594675944d2fa61a2c6de08a511a038604c60df7145e25d84d10cbb1d0c25e074588b40f6e21144100431298c531c32e0b24282832e8a5996f22ff05fc45840ad91c3e0648718960919862540a1515c41994398016797e9⟩,
⟨1327,0xd6483f81d00e003081600ae020,21,0x8d00d2225d865d86701d165ae4b7917f82fe22c2056c8e1f03245fa4718960919862540ae20cca⟩,
⟨1686,0x37af9d1cd188c41d00c105c02a014809e04e02600f407102080c8062018,11,0x166427905860c485f4c3a888c111681edc4228820⟩,
⟨1686,0x1ac907e83a01c00d9054028413009104501840ae020,57,0x5ec09e41890be981520d2c24188db132a1cf403c8a489492002e5eec74e157c23c05ebcbd995172ae4513cbfc9611199259e05840e1f032438c4b048cc312b450b02798b2316442b64a28052f19d63980167942a22ce45f08bc94b30cf22540ae20cca2c705fe0bf897e9⟩,
⟨1796,0x1ac9ce8e68c15009e04e02600c205701b80c4040018,22,0x2cc857c0c8c13c831217d30f361d443db884510402b64665164c2ff05fc470f81922fd238c4b048cc3⟩,
⟨2526,0x6b2734624a07e038015009e0388184060020,22,0x37e07ec0e301e6c704074710941890331862f0cba597cb3c17f82fe25fa4584142a12b42540ae20ad9⟩,
⟨1686,0xd6483a01c00d9054028413009104501840ae020,32,0x2f9e179c00c17d30930131c079079b0e081edc4ef06960cf258e070f81921c625824661895a12a0571056c8ceb22ce5fe0bf897e922f845e4a598cca⟩,
⟨1686,0x6b241d00e006c82a014209804881840ae020,27,0x13c82fc82c60c705f4c3c4060f21be0be434b117922f8459c56c94b32cf05fe0bf88e1f03245fa4718960919862540ae20cca⟩,
⟨2669,0x4620e805c02901300900388104062018,5,0x5172fa60f804608431⟩,
⟨2669,0xd6483f41d00e006c82a014209804501840ae020,58,0xa4f8e181a3c225c348844a07c0145cbe9815214da4ca870980f22922005cbdd97c01d3855f0bd797ae2f66545cab9144f2ff2584466496382d725b44bfc17f11610387c0c90e312c12330c4ad0950285813cc5918b2215b252cca28052f19d6398016797e9285457106650696⟩,
⟨3221,0x35939d1054026012006102b80dc062020,20,0xa2e03c8be980170f360f8045e07b708622b6466516382ff05fc470f81922fd238c4b048cc3⟩,
⟨3251,0x6f5f34809c04c02400fa06102b80dc040005,7,0x2881f004f20a2e03c8b1c1645⟩,
⟨3272,0x6b273740a104e026012008a03e81840b005701b808003c016,15,0x126028b85d12f9e006065997d3296658e0bfc17f12fd2256856c8cca⟩,
⟨2669,0x6b241d00e006c82a014209804501840ae020,39,0x1bf03f607180f36382066412a30e8e212826e89de0cc618bc32e8c951d0c29b4be918172c70597cb3c17f82fe22c2070f81922fd238c4b048cc3285425684a815c415b233286758696⟩,
⟨1686,0x35920e807003641500a104c01840ae020,33,0x51707c00b1822507880d225f4832317d3053e183c86a10df05f229b434b0ceb2c705ae4bfc17f11610387c0c917e91c625824661895a12a0571056c8cca⟩,
⟨2669,0x66eb34614004f027013008002080dc060018,4,0xbd813c831217d3⟩,
⟨4247,0x6b273a20e8070036017c0a804f027013009104501840ae020,51,0x50e070c12c810ee31b07b58f0c0fd85f84c08079b1c105f5853697f913bc19c038200f2002e3a7033c8cc9296658e0b2f96782da25fe0bf88b0815b2387c0c90e3119862540bd997862f5c5d88bd894492c12398016784f32fd250a8ae20cca⟩,
⟨4247,0x35920e807002a014209804881840ae020,35,0x17e427902c60c705f4c3c4060f21be425c8bc917c22ce59e0bfc17f11c3e06487188cc312a02c8ca598ad905fa5ecca2486962c12398016784f32fd250a8ae20cca⟩,
⟨3251,0x6b273a39a40fe04001f20dc054028413e09804801840ae03a01b8080014005,36,0x1c260cb009514912c220b984250e86013401ec1fd8cb309e44a8c32716781610256859114b3087a0f8028b80f22c70387c0c90e312c12330c56c8cca2da25fe0bf897e9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3251,0xd64e6eb3461fc0d004001c00a8050826012006102b8080014005,47,0xb98412963c0cbc165c052857c0c701918307062422aa32cc68b868c087a11281f005172fa632e8b15964c2d725b4473002cf01e458e032e8c952fa42c2070f81921c625824661895a12a0571056c8cca2cf05fe0bf897e9⟩,
⟨3251,0x1ac911887f02000e0054028413009004501840ae020,38,0x19388041b341ccc37f005a0df804a010007ec0f363820659865d192a005cbe90e9c302e58e0b2f96782ff05fc45840e1f03245fa47189609198625684a815c415b23328b9882fd⟩,
⟨2236,0x37ae24a054028413009004301c406e031,4,0x79c22f02188ad9⟩,
⟨1686,0x1ac907403801500a104c01840ae020,41,0x10c825744768ab917f90c5e19c045e11550c1e435078f0cb3212e5eecb9897252f5e5ecca24869619925fe0bf88e1f032438c4b048cc312a050a8ae20e60059e5fa42798b2316442b64a598cca⟩,
⟨2236,0x6b244620e806082a412208a,3,0x3d8c74e173d⟩,
⟨3251,0xd6487f82000ff07e03e417c0b704f027013007403601980c205701b80c4040018,27,0x16ec2be08a50c4a5f4c68f04f2287439e852c860b14a622c4a59964c2ff02c2056c8cca1c3e0648718960919863a18bf897e9⟩,
⟨3251,0x35920e8070028413009104501840ae020,71,0x20444198a6d0cc642c09348cb3093213907b38e9723dc5ce06d7904f262236988399354251837286fb921c2ae4575c7430b102b0857847261422289e4ccc9be14500a5e33ac9bf97c52f665dfc45e0679199258e0b3c17f82fe22c2070f81921c625824661895a12a050b0a1515c41cc00b3cbf484f316462c8056c869622f845e4a598cca⟩,
⟨4247,0xd64e9bf3740e004f027013006102b812404000a,17,0x6240be413c828c8b91059032e85840ad91994387c0c917e91c62582466197d3⟩,
⟨3251,0x1ac9074038014209804881840ae020,47,0x302c7430bf80d185fe4297919f18f2545c67590091ca241388398b86212e5f844e210df217e42f817c8cb322f245f0b5c97f82fe22c2070f81921c62582466189502854571073002cf2fd213cc5918b2029662b646650696⟩,
⟨4248,0x334811804c024011406102b80dc040010,6,0x7900180a2e0f7c1f017d1⟩,
⟨4902,0xda86c8c4620f907b03a017c0b805b82c015208a,2,0x78d0e9c⟩,
⟨3272,0x6b273740e8070028413008a03081600ae020,45,0xcc81d0c4a8ca2786242f66191899304e00d22514029796b9161050b0a150e60059e13cc5918b2029661a58c0b895a089437dc21e90982fa632cc4a815c42c70387c0c90ad919945b44bfc17f12fd238c4b048cc3⟩,
⟨3272,0x35939ba074038014209804501840ae020,35,0x4c989bf945019d619c06640df7087a10c484c17d32c705b44bfc17f11c3e0648718960919862540a16142a2b88398016797e909e62c8c59014b315b2332834b0cb3⟩,
⟨5176,0x6d43593a9d08003e41d00e005f02c015208a03081600ae020,37,0xc430d2230f468f1436287439e852c8daf14bc369874315e11c98513c9be17c52f664c98a28052f2d725fe0bf88b0815b2387c0c917e91c625824661942c28545710a598cca⟩,
⟨1686,0x1ac9074038014209804501840ae020,24,0x214e2e189bf8b9919d650e0bf097d72fac3320b04942c2854571073002cf2fd213cc5918b2029662b646650696⟩,
⟨3272,0x35920e004f026012008b03081600ae020,34,0xe581ff0004145c08f83e008941a441b204cd0c701918312029f2c705930b5c97f82fe22c2070f81922fd238c4b048cc312b42540ae20ad919940be4be990df⟩,
⟨1686,0xd6483a01c00a104c01840ae020,44,0x103621044128a2a0cbc19741bf843106c818e01f006242fa4145c28c8cb709be159466417d321a8437c86c10da21b21a586598cba2c9859e0bfc17f11610387c0c917e91c625824661895a12a0571056c8cca⟩,
⟨3251,0x1ac9d3686781fe0f907003641820b7050027c12208704001c40c2020,17,0xc3d170a310c5c8869125bc347879395171e523d3cb5c97f82fe25fa4675943b⟩,
⟨1796,0xd64e68c38010005f02e01500a004f02600c205701b80c4040018,7,0x4ac0976070411d452cc66517d2⟩,
⟨3251,0x6b2737423108003fc1c00d9054028013009104501840ae020,50,0xb57163e0bbe3a242cb85ec13bc197438206890d2e15f03230624196603c800b8e9c2ea85cac65d0c992c9859e0b5c8b081c3e064871896091986256856c942c1cc00b3cbec97d20cf22540b1c17f82fe25fa4675943b28545710a598cca⟩,
⟨3251,0xd64e6e81d00e006c82a013009104501840ae020,57,0x7510b761edc42288200af8277831212e31a3c50e873d0a591b5e36986fb957214bc2c40ac215e11c983a18a35144f2f8a5ecc6599450287614bc6758cc92c982c2056c8e1f032438c4b048cc3285850a8a598e60059e13cc34b17d20cf22540ae20cca2c705fe0bf897e9⟩,
⟨6138,0xd6484001f20e8070036014009f04882280ae020,36,0x27b052887bf928928384b78a2810b10ce046408c608ea25d8448479390881f0a3ca496a0192285852ccbd7972b2ea83a70bd9979d2f805eb8a2496092fd250a8ae20cca⟩,
⟨1796,0x35939a30e0040016e0a8050027813006102f015c07c0370188080036018,25,0xa7a13443a2c2dd943b0ea21c103db884510405bc8bfc17f116102b6470f81922fd238c4b048cc3285852cc66517d2⟩,
⟨1796,0x6b273740e807002a013009104501840ae020,52,0x30224ae885a957223204630bfc92f5293050ec53689de0ce01c102be06380c8c1890bfd00f2002e5eec74e17542f5e5ecca248cb3199252ccb26167816102b6470f81921c625824661942a1cc00b3c27986960cf22540ae20cca2c705fe0bf897e9⟩,
⟨2526,0x19bb13384a015006802080fc074030,8,0xdf81c603a3884a285425684a8079b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1796,0x35920e807002a013009104501840ae020,29,0x73310081bf0412871b0cbc277832e87b70fd81e6c70407042cbe59e0bfc17f11610387c0c917e91c625824661895a12a0571056c8cca⟩,
⟨1796,0x1ac9074038013009104501840ae020,26,0x853121c25d85610a4d937c287614bc675937f2efe22f08c4870419925824a16142a2b8852cc6650e60059e5fa42798696⟩,
⟨3251,0x11884401bc0be05b828013e08a02800c0040011,6,0x4583a2002e3c9c74e172b⟩,
⟨6138,0xd64e6eb34610007f83e41d00b705002280c205f02b80c0040011,35,0x36bc44b8da61c305784743149f28d4513cbe297b3196618903230d1e2c562c20a16143b296651402250df7087a387c0c90ad919945b44bfc17f12fd238c4b048cc3⟩,
⟨6140,0xdd5e74734826707e02a0130090038818408203a0180080022005,12,0x2641d443a3884a0176198c743165f2ff050a84ad0950⟩,
⟨6140,0x35939ba074038015009804501840ae020,66,0x5c3079d1fe838603f60dbc112e22444470e1329225844bfe008f00305eec74e17cf2f5e5eb8bd9851728922e642b28ceb0d225fe868b8df70d1810f422510982fa632e8a5996b92da250a873002cf09e61a58338065d192a1c10be906792c702c2070f81921c625824661895a12a0571056c8cca2cf05fe0bf897e9⟩,
⟨3221,0x1ac9074038015009804501840ae020,33,0x73310081bf0412871b0cbc27783f6079b1c105ff032e8c952cbe59e05840e1f032438c4b048cc312b42b64be9067912a0571066516382ff05fc4bf48704⟩,
⟨6138,0x1ac9cdd03a01c009804501840ae020,56,0x290252f831786241f9050708560fd42f764c9874e17492f605ebc9bf944919d61a4468b97fa28a050ec6fb868c0ce010f4225043121305f4cb5c96d116102b6470f81921c625824661942c285452cc73002cf09e61a5833c89502b883328b1c17f82fe25fa43820c95⟩,
⟨6140,0x36a1ac9d4e84001f20e807002c015208a03081600ae020,7,0x50eca1c052f296650a8ae20cca⟩,
⟨6140,0x1b50d64e9bc2000f9074038015208a030815c062020,21,0x10ae170c51245cc8ceb2ff823144750ad91c3e0648bf48e312c12330ca16142a2b8852cc66517e1⟩,
⟨5167,0x359223107403801b209804501840ae020,49,0x1098017618944088fc80c5e198c7430fd4002e50bc74e1749199258e0bfc17f11c3e06487189609198625684a8070428a02c9856c941c0f4050e0675943b0ce05ff0beb97e12fac13cc73002cf2fd25fe8a5987fc192a50a8ae20cca⟩,
⟨2694,0x1ac907403801b209804501840ae020,56,0x18861a4461e8a86286c2964a3f8daf14bc55c86d315d70cc63a18ac215e11c98513c9be17c52f6650bc3d0143819d63324b5c97f82fe22c2070f81921c625824661895a12a02b643fe17e1287652cca2806702ff85f5cbeb17fa192a13cc73002cf2fd250a8ae20cca⟩,
⟨1796,0xd6483a01c009804501840ae020,57,0x880170c310c80e8c3d2ab03860aeb93481de43e2478791ee28383f5085617772ec44c9874e173d2e925ec0bd897ae26fe51245431450287619c0bfe17e12fae5f58bfd0c950e085b44bfc17f116102b6470f81921c625824661942c28545710a598cca1cc00b3cbf484f3⟩,
⟨2694,0x1ac90740380150098030815c062020,36,0xbc850ec24b052f0930115426385650a325f483c407b711d432e8b1c17f82fe2387c0c917e91c625824661895a12a02b64a16142a2b8852cc66504f30d2c433c85f0704⟩,
⟨3221,0x23105802a01400980488238118086,5,0xe96200e3a94b8716fc⟩,
⟨1691,0x1ac9d4e86782000ff07c83d81d00e006c83581940be05c028013e09a0470230100020,7,0x5610ab9146a25c65ebc895869b⟩,
⟨4902,0xd64e9bc2000f907403801b206102b80c004001f,26,0x5c3151717225fe4348862f0c8c5ae4bfc17f116102b6470f81922fd238c4b048cc312a050ec338142a2b8852cc6650ceb⟩,
⟨4902,0x1ac907403801b20a804c01840ae020,53,0xa591b5e39e86d314a11bee4b7c52f0b102b0857847260e8628d4513cbe217b02e545ca0b93869b0c1e4c9866497f116102b6470f81921c625824661942c09e61a5886790be217e4374bf086940e0850eca5994500ce02a1873002cf2fd250a8ae20cca⟩,
⟨5167,0x35920e807002a013e09804881840ae020,75,0x417415c94d3233e08003f60bf80f101808be904f20a3243ac5c305651a2e1a1834888960d18310c61e8cf525bc4b7c9718d1e225632e8b2f96b92da25fe0bf88b081c3e06487188cc312b4254086782f92fa6437cbf08694287619c054317af2e565c94bb117b1164c3254bd99449264c582473002cf09e65fa4a1515c4217e42f878f07040d2c2b64a598cca⟩,
⟨5176,0x5802b80e004001f00c205e02c015c04001c,5,0x5df0d121a5c65d0c99⟩,
⟨3221,0x1ac9074038015009804881840ae020,60,0x21d64ae8279056528705aa4ab916392ff2165c43505ec0c5e15f031c06460c1e50bc5930c9519743324b2616b90d2c433c78f10be217e5f4c86f87040cba2c2070f81921c62330c4ad095015b259e0bfc17f1287619c054314b32e4a5ecca2493262c12398016784f32fd250a8ae20cca⟩,
⟨1551,0xd6483a01c00a804c01840ae020,58,0x27905650c161a443460c43187a4b7868f112b0c1e18bc74312b025ea4bb08ad8c952ea85d0cb9597b328924c98a1d8670150c5f8434a0cba2d725fe0bf88b0815b2387c0c90e312c12330c4a8142c28545710a598cca1cc00b3cbf484f30d2c433c86c90d8217e5f4c86f8704⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2694,0xd6484001f20b7054828013008b03081640ae031,25,0xb861d4a43801f017d20a2e14649bf8b990aca33ac65d0f1e2fa6437c47504311c3e0648bf48e312c12330c56c8cca⟩,
⟨3221,0x6b244620e80700364130091030815c062020,43,0x425c9580b8625da1a6c75297542e5633245840ad91c3e06487188cc32858433c78f02f9217c42fc86e90df11d450eca5994500a5e2a18307869609e6398016797e928545f844e2070412a057106651609⟩,
⟨3221,0x35920e80700364130091030815c062020,27,0x41cc90e10402b08526c999937c2f665dfc64a8cc92c1223a8a1d852f150c183c382069609e6398016797e928545710a598cca⟩,
⟨3221,0x1ac907403801b2098030815c062020,46,0xa8b92e3170c498487002cd05985f4828b8cc8053e0f8064a96382ff05fc44ad09502858433c78f02f92fa6437c47504311c3e0648718960919862b64a1d852f150c183c382069609e6398016797e928545710a598cca⟩,
⟨1327,0xd6483a01c0098030815c062020,37,0x1097170c27107520cc82ba443249aa120f26864ac097697542e564dfc64a943b0a5e2a18475160912a050b0a1515c42966332873002cf2fd213cc34b0f1e05f2437c382060f⟩,
⟨2694,0xd3788c42e00b005002441160710308160082030,13,0x27910e831e415c8b86218a401c752970e16103c7885f10bf⟩,
⟨3221,0x17008003fc1f20f207403801b20d606082dc1520a004c0244116071030810406e030,14,0x839921c20805610a4d933326f85eccbbf8a8623122710a1d8ceb⟩,
⟨1691,0xd6483a01c00d904c01840ae020,71,0x13c83060a520598297896f95721b4c454474315842bc24788a4d944f26f85ec0b9597262e505c9c34d8df72fc237f887017d219900a7c64a8ceb199258e0b6896eb2ff05fc45840e1f032438c4b048cc312b4254056c942c09e61a588678f1e21b00be485f10bf21ba5f4c86f87040c1e50eca5994500ce014bc73002cf2fd250a8ae20cca⟩,
⟨2694,0x6b244620a9050026012208b030815c06e030,19,0x2e645c30a861d4a46244e20ad929663328b6897f82fe2387c0c917e91c6258246618f1e⟩,
⟨3221,0xd6486781fe0e0050026012008b03081600ae020,32,0x188630f434897e125bc3478870112b2fa4332014f96382d725fe0bf88b081c3e0648bf48e312c12330c4ad095015b2433c85f943b28545710a598cca⟩,
⟨3272,0x37579a40e004001fe0f907403801b00c105f02e01600a004c01840ba018,6,0x30584f21d0c4ac097a92ed⟩,
⟨1267,0x6b241d00e004c01840ae020,74,0xb903aa384c1a194912c221d58743084a0c160fec2ff04f221d62c986640d170d1811281f017d20a2e14642b28c95150c5eecbaa17252e565ebc9bf94490d3628a8a1d865d0ce014bc3fe060f2fa6437c85f02f921b4433c382069609e63980167942c12b450a84a815c4197452ccb1596782d725fe0bf88b0815b2332870f81922fd238c4b048cc3⟩,
⟨1327,0xd6483e01c20d9054026012208a030815c062020,51,0x5c98b8491281e4a139079492d708aa3a7431300d72f9e045828c97d0170c5f483ec80130ef41de05d68dc3147e27c47168cba2fe058e0b6897f82fe22c204750820108a1edc70f81922fd238c4b048cc3114252cc56c8ceb261833286c58d85⟩,
⟨1551,0xd6488c42000d005f02e016c0a8050026012208a030815c062020,33,0x94d0eb403c8be903090634036c9e392b006bc005c9760f231d385d50b8714b32c705fe0bf888ea10405f4c3cd87b715b2332870f81922fd238c4b048cc3⟩,
⟨1648,0x1ac906402d815009802b80d8062020,22,0x41b93bc0f381d68be9051905902e183b0094d1040211417987b715b2332870f81922fd238c4b048cc3⟩,
⟨1551,0x359210007c83701a00c805f02d81500a004c024411407f030815c062020,32,0x1d0c52f85200e7a0ea229e8be909a20cf219c0bdf860f2c705bc8bfc17f11610208042287b71c3e0648bf48e312c12330c45a0ad928da52cc6650cbb⟩,
⟨1686,0xdd588c42000d006082f81700b705802a0140098048822810007f030817807c03601700b0050020,23,0x5f483a8831a145e393806d8e8612624ac0a4c141f06bc005c9760f231d385d50ba4970e2de45fe0be9879b⟩,
⟨1691,0x6b2734410006d83401900be05c02dc1500a004c024411406102c015c062020,33,0x17262e9e187c976079d063404545c3005e0532006074e82cd03fe5f3c28c97d02c705fe0bf888ea114252cc17987b715b2332870f81922fd238c4b048cc3⟩,
⟨1551,0x1ac913304001f20de06e036c1a00c805f02a014009804882280fe06102c015c062020,50,0x61b8f2d1c3030f453c0b5316c42d9c0c100181d3a5f3c28b8bb417220b205c317e10f3a5f4834d97750d2c2764307968911d4208042282f32fa61e6c3db946d14ea2c2070f81921c62582466188b429662b646650cbb2de45fe0bf897e9⟩,
⟨1686,0xd64832016c0a804c02280fe06102c015c062020,39,0x60800c0b8612a25f3c3ce87510a2e234046a97d2058e25d833c86702c7059b0b4496f22ff05fc45840820108a228445a14b305e65f4c3cd87b715b2332870f81922fd238c4b048cc3⟩,
⟨1796,0x35939a206402a013c09804501840ae028,16,0xc4c1e7408a8b8600300b34be785192fa02b6466516382ff05fc4bf482f3⟩,
⟨1551,0xd6489982000f906f03701b60d006402a014009804882280fe06102c015c062020,45,0x5bb093829e826f0b6203040060be7851717682e441640b860f3a1d4431217d20e084b5034b060f14ea32ecb2616892de45fe0bf88b081040211445a14b305e65f4c3cd87b715b2332870f81922fd238c4b048cc3⟩,
⟨1648,0x6b241900b6054026011406102c015c062020,37,0x18217682e4400c0b8612a25f3c3ce87780ea2145cbe902c70cf219c0b1c166c2d125fe0bf88820108a228445a14b305e65f4c3cd87b715b2332870f81922fd238c4b048cc3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1327,0x6b241d00d9054026012208a030815c062020,51,0xc2402f092f00303a74be782990a2e08105da0b9105902e183ce87782fa4514034d943b13b219c0745860f2b305460a36852f19745fc4a5988ea05e65f4c3cd87b715b2387c0c917e91c6258246618ceb261833286c58d851b0036106c304f3⟩,
⟨1327,0x35920e806c82a013008a030815c062020,34,0xa8c0e60170c27c4166879d0ef0145cbe903e0302e14bc6758cba2c705fe0bf88b0809e610c445094b305e65f4c3cd87b715b2332870f81922fd238c4b048cc3⟩,
⟨1551,0xd6483e01c20d8054026012208a030815c062020,56,0x2e5644a0bc80f2925f43a7427212e525ae5f3c22a86260a325f408d0805e022a0120be90b860fb2004c3bd0778175a370c51f9587116e27c457d0cb81c5a32e866497f02c705b44bfc17f11610362c41008450f6e387c0c917e91c62582466188a115b24600a598cca⟩,
⟨1686,0xd6483a01920a804c024411406102c015c062020,51,0x12003297d20e1a04b83a880131b4c235c46a8a2f1bee29e065d8b101c983a187270e8b28a85188a5d159628c84228b1c16f22ff05fc458408ea104021143db8e1f03245fa471896091986228445a0ad9230051b4a60060f0a5e52cc66504f3⟩,
⟨1691,0xd64e68843a1c00c806302000c805c02a0140098048822810e06102c015c062020,21,0x12ec1d904b5033f07042c705fe0bf888ea0f6e387c0c917e91c62582466188a129662b646650670⟩,
⟨1686,0x6b241d00a804c024411406102c015c062020,46,0x61e8eca16a60ae40c1020417682e445c317e10f3a1de0be9069b002e3a70baa17022e1c5eb8bd994490ce01a5865d16892ff05fc447502f30f6e2b6470f81922fd238c4b048cc3230051b4a60060f0a5e52cc66504f3⟩,
⟨1551,0x35920e8054026012208a030815c062020,41,0xa2f1d0c3a2ca5d146421142e183ce87512fa4146465c8cdc1732159434b14c028da183c8c00cba2de45fe0bf88b0809e623a841008450f6e387c0c917e91c62582466188b429662b64665052f⟩,
⟨1686,0x674416c0a801b00b8058028,5,0x13bc0eb420dc4a6879c⟩,
⟨1327,0x1ac907402a013008a030815c062020,52,0x2560179c97602c22ea84bd4bd992d428921a58a3692ce1cc018904f898060a8a15943bc0517002e5f481f003c32130605c307852f2fa60bcc3cd8cba2c705fe0bf88b0809e623a82188820108a1edc70f81922fd238c4b048cc3114252cc56c8cca⟩,
⟨1551,0xd64e6881f00e806c826012208a030815c062020,49,0x12e92ea42004b9d8cbf1ec60ae474e81ff2f9e19e428c97d02c705fe0bf888ea104021149c2052f23003600a4c0afa05f028a851f88c50fb2370c4f88e2d2fe032e85840e1f2fd238c4b048cc3114252cc56c8cca19d606486c584f3⟩,
⟨1551,0x6b241f00e806c826012208a030815c062020,53,0xa021342393048a149225d256ac8531515170c2014be9060f0fb228a85d68dc3147e52604f88afa1c5a32e8bf816d12dbc5fe0bf88b081b1623a84100845118a387c0c917e91c62582466188a115b24e108c017bf117814bca598cca19d636106c304f3⟩,
⟨1691,0x6b273440e806c826012208a030815c062020,55,0x29a87458c3d25d22e1476504e112945f64ba9170d08aa0c6865f973b2e782e1802d00d71e163d8c16681ff00303a7417f17cf0cf21464be816382de45fe0bf88b081c3e0648bf48e312c12330c47508a111682b649c2052f230052cc6650ceb1b00546030784f3⟩,
⟨2231,0x1ac9ce8832016c05701b00c4040019,17,0x2c805ee2e1851509481002208042288c515b2332870f81922fd238c4b048cc3⟩,
⟨2694,0x35939d106402d80fe05802b80c4040019,16,0x91a12c422a84c7134422dcb1c166c2ff05fc4bf488a1116852cc56c8cca⟩,
⟨3221,0x35939d107403841900ba05b02c015209804882280d406102c015c06c018,31,0x3b2861e970d16a65cf00c10f6300303a74be78bb41722145c2878b862fc25f4c4a409492d125fe0bf88e1f03245fa4718960919864600a598cca⟩,
⟨3272,0xd6483a01b20b604c024411407f030815c062020,64,0x17c654b88810bf8187a13c8bf097d3100a22943058c0b145e3a18a6894be1b6c1a3473d0d9a11a029a853d098c12ec268864a8a8614ea32ecb5c96f22ff05fc458408ea104021144628e1f03245fa47189609198622d056c975a2ede5efc45e052f296633286758d801b085460abe95980c1e13ccbe9069b⟩,
⟨1328,0x35939a308003fc1900b805b028011406102b80c4040019,19,0x4b5c29806242fa60bc017f84c7058e22dcb2617f82fe25fa447508b429662b6466517d2⟩,
⟨3221,0x6b273a20e807083201740b605802a413009104501840b005701b00b8058018,4,0x147e28a864a8801⟩,
⟨4247,0x6b2753b9a407403841b20a904c024411406102b8124062018,34,0x46a818206f22d4c62303a2187a4068765170d2e783d8c00c0e9d2f9e145c28796892d3a5fe0bf888ea230052cc6650ceb1b002e4470f81922fd238c4b048cc3⟩,
⟨4902,0xd64e9bc1d00e106c832016c0a904c024411406102b80dc062018,34,0x25401d203d000000c108fa12a208105da08a505fe3820be9909717222e18bf08cba2cd85a24bfc17f11c3e0648bf48e312c12330c45088b429662b646650ceb⟩,
⟨3272,0x6b241d00d905b026012208a030815c062020,47,0x191831206771e9a4068b86973c1ec63a74be785170a1e5f4cbeb1326192a14c07458cc82c985fe0bf888ea104021144628e1f03245fa47189609198622d056c93840a5e4600a598cca19d636006c315180c1e13ccbe9069b⟩,
⟨4902,0x668c23c11c08003041700b705802800bc03e016008003200b,14,0x96a12ec0c481750be7974f06cc0bc417f02ff05f40bb417902f7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5167,0x1ac9cd183a01b60c805b82c015209104501840b005701c008003200a,21,0x18060c48005c7a78e972e4c5ce0beb1050170c0ae416681ff2c1258e0bfc17f12fd222f0a598cca⟩,
⟨6138,0xd64e68c2000e8070836c1900b705802a412208a03081600ae03e01c00b0040019,21,0xe8b25d232ec2ea17cf2e9e4c9817882fe05f40bdca1796452c985fe0bf897e927084600a598cca⟩,
⟨4247,0xd64e9bc1d00d904c024411407f030815c062020,58,0x26f036407440608312901a002e3d3cb868e972e4c5cf0b9c10500572081017f97d31768425c5c88b862fc232e8b261689230022f06c017fa19901a6cacc15180c1e3618675852f1142208047504f314ea2c2070f81921c62582466188b429662b646650cbb2de45fe0bf897e9⟩,
⟨1691,0x6b241d00d904c024411407f030815c062020,59,0x13c82cc910106cc42d81d112ec20343c8c7a817522e1a189074e973b2e785ce480017cf20a0145c28797d3100a5f5884b8cbb2c985fe0bf888452708460045e0d802fa45fe8664069b2b3054603078d8619d614bc45a08a12966208056c8cca1c3e0648bf48e312c12330c47504f3⟩,
⟨1551,0x35920e806c826012208a030815c062020,26,0xba90e9a25d824bca4d945028764df0745869b13b233203078d862c125fc4bf48d8b11d44e108c004f3117814bca598cca⟩,
⟨1691,0x6b273440e805b026012208a030815c062020,57,0xe8b14d44b5c61e92ec1d941384ba9170d08aa0c6831308b72e765cf05c2805a01ae045478c0f0b1ec60b340ff80181d3a0bf84a785450aca5f3c33c85192fa032e8b1c16f22ff05fc45840e1f03245fa47189609198623a845088b415b24e10297918029663328279860f⟩,
⟨2231,0x4940f207403841b00c905802a412208a,6,0x7490f1820e64e108c014b3⟩,
⟨1328,0x1ac9cd183841900b805b028011406102b80c4040019,12,0x1d162a1829805450aca32e8bf897e915b252cc66517d2⟩,
⟨2694,0xd64e7441d00e106c02e816c0b0054826012208a03f81840b005701f00b8058018,40,0x2e061c74b8b862e7020149888a2f26bc3a18acb1336297436f06cd09aa131826884ed8c9527085ecc45e14b3116e37dc53a8b0815b2332870f819219765bc8bfc17f12fd238c4b048cc3⟩,
⟨2694,0xd64e7441d00e106c02e816c0b0054826012208a03f81840ae03e01e00b8058018,24,0x14a652e86e20e6014d632e066d0a862de45fe0bf88b0815b2387c0c917e91c6258246618d8b2f6622f0a598cca⟩,
⟨1691,0x35920e805b026012208a030815c062020,44,0x170c38244b789f1192a32e0716946429843a2c54305302fa41a6c65d17f02dbc5fe0bf88b08104021144628e1f03245fa47188cc3114222c445a0ad927084600bd988bc296622dc307852f11d413cc6651609⟩,
⟨2694,0x35939a2074026012208a030815c062020,44,0x14e64ba427004e12ea4158c22a973b1c5a035c7a80f6326fe006074e85450aca5f3c28c97d019745fc0b1c17f82fe22c2070f81922fd238c4b048cc311d4228445a0ad9230013cc45e052f29663328307869b⟩,
⟨3221,0x1b230fc03e41e40e807083601820b7,2,0xa2494c0⟩,
⟨3272,0x67442e00c803c81c40d6061,3,0x2e187048bad⟩,
⟨1551,0x1ac9074026012208a030815c062020,31,0x27c465c0cc81c5a3254be90a860d3622dc30797b3117832e8bf816d12ff05fc45840e1f03245fa47189609198613cc47508a129662b64665052f⟩,
⟨1691,0x33a211805d02d813009004501ac0c205701700b0040010,6,0x84c08012fa628a87040a3f⟩,
⟨2694,0xd6483841b20b805b026012008a030815c062020,45,0x18217682e444a88b8612922294beb00182fa60f7c28b85180a60546073009f10d3632e8b3616891610208042288c507c010c470f81921c62582466197d2302e2284a598ad92c705fe0bf897e919d64c306650d8b⟩,
⟨4247,0x1ac9ce883e01c20b705802a414008a03081600ae038,26,0x97490a60fb233206e1949813e22be87168cba2fe05b44bfc17f116102b6470f81922fd238c4b048cc31b164e10a598cca⟩,
⟨6138,0x35939a308003a01bc0c805b82c01520a004802280fe06102c015c07c0380160080032010,46,0x61e8a6a1f8a138496a172608aa1890b9c00d7300c3bac00c0e9d07be5f44be997d605722e145c301ff059a37dc9930a75197658e0b22964c2de45fe0bf88b0815b2387c0c917e91c625824661938429663328bec97d2⟩,
⟨2351,0x8003fc1f20e806082f01700b70580280114036,6,0x74b974f125e4bb0a1d9450⟩,
⟨6140,0x8003fc1f20f2074030416e0b00548280114036,6,0x84f937c266a526c4979384⟩,
⟨2694,0x1ac9074036413008a030815c062020,70,0x9a41738289a36d870c0eeb1b78366853c02b916ae2d885b3820403042ed05c88b861fa85f5800c0e9d05fc5f4c1ef85170a3037dcbfd0a7519763a2cbfe1518212e27645430d861b0a4c306758cba2d125bc85840d8b09e623a841008b4270814bc1f004311c3e0648718960919865f48c0b860f114252cc56c8cca2c705fe0bf897e9⟩,
⟨6138,0x6b273460e105d02d814205e02b80f806c02e0160080032010,15,0xec824e04c41454189040089492c985fe0bf897e92fa44b38a598cca⟩,
⟨6142,0xd6482d813009004501840ae03e01b8080032010,8,0x5fe5f4c16390982c705fe0bf897e9⟩,
⟨6138,0x1ac9cd183841740b6050826012008a030815c07c02e0160080032010,8,0xc8c1890bfd09492ffc4b38a598cca⟩,
⟨6138,0x6b241c20b6050826012008a030815c062020,32,0xb3215f03230949114a1894be9851707545fe8967164c1040211446288b4302e2284a5996382ff05fc41f004311c3e0648bf48e312c12330c56c8cca⟩,
⟨4167,0xd6483a01920b604c02280c205802b80c4040019,53,0x1047057253f89af14262afe07fca32139728ac3950bd682f7215c429c515094810025ff866488ea11684e102978a861bee530073009f119742c2034d97d2302e228430788c5108a20802188e1f1c6258246618ad92c705fe0bf881922fd252cc66504f3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨4167,0x6b241d00c905b026011406102c015c062020,47,0x3c149cb957f215c3fa07f10f142fac3a74be983df0a2e146082388ea270814bc1f00a861bee530073009f119742c2034d97d2302e228430788c5108a20802188e1f1c6258246618ad92c705fe0bf881922fd252cc66504f3⟩,
⟨1328,0x35920e805b026011406102c015c062020,43,0x6085da0b9112a22e184a488a52fac0060be983df0a2e146029810472cd85a249c2052f07c01a6cbe91817114252cc4628845104010c470f81921c6258246618ad9199458e0bfc17f12fd25fe830784f3⟩,
⟨1328,0x1ac907402d813008a030815c062020,28,0x96223e84a488a52fa6145c65c84df0aca14c065d166c2ff05fc445088b429660f8030784311c3e0648bf48e312c12330c56c8cca⟩,
⟨4167,0x6b273759a307082840b005701c0080032010,12,0x93013101dc06242fa658e0bfc17f12fd24b38a598cca⟩,
⟨6138,0xd64e6ec2000d805b82c015206102b80e0040019,23,0x39445c302b9059a07fc2b182ff1c105f58b1c17f82fe22c2056c8cca1c3e0648bf48e312c12330c2b28cba⟩,
⟨6138,0x35939a307403841b00b7054824011406102b80c4040019,33,0x2b91dd407fcb9e8e9d05fc4dfc1ef90972fa2411cbe997fa0a8a159465d16382ff05fc447504311c3e0648bf48e312c12330c4508ad9270852cc66517d2⟩,
⟨2241,0x35939bb13309281f20e8070836016e0a9045021c0e2031,20,0x216c4cac97608c12f5e4d0c4980fdd26fe5124a6017e92c122b64475138429662764beb8fd4⟩,
⟨1327,0xd6483a013008a030815c062020,36,0x13e232e071688c11c103a74be983df0a2e1460bfd0530150c0f80c0b860f0a5e22842188cba2fe052ccb1c17f82fe22c2056c8cca1c3e0648bf48e312c12330c6c584f3⟩,
⟨1328,0x1ac907083641780b6054025812208703b01840ae04801b00a003c019,42,0xb9597bf2250524896b8f292b5618983ec8e4c0ef0370c50109f115f438b4a8a9518170c1d80bf816de2ff05fc45840e1f03245fa471896091986362c8c014b30a942b646650565197436146c20d86⟩,
⟨1328,0x35920e807083641780b604c025812208a044021c0ec06102f015c09004601b00a003c019,38,0x57c0379188638b461e83a22a303d607928b862fc25c344a5173c197e3d8c8c493840a603600bf8169d2dbc5fe0bf88b0815b2387c0c917e91c6258246619180296633282b28cba⟩,
⟨1551,0x3593a9d07c03a01c20d806482a012c091044021c0c205701800a003c019,35,0x44a0b9592d725ca3ca4bb206260fb231b03bc0dc3113227c457c0e2d2fe05b44b6f17f82fe22c2070f81922fd238c4b048cc31b164600a59854a15b233282b28cba⟩,
⟨2241,0x35921f808003e41d00d806081c40c204101c00d8060024010005001800a,19,0xb782380a31065429784270b101c98198c7430e8b28c452e8a3217f82fe25fa4584146d⟩,
⟨2352,0xd6483a01c20d805b02a012208a044021c0c205701b00c004001e00c805001800a,41,0x8230eb41e7030e8f0023182c9cbb1172b21145ec4bd988c10cd4183c8d08b862fc21d8070f81921c62582466191802966253416682c3058c139022a854a15b233282b28cba2c705fe0bf897e9⟩,
⟨1328,0x6b273440e805b026012208a030815c040019,53,0x8c11cc0360c2b18cbf122a25285c317b3116e22f08c49384126014c027004de09c2139022a831a00b4035c08a867e058c0b0c0ff82cd00303a7417f17cf0cf25f40a5996382ff05fc45840e1f03245fa47189609198613cc297854a15b233282b28cba⟩,
⟨2241,0xd64e74415006b030815c040019,3,0xb183bc02f8⟩,
⟨2694,0x3593a6f06402a00d406102b80c0040019,17,0x2a905e609e45c882c8170c2c2056c8cca1c3e0648bf48e312c12330c2b28cba⟩,
⟨6138,0x35939d1070836415006102b80c0040019,17,0x2c60f3a0c0054315181cc0158c4608b0815b2332870f81922fd238c4b048cc3⟩,
⟨6142,0x35939d113304001f00b605802a414008a030815c040019,37,0xa2a106c0b1ca3d13e5151a4bb085307d91990370c17c0857147e52604f88afa1c5a5fc0b6897f82fe22c2070f81922fd238c4b048cc30a942b642b28cba2fb04e10a598cca⟩,
⟨6145,0xd64e7441d00e106d832016c0b005482800c205701b00c0040019,40,0x254c179c8230a2a2f9e5ce0b90080105720bc417f02fa05ec0bd017b8279172221d01640b862fa625284a496452da25fe0bf88b0815b2387c0c917e91c625824661856519744e10a598cca⟩,
⟨6142,0x1ac9ce883a01c20d905b024411406102b80c0040019,42,0x9761335151a411832f174f2e700ae42480e970472115400b84c701e46004acc15182ffc46249c217fa1b0c58e0b3c17f82fe22c2070f81922fd238c4b048cc31b164600a59854a15b233282b28cba⟩,
⟨6147,0x36a1ac90fc03e41d00e106c03040e206102080e0060020,24,0x1510225c52c8c651b5e294852f0e4c1b4c198c7430e8b28c45178a5d14642da25bacbfc0b0828da19a8bf897e9⟩,
⟨2352,0x1ac9ce883a01c20b6054024411406102b80c0040019,33,0x2b91260016807900d7300c005c0ff8e9c05fa5eccc018e600ac637dc46094b32c705fe0bf88b081c3e0648bf48e312c12330c2a50ad91994159465d17fe⟩,
⟨6148,0x6b273a20f006402000f207103081680b0038,6,0x66409f12da25fe0bf897e9⟩,
⟨1328,0x35920e805b026012208a030815c040019,35,0x25e0c008df728c84e58c01866a1cc06010bd988b7117846249c209302ffc5f4829805650a9432e8bf88b0815b2387c0c917e91c625824661852f230052cc66504f3⟩,
⟨2021,0xd64e7441f00a803081600ae030,21,0x7e50ef0226c6e189f1141e38b465d17f02da25fe0bf88b0815b2332870f81922fd238c4b048cc3⟩,
⟨2352,0x3593a6f070836c1900b0048821c0d406102c015c060005,29,0x152e187a2fe06140b5310f62d9c15c8182176809e45c88b862fc25a24b6897f82fe22c2056c8e1f03245fa4718960919864600a598cca⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨6142,0x35939d1070836416c0b0054024411408703501840ae0380180080014005,33,0x3271b341cc437f02990cae04c409402000fd825283ce89302cbe59e0bfc17f116102b6470f81922fd238c4b048cc3230052cc6650d802a3056603f28ceb⟩,
⟨6145,0x19d109403201820b605882a012206a02080d8060005,6,0x41187590f3804f44a5094d⟩,
⟨6152,0x6b274de0f9070836417806a030815c060005,41,0x17bb2ee2523861d888c2a5c366861e8bf81c302d5c5a9887b16ce384c4400182176821fc5c88b862fc25a24b6897f82fe22c2056c8cca1c3e0648bf48e312c12330c6758d851b003610a8c1598⟩,
⟨6142,0x1ac9ce883841b20b6054024411408703501840ae0380180080014005,32,0x64e366839886fe00b404c409402000fd81e74c04065730022c98bff14b32cbe59e0bfc17f116102b646650e1f03245fa47189609198654603f28ceb⟩,
⟨6153,0xce885c01900710358184082030,3,0x2e187048874⟩,
⟨6142,0x1ac9070836416c0a804c024411406102b80c0040018,33,0x93030021e744ad07c92ffc602400c0e9d05fc5f3c28b97d3290c5660a8c07e515b252cc665165f2da25fe0bf88e1f03245fa4718960919865f4828c8ceb⟩,
⟨6145,0x36fdac907803841700b0054828013009104501e40c205a02c0104060018,23,0x3b2861e8f1b2fc2310c839850a1c122264c0209f115f0283cb0496d12dbc5fe0bf88b081c3e5fa4be90519⟩,
⟨2352,0x1ac9d3783841b60c8058024410e06a03081600ae030,2,0x4980017⟩,
⟨6155,0x3593a6f08003e41d00e106d83401900b6054824411406a03081600ae030,32,0x26bc4ea47569147267a412c823101a2e665ce0b848e981d2e24c015c827917222e185840ad91c3e0648bf48e312c12330c8c01384231222f0a598cca⟩,
⟨6145,0x35920e806c82d813009104501840ae020,59,0xd902668646151a18901d112ec1e9a406876417522e1a5bf8b9d973c2e725ce07b18e9d2f9e143c28b97d312945f58c0598092a3039507301801117846249c217fe1b0c36006758cba19922b64b2616d12ff05fc470f81922fd238c4b048cc30a5e4600a598cca09e65f4828c8530⟩,
⟨2021,0x6b273a20f805401840ae030,7,0x32e03f28e2d19865824bf817e9⟩,
⟨6156,0x1b50d64e7443f00e8070836016c0a8030815c060020,33,0x751145e208c42c0a7819761e707458e4e1d0c256850707c928c85658a5d18032de45fe0bf88b0815b2387c0c917e91c625824661946d29801f94a598cca⟩,
⟨3837,0xd6487e42000e807083601ac0c90608244114041,38,0x8ee141523644be893d92bc221c535080415d22ae43cd07fd10b21dfa41807fa8f0c232046305930b2721144684bf4960923005eb8bd8170e2e4a5c0874e17b32ec45ec4bc797b2⟩,
⟨6157,0x1ac9d3786401c20c8058024410e06a03081600ae030,25,0xc3d1d942d4c15c8182176809e45c88b862fc25a24bfc17f116102b6470f81922fd238c4b048cc3230052cc6650017⟩,
⟨6163,0x37afa6ece882d80e2068032810407403801800a4014005,8,0x64e1cc402d01310400597c4a50128⟩,
⟨6163,0x1bd7d37674416c071034019408203a01800a4014005,2,0x3e49813⟩,
⟨6165,0x1ac9d37674416c0a804001c40d40410180080014005,13,0x18131b341bf832b81280fd825283ce965f2cf05fe0bf897e9⟩,
⟨6166,0x6b273a20e8070836016c0a804882280d406102c015c060020,44,0x291c223068b8d9a0d1a2d5c5b08e13164c06085da087f172260345c318151dfa005cbdd8e9c05fa5c38bd797b3301837dc66496892d725b44bfc17f116102b6470f81922fd238c4b048cc329801f94a598cca⟩,
⟨6168,0x6b273a20f907403841b00d606082441140710358184082030,11,0x3bf4a31180916205b44bfc17f12fd22c20a3694c0⟩,
⟨6166,0x1ac9ce883a01c20d805b02a012208a030815c060020,25,0x17302a3a7017e8b861dfa5ecc5cc980c302c37dcc0c14c00fca3324a598b0815b2332870f81922fd238c4b048cc3⟩,
⟨6169,0x1ac9ce887e01f20e807083601900c105b02a40e40710308104060020,24,0x10fe2e18632894a14a436bc4ad0a0d1d0c3698c0194ba272e5300b758b081bee6024b6897f82fe25fa47189609⟩,
⟨1328,0x1ac907402d813009104501840ae020,32,0x13e232e05078e2d30326024bd988b711784624c0b18012fa414642980cba2fe052ccb6897f82fe22c2056c8cca1c3e0648bf48e312c12330c279852f⟩,
⟨6145,0x6b243ec0f707303841b20d606482f81780bb05b828013e087,4,0x300a5620a8a9518⟩,
⟨6145,0x1ac907403841b20bc05b82a013e091045022010e06102b8120060028012008003200c,57,0x752065421383318e861d165feca280e2c1cc0158c3bd0b8630023f60498893b28382924858919023184068b8617aa2e8c5eecb9597292e505c9c8940d861b00361466497f02ff05fc45840e1f03245fa4718960919864600a1609d91b16152856c92d4296633287c28f29⟩,
⟨1551,0x1ac907c03a01c20d806482a012c091044021c0c205701800a003c019,18,0x3bd17e113e2183c71697f01610387c0c917e91c625824661854a15b233282b28cba⟩,
⟨1551,0x35920e807083601920b7054025812208a044021c0c205701800a003c019,10,0x77e94492980183c66497e92c122b64a598cca⟩,
⟨1551,0x6b273440e807082dc15009f04882280c2057018008003c019,52,0xbd249d0071878f0b9a4bb089097542e565ecca2494c01cc0158c3bd0b860c1e60045840e1f032438c4b048cc3230050b016682c3058c19f818d00d700b407fc17f16382ff05fc4bf4854a15b2159465d001825a852cc6650f851e523a74be797d0⟩,
⟨1551,0x1ac9ce803a013009104501840ae020,41,0x175125d824d06c18fd4197e46243078f8525a80c68313005a01ae045433f01ff00303a7417f05650a945f3c28c97d02fa432e856c96382ff05fc4bf4852f230050b0a598cca13b214c06c584f3⟩,
⟨3263,0x1ac9ce883a01c20b7054024411406102b80c0040019,17,0x79d058c2a1817e8efd2f665124bfd08c119925fa4b048ad929801f94a598cca⟩,
⟨6145,0xdd583f8100071034018409e030,2,0x4450c43⟩,
⟨6166,0xd6483a01b20b0054026012208a04381840ae020,63,0x5ec0a2593d10cc642d854692ec2ea65eecbda170d2e165c28b848eca187a6004497830900bc016815c825e170a04a00a307c90fd85f4c3ce98101260005cb2f8b08230050b04ec8d8b2fb25300a598cbf0a6033acacc18092a3013cc3f2860f0a5e387c0c90e312c12330cb6897f82fe25fa456c8cca⟩,
⟨6170,0x19bb06402a010007103501840b0030,7,0x9e45c88294170c1e6c17f97d6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨6171,0x6d436479a311883e41bc0db06402f81760b805b82a014008a04381840b005701c00d8060027,15,0x1d286de04c1289a39382720646126224eca1a97492ff05fc4a0e074f⟩,
⟨6166,0x35920e806c82a013009104501840ae020,61,0x8050e7c0ca83318e862ff65efcc0d805a04bc04c409407c90fd829243ce93aa301046408c60b26164e605800c0e9d2f9e145cbe9981a1bee6024acc15181b0a33ac664965f2da25fe0bf88b0815b2387c0c917e91c6258246619180285852cc66509d91b161f9428c8cbf0c1e14c029784f3⟩,
⟨6157,0xd64e9bf3a21b60c803841900b7054024410e06a03081600ae030,32,0x289a24c46de141c16ae2c9c3c6818217682e44c06813d170c2b64b2f96892ff05fc470f81922fd250b0a598cca13b2362c3f28df71c6258246618017⟩,
⟨6172,0x1babd4e87003200e106082f016e0b0048822010e08003881a00c2030,5,0xc3d30023b289749180⟩,
⟨6157,0x6b273a21c00db06401c20c805b82a013009104381a80c205802b80c0040018,51,0x130465d874a1d1636f02721450289a393849d893128384658593981c0612017802d02b90e9e09785c28131025005183e487ec0f3a60345840e1f032450b0a5989d91b165f643f28df71c62582466197d33020005cb2f97f82fe25fa456c8cca⟩,
⟨3263,0x1ac907402a013009104501840ae020,57,0x148e2b0e22301848d9a00bc01683a60e1304bc21dc448813102501f243f6079d170c31885cc980d2fa6604000b97bb1d385d50ba4970e1dfa5ebcbd998182892605865f94c00fca3324a59965f2da25fe0bf88b0815b2332870f81922fd238c4b048cc309e614bc298060f⟩,
⟨6166,0x6b273a20e8070832416e0a904882280c2057,15,0x283c84b8e2d2a3033ac45b8cc32c125fc0bf48ad923004624a598cca⟩,
⟨6168,0x1ac903c81a80c2057,13,0x9f11970283c65d0b0815b2332870f81922fd238c4b048cc3⟩,
⟨6172,0x35920e804c0244114087030815c040019,50,0x8808868201642d8546970d285e4bb0b9e173900e23f747a80f631e16005cb3c0b0823004624a2c8cc9285833ac6c0137f11785300730181830126058298060f0a5e387c0c90e312c12330cb6897f82fe25fa4a598cbf09e6152856c8cca⟩,
⟨4902,0x1ac9074026012208a030815c040019,56,0x25d82a342ea132605e80bdc11e142f05725f4082817cf2e9e5ce074e8e9730381528b1c16452c985164664942c19d64dfc45e0cbb1d165ff0a6009d91b1646008c48e6030306024c0b0cbf0a6013cc307852f1c3e06487188cc32da25fe056c94b319945824bf897e9⟩,
⟨5167,0x1ac9074026012208a04381840ae020,56,0x1d0c0c50a4700db09e40d7888a91011e465f4c85b170d2fac4bb0b9e173912603f747a80f63002e59148c011892f7e5164664942c19d636006c2137f11785300730181830126058298060f0a5e387c0c90e312c12330cb6897f82fe22b64bf494b3199432fc2799326⟩,
⟨1328,0xd6483a013009104501840ae020,41,0x27917222e18beb17d30572145c82817cf2e703a7474b942f264c33ac9bf94c01cc06060c0498161178462465f860f0a6052ccb6897f82fe22c2056c8cca1c3e0648bf48e312c12330c279852f⟩,
⟨1551,0x35920f8054026012008a030815c060020,14,0xc0b97d2141e1f947168cc32c125fc056c8cca2c705fe0bf897e9⟩,
⟨3263,0x6b2734409804802280ae020,9,0x54a302e146456c8cca2c705fe0bf897e9⟩,
⟨4902,0x1ac9ce883a01c20d805b02a011406102b80c0040019,25,0xa2a278c21343ad0696129a253041180f20f38005c1630e9c05fa5eccc060df7118238c4b048cc32c705fe0bf897e9⟩,
⟨5167,0x668c2800b6054027813809804802000e204101c00c0050018,13,0x62d07f60f8034b04f20a2e208c53686242fa61e703cd97d2⟩,
⟨5167,0x3593a6fcd187201d00e106c03241820b6054028413009004381c40d406102080e0060018,22,0x5fc0efb02260ae41d5025e016204a03f6142f1af84aa496716452cbe59e0bfc17f12fd22c2000b97e1⟩,
⟨6140,0x6b274df9d1cd207f03800f907083581820b0054028013009003881840820380180080030005,23,0x384c1c8948e2b0e209451606630cbc2a34976008b011e11281f005172c5659e0bfc17f12fd22c20a3694c0⟩,
⟨5167,0x35939a30fe07203800f907403841ac0c906082d81600a804c024010e0710350184082038018008003000a,26,0x193880400b4366839982000dfc195c09881280fd825243cd97d32ff850bcb2f96782ff05fc4bf49518302a005cbe90b08⟩,
⟨6166,0x19d105b02a0082039,11,0x28a842693c60d2c1d684a60823129a1e704ad07c9⟩,
⟨1686,0x19d105b02a006c028,9,0xa2a109a4f1834b075a1298208c4a6879c⟩,
⟨6172,0x6b243f80f9070835817807102080b4022005,10,0xa4715871c263a1805c80bb104a5fe0bf897e9⟩,
⟨6173,0xd64e9bf3a21fc07c83841ac0bc05b02a013009003881840820300140080030005,23,0x5238ac386631c2621281c887513038195c34b008b08940f8028b97d30f3658acb3c17f82fe25fa45841816⟩,
⟨5167,0x6b241d00c905b02a013008a03501840ae020,58,0x5fc0a211df0195c70a894910ee2244be98c6c0a2e0ae41f0025e016204a03f6181d2fc22c98c0a942f002e5d88bdd8e9c05fa5d50bd897af2f6660306fb8cc92966597cb3c16d12ff05fc45840e1f03245fa471896091986605856c8cca264c546030797d2197e14c029784f3⟩,
⟨5167,0x35920e806482d815009804501840ae020,25,0x51707c05f4c21e8e08285e4c98a8c0ad919945b44bfc17f11c3e0648bf48e312c12330c27997d2197e183c298052f⟩,
⟨4902,0xd64e7441d00e105b02a011406102b80c0040019,2,0x99317fa⟩,
⟨4902,0x1ac907402d815009804501840ae020,33,0x27900ba2e645c318150894006017f03e02f9e145c99317d330125218a1796d12ff05fc45840ad91994387c0c917e91c62582466184f30a5e5f4865f8530⟩,
⟨5167,0x1babcd265dc1820bd030808002800c,3,0x179c18b12b0⟩,
⟨6156,0xdd587f01f20e106e02f00e204101800b404800c,6,0xa470e131d0c0cb019517f8⟩,
⟨6173,0x1a6f0e403a01c20d80668324110087,2,0x77d9505⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6138,0x35939a307c83a01c20b7054024011406102b80c0040019,70,0xab9128a21da0bec74305e71816044c5fc10fe303a4bb0a178d170d1a4b5063604e00c482e18bf090472fa611541f018060f3a1e6c02f005a051a0ae400b82c603fe0b34bb117bb1d380bf4baa17022e4a5ec4bd797b328925fe82b2854a19743324b1c16452d725fe0bf88b0815b2387c0c917e91c62582466197d228da5300a598cca⟩,
⟨6140,0x35939a4cd187f03800f907083581820b0054026012007103081040700300140080030005,21,0x751013a0294279062425524b38bfe079d0f3658acb2297f82fa41128c0e008f07c0145cbf897e9⟩,
⟨6140,0x35939a4cd187f03800f907083581820b0054026012007103501840820380180080030005,9,0xb20fd85ff01f005172cbe5fe0bf897e9⟩,
⟨6174,0x35939bb0fe07201f20e807083581920c1054021c1000710350184070030,22,0xa4715872930384c443889117f031b0c0e82b904d604a03f617e10f365f58b6897f82fe25fa4a8c0017⟩,
⟨6175,0x1ac9d4ee6933461fc0db067031810007c83841ac0cc05f02f01700b70588280130090043818408203801800b0040018,25,0x81314623a2c331945024ea4a28498957223b843b487590e8257813c80898bf821fc5914bfc17f12fd227646c58017⟩,
⟨6175,0x3593a6fcd2668c2000f907403841ac0c905f02f01700b70588280130090043818408203801800b0040018,23,0x5130a6a091e1fea3beca82981f2fc227646c597ae2e925c94b8117b32f765ebcbb117b128925460b0497e9⟩,
⟨6140,0x1ac9cd183e41d00e106b03241820b7054026012008703881a80c204101c00c0040018,31,0x2c83f6079d303e60705930b2716400f80bfe05172fa66078b2f97f82fe22c20be9146d2ea85eccbdd97af2ec45ec4a2495182c125fa4a600017⟩,
⟨6174,0xb802601200710358184082018,5,0x51707c05f4c21e8e08⟩,
⟨6175,0xcd184702200e106082a0142098030814006002c0140060022005,10,0x3a8809d014a13c831212a9259c5f48be9879b⟩,
⟨6176,0xd64e68c4940f907803a01c20d606482dc1600a804c022810006102800f806002c0140080030011,48,0x24fc555087592fa06bc4af010684f20572027477e15070ea218c8052862425a824bc976146d13b2362cb8f97252ea85d88bd8978f2f641e74be9008f2fa61e6cc0f80171d385ecca2495182c125300b22962b2ff05fc4bf494b3⟩,
⟨6177,0x3593a9dcd207f033818c08003e41c20d606602f01620a004c02400e80710308104030005,19,0x2c186090c0b1d0c4a28ab910ed21d64af0279011317f043f8b2296eb2ff05fc4bf48b08⟩,
⟨6140,0x6b2734624a07c83c01d00e106b032416e0a804c024011407103080c0040018,51,0x5130a6a091e1fea3beca829821164e6080c0f981c011e11281f005172fc25f4c3ce879b141c1f2450b97fc002e5d88bdd8e9c2e045c94ba497b12f5e5eb8bd994492a305824b15964516105f48a6014b313b2362cc0f16d12ff05fc4bf48ad9⟩,
⟨6175,0x34de0c804001c40d406102b80c0022005,5,0x27900ba2e645c3044a⟩,
⟨6176,0x6b273a20c8054026012006102b80c0030005,22,0x5907ec0f3a607c1f005172fa66040b2f8b08303c387c0c90e312c12330cb6897f82fe25fa456c8cca⟩,
⟨1551,0xd6483a015009804501840ae020,36,0x303433acbe994490a2e5eccbe78e9c0030005cc1017fc303c5fe899314c00c1e3324a5996d12ff05fc45840ad91994387c0c917e91c62582466184f30a5e5f4865f8530⟩,
⟨1691,0x1ac905b026012008a03581840ae020,25,0x81b106e4f189f210982fa61a6c21e8e0810ae20c056c8cca2c705b44bfc17f11c3e0648bf48e312c12330cbe90cbf⟩,
⟨4902,0xda86b273460f907403841920b6054824011406102b80c0040019,60,0x24e843ac2f38d1702261a345fc10fe18d86074bf086242fa613804a5094908aa0f808560b26164003c806b9806051a3f8878a001703fe5d8874e02fd2e045cf4b9297b02f625eccc0195182c705914b5c97f82fe22c2070f81922fd238c4b048cc32fa44e10a59854a15b233282b28cba⟩,
⟨6138,0x1ac9ce8832016c06102b8080032005,11,0x25285c300f200dc01c456c8cca2c705fe0bf897e9⟩,
⟨6140,0x6b240c20570180080032011,18,0x14681ff05dc1128b1c17f82fe2387c0c917e91c625824661854a15b233282b28cba⟩,
⟨1691,0x1ac907402d813008a030815c040019,25,0x2cd170c0bfcbeb17d32fa20f7c00c17fa264c3980c0c0df70d365fa47189609198613ccbe90cbf0a60183cbfe052f⟩,
⟨4247,0x35939a307c03a01c20b7054824011406102b80c0040019,65,0xeff2a2a06f879818051f0a1890c03001b1ff03f5051500181d3a1d581ef90972fa250ec15c8c3d2fc2411cbe987d903fe310c63c8e091c10370c17c0857106028fc44c94983030601057c0afa1c5a5fc0a5996382da25b78bfc17f11610387c0c917e91c6258246618d8b2fa41ff02a50ad91994159465d17fc⟩,
⟨4902,0x6b241f20e807083241820b70548228082036,11,0x2c9c775091c1e283a70b9e937f2a3058249c214c0⟩,
⟨6138,0x4001f20f206082f81780b705802a4140087,3,0x4bb07ee9384⟩,
⟨6177,0x6b2734797707c83a01c20b7054822810e06102b8080032010,45,0x174812761f70a0e13712ff44b88a2c891c25a850bc31210472fa65f582720b860572115402d006e0080035cc0300711fa8005c66496092c705fe0bf897e92fa44e102a505651974530099309d91b1652cc56c8cca⟩,
⟨1691,0xd6483a013008a030815c040019,24,0x59a2e1817f97d62fa65f441ef8e9d30424c9884b89d907c01a6cbfe0ad9296633286c584f30a5e32fc298060f⟩,
⟨4247,0x6d43593a6fcd209283f20e807083601ac0c9054826012008a0438184040018,31,0x55c8c0390ed21d64af0279011317f043f8c0e8b202ec4429cb811725215c5ec4bd98ad92c8a5fe09c20f14011e0f8028b801729665fc4bf497e1⟩,
⟨6140,0x36fdac90fc03e41d00e10648304152087,15,0x41149af0fef2bae55fc99b138c28a84e04bf4960927085300a8c0f14⟩,
⟨4247,0x36a1ac9cd2668c4941f907c83a01c20d606482d8152098048022810e07103080c0040018,44,0x5f613c894416112b0e18901fd8663014a20481f4095a0eac60704a517d62fbc425c047844a07c0145cb1596782ff05fc458417d20ff85300a8c00172f765ebc5938ad921583f88b9e97b32fd24e10a5997b0⟩,
⟨6177,0x1ac90ce03841ac0bc05d828013a08c,5,0x157224f643b487592bc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨4247,0xdbf6b2734624a07c83a01c20d606482d8152098048022810e07103080c0040018,56,0xe48226048183940720197840208143038022c1f004f13042044c5fc10fe18d82568c0e97e112925f58be98a49164c2c8084b90ac1fc45d88bdd97022e7a5c94bd817b12f5e5eccbfe0f14002e58acb22966c2cf02c209c214b31bee6078b6897f82fe25fa456c9518⟩,
⟨4247,0x6dfb5939a312503e41d00e106b032416c0a904c024011407103080c0040018,19,0x2524be9895a0a2e600cbe797b31d3a3a7084b9518296637dcc0f16d12ff05fc4bf48ad9⟩,
⟨6178,0x6b274dd9a311883e41d00e106082f01600a904c022810e08003081400820370180080030011,27,0x43a4536835e0cc64b3c1068a8d2656476c15c92ec213e3ba8b15967827085300beb095a07d05f48bfc17f12fd25c94b9e9754⟩,
⟨6179,0x34dd9d10a00440100061028010406e030010007c022005,7,0x2094402865e014a18e04ad0657⟩,
⟨6180,0x6b2433c0f9070836417c0bb050027c10e061,3,0x3f18acc0d85⟩,
⟨6181,0xd91e9bb3a20b604001c40a004101800b004000f,16,0xe48226048183940720197840288122cd85b444ad0657129459e0bfc17f1⟩,
⟨6178,0x35939a407402d813008a04381840ae020,52,0x304860643d097b030445cacbde17bf259e607041998250c48608c1f4094a2fac022c047981f08940f8028b94b32c5659e058417d20ff8425c7301818303c5b44bfc17f115b21a6c3078cbf0a6014bc2798e1f03245fa47189609198633286648017⟩,
⟨6178,0x1ac907402d813008a04381840ae020,45,0x1498301022304370d9a16ae21fc440018217682e445cc8657170c2524beb17d33044005ca5996782d122c2084b8e6030306078b6897f82fe22b6434d860f197e14c029784f31c3e0648bf48e312c12330c6650cc9⟩,
⟨4247,0xd6483a016c09804501840ae020,42,0x13c828f170c5f5817717d319d6112828b981907be5f3cbd98e9d1d38608884b8cc929662c20279852f2fa432fc30785181cc06060c0f069b0a60387c0c90e312c12330cb6897f82fe22b6466517e9⟩,
⟨6169,0xdbf6b244620f907402e016e0b0054822810e036,12,0x289a24f0aeb93321e1e3f8c84f8eea2fd23f50ba4973d⟩,
⟨6169,0x36fdac9d3767444620f9074030416e0a9045021c082036,11,0x24ec787941c12381e8459398192e921ff09c20fd4⟩,
⟨6178,0x49423010e84001fc0fd07c83a016e0ad,5,0x144b27a25eccbdc97bf⟩,
⟨2351,0xd64e9bb34610007402f016e0b0054828011408703501840ae03601800b0040011,50,0x6d78d9a14b233045200a2f1d0c608850b865e2e7028b07e608052656029465d93aa0c483a2c9ef92d428622a3449792ec1fba58acb3c16f22ff05fc45841384002e112870f81922fac606473018182fd25f48a598ad9199438c4b048cc3⟩,
⟨2351,0xd64e68c1d00e106c82f016e0a9045021c0d406102b80c0040011,46,0xba4093b0fb83e1431200a528381d583d08b27125e56606c2930c2c565fe0bf887fc270853007ea044a2fbc5f58c0e17bf3032607c9930b0813b2362cbe914b3002e3980c0c0e1f03245fa4718960919862b646650cc9⟩,
⟨2351,0x1ac9cd203a013008a04381840ae020,36,0x26fe24bcc0c808f303e0f8028b8b080a5e5f4865f94c0264c27646c58e603030607834d85301c3e0648718960919865b44bfc17f12fd2425c30784f329662b646650017⟩,
⟨2351,0xd6483a013008a04381840ae020,55,0x5eec9a5148e293051344460d171b7836683468b5716c22d9c7098e18030421fc4400bb417222e645c317d62fa624bc7ea00172d125ae4584052f1bee4c984ec8d8b1cc06060c0f069b0a60387c0c90e312c12330cb6897f82fe25fa484b860f09e652cc56c8cca⟩,
⟨1327,0x6b241d009804501840ae020,42,0x13c828f170c5f5817717d30894145c67583df2f9e4dfc74e8e9c125e4c984ec909729803980c0c181e0a301a6c30785300a5e52ccb6897f82fe22c2056c8cca1c3e0648bf48e312c12330c6c584f3⟩,
⟨1328,0xd6482a013008b03581840ae020,5,0x2c60a141dd478f02f9⟩,
⟨1551,0x6b274de0f9074038415008b030815c040019,41,0x142628c85124a7f14562f605ea0830970e2e165c2480411a107860f90a8c0788051a0ae45c302c603fe0b342b2854a19743324b048ad92c705fe0bf897e91e3c0be485f10bf28da5300a598cca⟩,
⟨1691,0xd3781c40d406102080a4040011,2,0x201044a⟩,
⟨2351,0x69bf3a20a804582000e206a030815c092030,4,0x4f22e4415b8b99⟩,
⟨1551,0x6b241d00a804c01840ae020,51,0x7c00010d9a02501c54136025e05724020b8717b330064684a8c0b86125e46001f0069b0f921edc3f607882fa4145c28c860f1cc060606fb85300d2852ccb2f97f82fe22c2056c8cca1c3e0648bf48e312c12330c27990be217e5f4c86f852f⟩,
⟨2009,0xd6483e01d0098030815c040019,56,0x2b5649bca8a8d851d4a3a4814f8b8607c85f483ec83be145437fc6ff0dc310ae20c051f958730302be87168cc92fe02c2070f81921c6258246618d8b09e6433c78f10da21ba1ff09c2060f29660b3415c828d03fe58e0bfc17f12fd2152856c8cca0aca32e817c852f⟩,
⟨2351,0x24a07903841b00c90548244110086,5,0x11891d2446009c214b3⟩,
⟨711,0x1ac9ce882d811606102b80c4040019,18,0x41b82c7103622d0422882015b252cc6650e1f03245fa471896091986436486c02f9⟩,
⟨4247,0x12507e41d00e106c03581920a9050027c134096047022010c061,16,0x1d64414c83012dd1b042c9c891112115b252ccb9597b32eb65eb8bb117b1⟩,
⟨711,0x36a1ac9074032416c098030815c040019,48,0x30044ac02f384980988189084b8ea82e265c94bd99803058e3324a598e1f032438c466190cf217e5f4c1f017d2208e0a7c49795180fb20ae43078f1e2c12437c14681ff2c705fe0bf897e90a942b64665056519740be429784f3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨711,0x1b50d6483a0192098030815c040019,43,0x189084b84c409c812601db9802164c5c94728937f28920b1c823829f125e54606649609219e3c7885f90df0c1e0ae414681ff2c705fe0bf897e90a942b642b28cba05f214bc73394c00fb252cc66504f3⟩,
⟨4167,0x1ac9d3703a01c20a904c022c11005802b80e0040010,25,0x173a20a05c38b858945200e1e3c4e2029f07c85f48870160929663328b1c17f82fe25fa486c90da21b042f885f87fc⟩,
⟨711,0x6b241d0098030815c040019,31,0x5f486ff029f1bee24bc1639518170c411c3ec828d057207fc16685650a9432e8718960919862b6466516382ff05fc4bf484f31e3c0be4297860f⟩,
⟨2009,0x12503c81c20d806482a4122086,2,0x4979073⟩,
⟨2351,0x4942310fc83a01c20d806482d815c0a9050822010c061,9,0xead20a6412c6be0b2015b252ccb9e9737⟩,
⟨4167,0x66904942310a004001d00ba05802a414009e04c023011008003880e0030011,14,0x1fd8a8d09e44bb08761335208c2b649c214b32e3e5c94b9e9754⟩,
⟨4167,0x6b244942310fc84001d00e106c03581920b605482601160880388184070018,39,0x28a841b063b0c5a0fec2790a6d30042c988238624212e24bca5996782ff05fc4bf48b08219e436486d10be217e5f60be9051908620f803ec96090a2e5f4c86f8ad92e4a3aa0b898f1e⟩,
⟨4247,0x33740e10608284130018008803c01a00a,9,0xf60758279062425524b38be98519⟩,
⟨6169,0x359223108003841ac0c105e02e01600a004c022c10007102080e0030011,13,0x3fb151a13c897618022cf05fe0bf897e92fa6437cb929754⟩,
⟨6175,0x1bab12508c417a0a004c0258116061010006002200f,14,0xeb0624000444900478b2b25602b64a5990da217e5f4c86f8519⟩,
⟨4167,0x36a1ac912508c41f20e807083581920b6054826011607103080e0040018,47,0x20dc536881b072643281a183fb164e13c8c0c9802303e425c10a820d0572411cbd718032c5659e0bfc17f12fd22c2086c90d805f24e10be90519298052cc2188ad908940f803ec95182c12145cbe990df2e4a3aa0b898f1e⟩,
⟨2351,0x24a11883e41d00e106482d815c0a9050822010c061,9,0x1336208c24bc9c215182e7a2c80a598ad9⟩,
⟨2351,0x19ba12508c42200f907403841920b605702a414209804301840a0030010006002200a,6,0x84b8215041a0ae449794b3⟩,
⟨6169,0x6d4359223107c83a01c20d6064830416c0b005482601160880388184030011,39,0xce460803440c042d405fc105c2a0a5d8827910532f623698c01135b266c4cb499a8ead208c412cb4b17f82fe25fa478f10d92fa6437c9c217e121c05f4828c951808945c94b9e9737⟩,
⟨5004,0x6dfb6461f80d403e41d00e10648304152088,9,0x135e208a575c99b138c28a84e10a601518⟩,
⟨6178,0x1ac9ce887f01f20e106b02f016c0ae05601c40c204101b007c022005,10,0x41b881b014a6070b1597f82fe25fa4218844a⟩,
⟨5004,0x3592231074032416c09804401840ae020,58,0xf3036403ac0008c1117bb2f5e4e30323062421922c9859398192c984360be905192e565cf47541713141c52cc4ad10471bee3324497844a0862387c0c90e3119862b641f007d92a30582428b97d31cc0606028502c70c1e437c17c90d91e3c14bc279962b2ff05fc4bf48cca⟩,
⟨2351,0x1ac911883a01920b604c01840ae020,53,0x83703ae206c001034300f613c8c01181f042a083415c938c125e25688238ea82e265c94664962b2ff05fc486c90d805f25f4828c8df708622b6422503e00fb2546073018180a14183c78f04f31994145c16397d321be14bc70f81922fd238c4b048cc3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<97 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfa01f003d807a00f201e003b807600ea01d0039807200e2604c038181500de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040 else 0x303802e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a43046028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120601c047808e011a0230045808a011202200438086010a021004180820102020003f807e)) else (if page<4 then 0x1f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e9300c03a007380e601ca039007180e23040038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c30184030406000bf017c02f405e00bb else (if page<5 then 0x27004dc09b0135026804cc0990131026004bc097012d025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd01f803ec07d00f9 else 0x2ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b40564c04015802ae05580aa81543020054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139))) else (if page<9 then (if page<7 then 0x36e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc05f40be017b02f405e40bc0177 else (if page<8 then 0x3ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8 else 0x46e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f8)) else (if page<10 then 0x4ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c5ff4126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238 else (if page<11 then 0x56e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c0277 else 0x5f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3816682cc05960b2816482c8058c0b1416202c305840b0416002bf057c0af415e02bb0574425c15c82b8)))) else (if page<18 then (if page<15 then (if page<13 then 0x66e0cd819a833406660cc81988330065e0cb8196832c06560ca8194980c06500c9c193032506480c8c191032106400c7c18f031d06380c6c18d142f06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d02f9 else (if page<14 then 0x6ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338 else 0x76e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc8378)) else (if page<16 then 0x7ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb21300ee81dc83b8 else (if page<17 then 0x86810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c659869b0804100420003ff07fc0ff41fe03fb07f40fe41fc03f7 else 0x8e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435))) else (if page<21 then (if page<19 then 0x96412c425804af095c12b425604ab095412a425404a7094c6000c0a04a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b0475 else (if page<20 then 0x9e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3 else 0xa5c14b4543052c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a0614082808500303c13fc27f04fd09f813ec27d04f909f013dc27b04f514da13d0bff180d)) else (if page<22 then 0xadc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a0533058e23042990531 else (if page<23 then 0xb5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f else 0xbda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa1750a1c05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xc5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a50d430a06130c241844308060e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee else (if page<26 then 0xcd419a433406670ccc600c33286640cc6198833086600cbe197832e865c0cb6196832c97ff2378196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e else 0xd481a8c35106a10d401a7c34f069d0d381a6834c86980d2e32fc279892f0c1e1a5029782cf0a601a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f1817053e19f433e067b0cf419e433c06770cec19d433a06700ce619c8338866f0cdc19b4336066b)) else (if page<28 then 0xdc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1a5490606bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a5 else (if page<29 then 0xe481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e4 else 0xec41d843b006960ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d08c0d87410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c3930725))) else (if page<33 then (if page<31 then 0xf421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b987720e081dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b20763 else (if page<32 then 0xfc61f883f087e00fbe1f783ee87db0fb41f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a2 else 0x1048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e4)) else (if page<34 then 0x10c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c4130825 else (if page<35 then 0x113a227044d889a30341f94c0589301132226044b8896112a2250449889211222240447888e111a22304459801111422244440887110c2214442088311042204440087f10fc21f443e087b10f421e443c180910ee21d843a887410e621c8438887010de21b84ef086d10d821ac435086910d0219c4330865 else 0x11be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846008bf117c22f445d88ba117222e045b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f1486)))) else (if page<42 then (if page<39 then (if page<37 then 0x123a247048d891a1232246048b8916122a2450489891212222440487890e121a4c98486090b12142424c050908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e0 else (if page<38 then 0x12be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c8498892e125a24b0495892a125224a04938926124a249049189221242248048f891e else 0x1340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c50988130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b08960)) else (if page<40 then 0x13be27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e20cbe138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134631c04d109a1 else (if page<41 then 0x143a287050d8a1a1432286050b8a16142a28505098a12302c28445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc60104f689ec13d627a84f489e813ce27984f289e413c627884f089e0 else 0x14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e))) else (if page<45 then (if page<43 then 0x153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e else (if page<44 then 0x15be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0 else 0x163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae415c62b885708ae0)) else (if page<46 then 0x16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c80c070efd else (if page<47 then 0x173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e else 0x17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e)))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then 0x183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde else (if page<50 then 0x18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e else 0x193e327864e8c9c1936326864c8c98192e325864a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e)) else (if page<52 then 0x19c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199406486648cc6198a33106618cc21982330065e9818197832ec65d0cb9197032dc65b0cb5196832c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0 else (if page<53 then 0x1a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce3 else 0x1ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a262469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d23))) else (if page<57 then (if page<55 then 0x1b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70cc81ada35b06b58d6a1ad235a06b38d661aca35906b18d62 else (if page<56 then 0x1bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da1 else 0x1c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de1)) else (if page<58 then 0x1cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e21 else (if page<59 then 0x1d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e61 else 0x1dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a983ec8ea51d483a8c7510ea1)))) else (if page<66 then (if page<63 then (if page<61 then 0x1e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e181d1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee0 else (if page<62 then 0x1ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f20 else 0x1f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f60)) else (if page<64 then 0x1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f985fe87e58fca1f923f207e38fc61f8a60147e20fc31f840bec7e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa0 else (if page<65 then 0x2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde5ff07f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd else 0x20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c8251049209041188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c))) else (if page<69 then (if page<67 then 0x2136604884d1099212c425484a109321244244848108f211c423445e108c211622dc84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d else (if page<68 then 0x21b0331c86b90d621aa435086990d23004434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c42743ee109c else 0x222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b8876982121d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d9)) else (if page<70 then 0x22ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118 else (if page<71 then 0x232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac9158 else 0x23b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then 0x2432486090b9216242a4850909921224224840907920e241a482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d9 else (if page<74 then 0x24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a else 0x25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a)) else (if page<76 then 0x25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a else (if page<77 then 0x26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da else 0x26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26521b4c9941327264a4c90991932226424c8098f931e263a4c7098d931a))) else (if page<81 then (if page<79 then 0x27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a else (if page<80 then 0x27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b else 0x28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db)) else (if page<82 then 0x28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f864a943d287850eca1d1439286e50d8bfc9434286650c8a189430285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b else (if page<83 then 0x29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a4394852908520ca411481290051fca3f147d28f85feca3d947a28f251e0c08980f28ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c else 0x29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a)))) else (if page<90 then (if page<87 then (if page<85 then 0x2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db else (if page<86 then 0x2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa194b62a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b else 0x2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a)) else (if page<88 then 0x2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a else (if page<89 then 0x2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da else 0x2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a))) else (if page<93 then (if page<91 then 0x2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a else (if page<92 then 0x2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a else 0x2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da)) else (if page<95 then (if page<94 then 0x2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a else 0x2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a) else (if page<96 then 0x2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a else 0x5fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 31, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6175) : wantedMask i=outRhs i := by
  by_cases hh48 : i<3072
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
          · by_cases hh46 : i<2944
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · by_cases hh47 : i<3008
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
  · by_cases hh72 : i<4608
    · by_cases hh60 : i<3840
      · by_cases hh54 : i<3456
        · by_cases hh51 : i<3264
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
          · by_cases hh52 : i<3328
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
      · by_cases hh66 : i<4224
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
        · by_cases hh69 : i<4416
          · by_cases hh67 : i<4288
            · have h := outPg4224 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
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
    · by_cases hh84 : i<5376
      · by_cases hh78 : i<4992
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
      · by_cases hh90 : i<5760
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
        · by_cases hh93 : i<5952
          · by_cases hh91 : i<5824
            · have h := outPg5760 ⟨i-5760,by omega⟩
              rw [show 5760+(i-5760)=i by omega] at h
              exact h
            · by_cases hh92 : i<5888
              · have h := outPg5824 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := outPg5888 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
          · by_cases hh95 : i<6080
            · by_cases hh94 : i<6016
              · have h := outPg5952 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6137, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080) j)) : ∀ i<6175, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
