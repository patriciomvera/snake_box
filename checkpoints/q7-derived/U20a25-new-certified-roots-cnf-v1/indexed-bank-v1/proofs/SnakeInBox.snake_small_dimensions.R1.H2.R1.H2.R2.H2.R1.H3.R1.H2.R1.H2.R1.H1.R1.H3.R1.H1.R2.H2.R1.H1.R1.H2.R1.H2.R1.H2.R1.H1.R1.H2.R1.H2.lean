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
    let pair : Nat × Nat := if page<97 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060304b332880454200c070908025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,528) else (if page<2 then (0x3c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010102e9019d329b45090324070a071f0b02318a018008391f1806035b019d329b0e280f07291110160b0202a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070201872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c02018071103050700,540) else (0x31cd0283180b1a4b3014080336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040332c701af0f3a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d080304180602019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c106190305019d31913001901f110f0a0710010e0c0232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b060301e118060303338d03d8380319010408080231881f1c0445572907032eda02ae41202003780704048731e3042537410807080201872d02a52d32a8045c35080303c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e770408050900,550))) else (if page<4 then (0x32d5504f1f0139060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c0011f18040401c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a080201f832892010082f0a2718130a0101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c441c0c050600,599) else (if page<5 then (0x3860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a022eef02b33d43412e0603318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac097603020211070301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0714050d00,595) else (0x33d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080132a4200180410f0f050c33090131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706025a32f618081d52090a2709023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f08071907023193602067040333c6280f06220811070231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022eef02b35d2308392e070232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a064017050301b728081804023485120807110f06022e33e776060417060401ef010801bd2001b608120807120e090202a301af11030501da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050433f8300801a7040501c01f0811040302850804032d080724050900,619)))) else (if page<9 then (if page<7 then (0x1e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34b2042054111f070235a60b0107051c060233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403213f050700,560) else (if page<8 then (0xe0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a050306010181060b00,348) else (0x31bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e0240070400,594))) else (if page<10 then (0x348701bf02080720060201e1170106051b060230fe03d20f3a040301af1435030330df039b2908110503019d31a9724e2e0a060330fe03d20f32040430a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e040333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d201806022ef102a1382018070940031d100b0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d080700,571) else (if page<11 then (0x32a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d0701083802026201032018020230010310100202300103100808030140010320010304040220581e0206080120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f08071928080900,402) else (0x60010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f38018621050536ef1008070811060336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050430bf02b71001a8040501b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004027c0c05052e011f011e09025b32f5107e3b050333ef0f071208071917080230a403e102380710060234f20e0821040334e80a020501c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a06090302041806080131d92020090180070202030a0a000180010103ad0204084740090700,486))))) else (if page<18 then (if page<15 then (if page<13 then (0x2bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b030536da0c41030436da113c030433af02831805204b30070503982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a201010492010101800b0200,502) else (if page<14 then (0x180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d0209380c0800,405) else (0xc0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a010306380e0900,412))) else (if page<16 then (0x20040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b3374009050202e9019d2e31c2202009183f0a1708070d0101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f110701318c01800806290a201710090130a20390030710041559060a0e0b0131e1010431c3202001850c100600,555) else (if page<17 then (0x19d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f85048a020330b801c00197030320200202200103101010030133946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f1805035b019d5b31f63f0a0e070302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240040c110400,463) else (0x32fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09022001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118374020110600,493)))) else (if page<21 then (if page<19 then (0x4001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e08015b30b1018008380f1118080201f831d3470f2f03181d070307100a0d0101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b221040333c9071131070722302017070b0201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37041410140600,463) else (if page<20 then (0x3288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060134a57e070301171d0a080236a136072101190707020180350b350406060236f00906011c03012108014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f01051c160800,413) else (0x318a018d330f080a17070202be2e32cb437a1606025a33a7203e090a27100709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f0701121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b28060102f0435d230401019d2f8603a3077005022eac03a31003042eef02ea211f0927060303a310081f40050230a303a211081f310f1908012f85028b43250b370e083f0306080c021730e301a20204183f0a07180a0130a303a317086110060133e808230e100707290a090401f830910a2601af19110f10070a1d090901271008181300,555))) else (if page<22 then (0x33c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050133d970070f13050220010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f030320200202201808030133e15037030401f832a93d0a0a370602348859104e21200602328801c10711312d33201707190b00,443) else (if page<23 then (0x180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce2040190500,408) else (0x34c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e100501047c60041b03060137040a012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b051b0a00,468)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x21002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e11021d0700,508) else (if page<26 then (0x35aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f0404018731d101ff11070917501020090b0334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a000180010132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a071106014010101f0400,521) else (0x4008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070102a7328a080633050233e108480304319802c91f131e050433e140103704035b33c6100d2a050333e1500e29040333e9481f18040334a1100d200a0a3707010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806330503318a0180080533011f070232ac018047083505030180403f0302040602019d319101804045031807015b01cb2fe301c01f250401071020290c03318a01800e290a20060234881b023c5f200a0702173185018d0208290719070902018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b02051711013481120e100e29090126090235f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c10200800,588))) else (if page<28 then (0x328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a0403400315180307264008010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204028f2f8902d00b1802011b080904329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010531db010502043703032eef03bb020432880105020c2f0303202020030134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800818210400,371) else (if page<29 then (0x18040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c0102380802020404020140020225040003941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c84877030107070a070b150a07110e700b012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f06016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f04303032eef0390233704022f850104712dfe03bb03032eef03900204038b052b2f40210600,426) else (0x370920510612060133ad0704057b050233b80104329b0e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c03012d03802ef202b81b03130a0303010f0816032609011f0206091601041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b07050c260900,399)))) else (if page<33 then (if page<31 then (0x19d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010201b430a302f5022c050230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020332ff10020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c070102a731da200a060e290a2f09015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612280600,486) else (if page<32 then (0x8043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f02070731070134af020c640707020612090235a3070708040e2f07012d35b8020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080133d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab07090189280500,473) else (0xe010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020334d0010433f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030110043c290400,413))) else (if page<34 then (0x19e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e0102060468040240010230010204102d0300,417) else (if page<35 then (0x1f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d0131f320280f07090928080101f831d950470a05025a32ef071107060b08120d1807200d055a338e0613181f0a1d090901270c015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232f31b1040111621070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf040530e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160d022ed402bf0180402702050a08012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f03020408300800,612) else (0x2f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f08024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b8101804031030020231f201d429020c0c24070234a2093769040334ac3505051748171008012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78300500,430))))) else (if page<42 then (if page<39 then (if page<37 then (0x1b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb203957c0402712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea20203040310700,513) else (if page<38 then (0x4010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e0251360700,513) else (0x1010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e04370900,556))) else (if page<40 then (0x1fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070101b633c60906013069070235aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e0221080133e808401c260502080103022020370400,495) else (if page<41 then (0x19d309101c03f09010710055b0a0231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e200301329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060301f831e128480708100702200a0135aa20204811050301f807050c040301fb04080911050233d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c120f060233d401f8071110010e11080101ff03020c072009380800,519) else (0x2ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060133ac01043381067a030232fb4071063a0500,501)))) else (if page<45 then (if page<43 then (0x1b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c0202cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c043d0300,535) else (if page<44 then (0x2c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c0261907030707030609030826120604051848400900,550) else (0x140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b100716070132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b01f630d901887718071108410b00,512))) else (if page<46 then (0x10100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927070231d001f9180709020d08300749410c00,334) else (if page<47 then (0x33cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189200402081802021b02d1019903031b03cc021c040310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a01802012001020801020210020160200202701008470400,418) else (0x3201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e070110490500,400))))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then (0x200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030101db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330a3b4c0c00,453) else (if page<50 then (0x1f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf1402070f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e4d0400,409) else (0x18219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f30180030104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d71810030203510700,365))) else (if page<52 then (0x60200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070030fe03f4020133d8019a0201018001012eef02b33d43081722070106022003011c01d201f906051d06011c010135aa2020480e140601080103021010030135ad7e06010b0d060234d00f090a04011801021e020803010401011e0102180802020602020130e202e9018521040201f80106030401f90204111001570700349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c0408030106550200,381) else (if page<53 then (0x1ff0302040810060135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303708590700,383) else (0x33ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a01319c02ad18070902060729162a0b010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0a09021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e32490810600700,607)))) else (if page<57 then (if page<55 then (0x2d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c600600,343) else (if page<56 then (0x34b1092057040334b109710602066a070001800101019d31d930203f050132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02640400,378) else (0x2d34df02025b010334b301025b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108066a0700,373))) else (if page<58 then (0x34ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af09400402319902b0180707042d31080133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e10180700400,444) else (if page<59 then (0x2df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f35830180780400,456) else (0x2ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a200406018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f0703018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c080a01860900,537))))) else (if page<66 then (if page<63 then (if page<61 then (0x289083007080505070104010131e801e10f2116020f070301cf0107019f29110804042d31f202b8030e2a060107071f0b0202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a07110101870900,486) else (if page<62 then (0x1f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f050501870a00,499) else (0x2bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707180a01870700,473))) else (if page<64 then (0x2601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e01050502319802d00b18021c010203130a0102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9310e09071201870700,478) else (if page<65 then (0x19f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c30070401c0032d03042d32fb01df0305338701d0020501c31c1108040331c401b60a1f120504070402a5030801c107073a0107072201870900,487) else (0x1e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210f030601880800,590)))) else (if page<69 then (if page<67 then (0x1e107111038050302b1071110080729070301e1030c1504030d28080302d90f1217040330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f060302d80a07090f1907180802029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e0100807053c01880700,424) else (if page<68 then (0x22010102021b030201030830150a01019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e02023330070102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102cf031d031b0115070102bc1d38070f018a0600,469) else (0x408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124018b0200,387))) else (if page<70 then (0x30873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e0301200103100838018d0400,409) else (if page<71 then (0x33ab0104019d3290020431fa070920040101f0030c091b050301f30c0907140503030309090c0f1d1f080140010310021e030101f00f03060734060201f0030c091f1c060240010310041c0301400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c01900700,418) else (0x40010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a030330100202019d31e037092001910600,386)))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then (0x2ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c040801950400,405) else (if page<74 then (0x33ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090110010232812001c0071107190710090101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e1001980700,421) else (0x6d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718014001990600,400))) else (if page<76 then (0x1ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c0500,436) else (if page<77 then (0x1302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128019f0700,447) else (0x40010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1801a40900,346)))) else (if page<81 then (if page<79 then (0x2d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010333e0010310010302ba010402ab09020308200202021e0202041c020201ff0302131805025a30a402cb070817020f20090102a809030903211b070102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a80700100102080102024002012020020138081001a70400,446) else (if page<80 then (0x1f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f80106212f01a90800,407) else (0x2f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa020b0109050301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f08200701030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010503050410080f110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e01093801ae0600,407))) else (if page<82 then (0x2d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11110801328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050232ab01ff070a0709060302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7040301b30400,496) else (if page<83 then (0x21e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b052006012501fc030b010c040b1a090101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107050331cd01fc01021c0b01190101bb0a004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f80106110e022001b80a00,493) else (0x200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e3001bd0400,389))))) else (if page<90 then (if page<87 then (if page<85 then (0x2d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e010080701c50500,318) else (if page<86 then (0xe0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101801c90600,332) else (0x20204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806011110050133cc1c04070401040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d00700,331))) else (if page<88 then (0x34a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040401d90400,353) else (if page<89 then (0x29001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e50200,309) else (0x1db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200,278)))) else (if page<93 then (if page<91 then (0x1bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df02a90200,278) else (if page<92 then (0x18f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c202cf0200,280) else (0x198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b010101970101019402f90200,278))) else (if page<95 then (if page<94 then (0x6801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b0200,241) else (0x3701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b03c50200,218)) else (if page<96 then (0x19b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c03ed0200,239) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200,145)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6175 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6175, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1658,0xd6483a01920b604c01840ae020,57,0xa4c10a2295c4398a9919b422a87528eaa12f428bc6e28e6d29be4f0033d147828f45f643581718303c605c594110022024ea870b17fe2ff014a4a7294d908782be422a83e91d8a54f473f8cdc0a341abc79f06b119ce149c2a197f9220c1ab471f0ce6301e3940b178ce1⟩,
⟨1712,0x1ac9d4e87f03d81e00e603e41e00e106b03281920c1056028011804c,14,0xae794e32b304f80a7c14f9181a4c80602952a2ad03068a72953d⟩,
⟨2647,0x35921fc0f6078039819c07c83c01c20d60648304162098048022c0c205002080c0040018,25,0x1dd00040d3008d06b009fe43dc5a40b422ca259acc0f1817301e43fc8719104300e441cbfc052907d2149cbfc9106⟩,
⟨1658,0x6b241d00c904c01840ae020,59,0x43dc96b04ff06981ac0161021d042a0b047380a572f6a5f84bdf17912e965f60bea93a528da19e822a843c07d23b14a9e8ce515f25944c0f18171c7c3398728162f19c243fc18010e322081abc29397f9220c601c88397f80a52539473f8cdc0a34150c79f06ad301e536467386b1⟩,
⟨1347,0x35920e804c01840ae020,52,0x279c4e109b18ecd20d441b883997602eb05cd0b98972f205646c48d403e905300b041060bd617662ea033d14e51cfe441c66e17f80a4e1468294854327541abcbfc910621c8438c18011001e7c1ab43588cd929b2339c71f0ce6301e3940b178ce1⟩,
⟨1658,0xd64e7441900a8030815c050019,4,0x17500b543dd82fa⟩,
⟨1341,0xd64e7441900a8030815c040019,14,0x183053d059e1f5433d054215f2339c71f0ce6301e3940b178ce1⟩,
⟨1346,0x1ac907002a013008a030815c050020,36,0x3162e0c00c06a82fea2ecc5dd852717505fe43dd87b92d5e5b7c5940af91c7c33987280ce11bfa14f4bfc068e12e057a8673965e303c605caa58e7f0d5858bcc078543⟩,
⟨1658,0xd64e7472900c804501c40d406802080e806e029,18,0x19708201b721d3838d0138025e016810402df00300c10b42981e302e603c4bd07d5⟩,
⟨1346,0xd64838015009804501840ae020,36,0x5be0c14bfe17f90a4e5fd433d08bd0ce21f542a1053d2ff01a38b2f169e2dee6078c0b8b281c7c33987280ce11bfa25e84b815ea15f2339caa58e7f0d5858bcc078543⟩,
⟨1346,0x6b241c00a804c01840ae020,27,0x5fe03d3052905c60b405d406ae06001508aa58e7f12e01ab0af50af919ce5a14c0f18171c7c3398c078e502c5e33846fe8543⟩,
⟨1708,0x6b2415009803c81840ae020,28,0x2ff014a43cb04600faa127827708bd161c33a866e0cd714602be4673965e2dee5c10c0f18171c7c3398c078e502c5e33846fe8543⟩,
⟨1709,0x8003841820bc05c02dc16009f048822010e061,11,0x368481f0f482e665d30bbc9775262446a097d0f49⟩,
⟨1711,0x1f20e9070836417c0b805b82c814009f047021c0c2036,3,0x25046d215c4⟩,
⟨1713,0x6eaf53a19e070830416e0a004f823810e08003881a00c2030,6,0x62f88a8260645387a40fa5⟩,
⟨719,0xd6482a013008a030815c040019,71,0x378c3a40eaa1bb61daca3a0fa112b62544beb176c2e9c1ac435794410f5a24283568e1609d613b87a48fa525f41e6023003210f1e1df45d4005a021c037034a82cf040e0b5400c0ebc060846a0bfa8b1c0d1c5fd8bfc053d0aec156c66c965e303c605c5940af91c7c33987280ce11bfa5244a7294d919ce1508aa58e7f0d5858bcc078543⟩,
⟨1341,0xd6482a013008a030815c062020,71,0x3aa89878a9b2ef21730b9984a71dd418d862f86ad16ea13ac5c20b83061e062c02f005a2350006075e02c10d100fa4bfa820c17662eec2938ba8300e5fe43b687960f760be83dc88d70faa218041d843c12143364b3916af2e306078c0b8b2815f238f86730e5019c237f4a4894e529b2339c2a1154b1cfe1ab0b17980f0a865fe029482cf⟩,
⟨112,0xd6482d815009804501840ae020,54,0xbf094e22c6e5f544550d341bae36e43520b79170638c80c5889c17662eec5d4050100e0039c00c03042fea149cbfc88c02d5e5b7c5940af929ca536467385422a9639fc35617f80a520b3c70b08bd0a7a5bdcc0f18171bfa150c71f0ce6301e3940b178ce1⟩,
⟨1281,0xd64e9bc15009804501840ae020,53,0x17e129c458dcbea88aa1a68375c6dc86a402c22de45c1830f00bc062c04480182fea149cbfc8e32117622701410bb317762ea0b5796df16502be4a7294d919ce1508aa58e7f0d580b3c70b08bd0a7a5bdcc0f18171bfa150c71f0ce6301e3940b178ce1⟩,
⟨1672,0x6a741f20f007483841bc0db06803041780b7058029812208804381c40c2051,26,0xa059400262431704af95211f525de4be197962ed43128b99972f2aa63ba87a68c1a18be3090632949129ca27e86d511a8⟩,
⟨1672,0x1ac9d4ee6eb3460f907483841b20bc05b82c012208804381840ae044018009c04802000a0030014006,46,0x18a05f105d65b40451032e0e5459e86dc81bb0ed01d6835208930d10196031b06ad19b232e4b3596df16502be4a4894e529b2339c45e96f7303c605c6fe8e3e19cc603c728162f19c227e86d5076b1a1036906cf95be⟩,
⟨1672,0xd64ea774dd9a307c83a41c20d905e02dc150091045021c0c205702200c004e0240100050018006,44,0xeb219dc41014a206605f943ae8a6b237c2d2434415be1b4636906840ce52922552c70b08bd2dee38f86730e502c5e33844fd0daa2ff80c1816082672d0a6078c0b980f0fce2be46fe87bb2ff046a0a6c8ce7⟩,
⟨1711,0xd64ea741f20e106c03581820bc05b82c012208804381c40c205102080e0060020,22,0x55686772624515cbbc97d62fc25cccb9897302e5e55a07750c1a18be30906329817301e5244a7291a8⟩,
⟨1885,0x36a1ac907c83a41c20d806b03040e20610280104060027,20,0x2fc25388b1b95ad2faa22a86eb8db91c641da045788931650539445e96f7303c605cc078dfd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1280,0x1ac911882a013009104501840ae020,54,0x280177a2ede5cd0642075d0d100c3c02f006500b4099c5d381412ffe552c097801b1d7801c009c00182fea149cbfc97fc0fce1eec28097f80a520b3cb428e16117a5bdcc0f18171bfa14f473f86ac0a8638f8673180f1ca058bc67094d915f2339c6728542⟩,
⟨112,0xd6482a013009104501840ae020,66,0xbec8dd7117e1d3c3ad082006605f942800a6b2ad046f860d06af18481d743440ce51650150870b08bd2dee38f86730e5019c201c075e001b02702e9c0a097ff2a9639fc356162f05820194187805a29b20178133812f2d0a6078c0b980f0fce2be46738dfd0a8614f43dd97f80a520060bfa8527059e5fe4bfe0501⟩,
⟨112,0x6b2415009804501840ae020,18,0x73807000305fd429397f92ff8140429e97f80a520b3caa58e7f0d5858bcc078543⟩,
⟨112,0x35920a804c01840ae020,25,0x17f8057e14a41060bb305a02ea035586ae060001c0aa58e7f0d58336457c8ce71c7c3398c078e502c5e33846fe8543⟩,
⟨112,0x1ac904c01840ae020,31,0x14a423017f8093c13b85070b0e19d4335c5180e4c27704f300380dfd0a862ca066c981615f2339cb2f1704303c605c71f0ce6301e3940b178ce1⟩,
⟨719,0x359207902b80dc040019,19,0x1278511857308ca2700599965e2e086078c0b8e3e19cc603c728162f19c225e857c8ce7⟩,
⟨1280,0x353a1c8074036019208804381c40a204d,4,0x18be3c7460f8c9a⟩,
⟨1281,0x66eb34611c070830414203b010005002000c,4,0x6200ee81e017f9⟩,
⟨1341,0xbf02000fe076038817809e03e,2,0x6380a99⟩,
⟨1346,0x6b273461c007c83a01ac0c906082dc15008a03b01c40c005e0268104062028010005002000c,38,0x18e86150bf23a9496b131b261e5178755053d18be54b06a905010eda235c430083b11ba2428b359718303c605cbec03e9168051b4b17980f29ca54f46c317f90f72601c3dd97f8⟩,
⟨1347,0x33759770a003841820a1040010406e030,3,0x21e496792f4⟩,
⟨1672,0xd3787002000f007083381820bc05c02dc1600a004001780a0030,4,0x111c2ab49879312⟩,
⟨1707,0x1babcd265dc1820bd026808002800c,9,0x3180c2a17e475292d6297c2a20b35981e⟩,
⟨1347,0x6b274df9bacbb87001f20f007403581920c105e02e016e0b004502000c005e028010406e030,14,0xa9606881aa4150cb4f181e302e5f60a36953d2c5e603ca728d86⟩,
⟨816,0x6b273461c007c83c01d00d606483041700b705802a011408803881800bc04101b80c0050024010006402000c,48,0x72a317c1b6952c0c6c3c803b6850125e85744198130f29c656b47550ea5166a2cd02a1966b2ce46078bf097d50a001aac60d0f1c2f105f5cc0387bb2ff05fe43dc83e91680037000b8ebb2fb251b4a9e962f29ca3618c0b980f⟩,
⟨1281,0x6f5c0e204d02080b404800c,2,0x4230334⟩,
⟨1347,0x674429c14009b033815008003b01c40bc050023010406e03001600a0040016,13,0x4b40730248c1c0867210dc21943b6866912f4317cc0387bb⟩,
⟨816,0x1ac90740324150098045015c040019,95,0x16a83b6858d0bf221d031b11150f664c2cacc14a827ce35eca2c94e32b5a3aa87528b351668150c280952c1aa444985a48b4206601aac2a105001834601cbfc8f1c0f761ee41f48cd81704335816082c800c2016802d80f8007a0370bfc00170d645ed4bc417e11d760c0cb94174b16805f60beb97d52fb251b42a00ce52cbc59c8b49169e2d866078c0b8e3e19cc3940b178ce11af8513c4bd0af909a85394a6c953d1cfe0b3c4b80d8a19ce603c6c30070⟩,
⟨816,0xd648324150098045015c040019,10,0xaa583301cfe0b3cc07962f12e036280380ce7⟩,
⟨1346,0x6b241d00c90540260114079030015c062018,45,0x17791aa44c3c8e491a8297c131c1f48a2b19ac13b06840b310a4e37bc5090e162ff21e583dc88c20faa10f04850cd919ca605ca6c8d86289e25e8bfc0529166638f8673180f1ca058bc6708af9138025c06c50ce7⟩,
⟨1347,0x6b273a20f805401600ae037,18,0x409879613782728b82181e302e2ccc72618161c7c3398c078e502c5e338457c8ce7⟩,
⟨1672,0x6b244ce08003c81c4060029,11,0x22fc70c0e170f982038b7b981e302e603c4b8144f⟩,
⟨1346,0x1ac907c03a01920a804c02280ae020,55,0x353ca960c5f18dc18d83a4064a0ec63af06eb06812fea2cc429398071bde3858bfc87bb0f2c1ee434414e709622e0866b04ec1a10150c334854213802ccc726181615f25364b4f181e302e38f8673180f1ca058bc6708d8612e0513c6c5007019ce5fe02948330⟩,
⟨1708,0x2a01300900388104062018,6,0xbfc85270f720fa43ea843c⟩,
⟨1710,0x66e82800e1060828413008002080dc060018,4,0xa064b3c97a0529⟩,
⟨1711,0x359222d08003a01b00d6064830415009804502000e206002080dc0600280100060022005,25,0x50102621db403f838b18be3068046952c2a5432686a906ae0cd25944b4f181e302e603c6c307b9300e1eecbfc0529⟩,
⟨1935,0x8c423811007e83b41c20c105d02a014209804501c406002c0140080030011,21,0xc1a08a44fc404690da070e21d03b680a009fe18d896792f4002e3aecbfc87b9300e1eecbfc0529⟩,
⟨1711,0xd6488c445a1fc07c83a01ac0c906082a013009004501c40c004101b80a0040018,40,0x722317c046930b2a5832686bd8d520f1e52a0a5a00bf29c656b4a5f0eaa1d4a2cd459a06af07d2149cc0397f90f761ee4b28966b303c605cc0797f80a525394a9e8d862f6a005c75d86ac⟩,
⟨1034,0x1ac9cdd08b42000e806c03581920c104c0240114080038818008203701800a4040018,17,0x40b1168102864d03e91aa4149c35717f92d3c5bdcc0f1817301e3618bfc0529⟩,
⟨1034,0x1ac911684001d00d8064826012008a040015c0600290100060014005,31,0x207c3a7032e00b404e06dc8209100e389c205066919ca5364b4f097a15f21c680979685303c605c4b80d8a00e0339c71f0ce6301e3940b178ce1⟩,
⟨1935,0xd91e69045a0f006c035419209804802040e407102080dc0600290100060014005,19,0x1f0c0382151c50325410480ba052e0fa429396512d0a60784bd17f80a523a9459a1817⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1034,0xd6483a01920a804c02280ae020,66,0x4570c9a1c6e3c8080c02c11bb6082440397fd1c4e5ff0bfc878f1c645660a5a145928bc56b4a5f0eaa1d4a2cd459a040a0e3404bc35786ac002e5e20bf08ebb06062d00bec17d72faa5f50bec946d2a7a53942a10ce529b25a14b7b981e302e38f8673180f1ca058bc6708d86289e25e84b80d8a00e02be46738330⟩,
⟨1346,0x8003fc1c20dc06c03241820bc05b82a01300710300104062018,8,0x2f6a5de46bc130f239246a0356090a⟩,
⟨816,0x6b241920a804c02280ae020,60,0x2fc25388bd916011af637149858e160c6c1ab83cb064a11121a2033486810a8456b4a5f04c71ba439ac5158cd609d834205068b0e13802ccc2a18e4c2a9637f420517f80a520cc0672981629b25a14b4f1704303c605c71f0ce6301e3940b178ce11b0c513c4bd09701b1401c057c8ce7⟩,
⟨1034,0xc803841920a804581c4082031,8,0x21d00fb41e607a60faa10f04850f3e⟩,
⟨1346,0x1ac9cd1032412208b030015c040019,30,0x119849305822d2081390e9239246a0b2f181e302e25e857c97342e965f64a36953d289e552cb1794e51cfe0b3c4b80d8a301e53646738d86⟩,
⟨1034,0xd64832415008b030015c040019,41,0x10f725ac17ec2480233052c0f302a117f80f4c0b34205174b2e685f64a36953d2a96539473f82cf19ca5364b2f181e302e38f8673180f1ca058bc6708d86289e25e84b80d8a15f2339c79f0300⟩,
⟨1346,0x6b244ce07903881a8082029,5,0x7cc166625c0a2787d5⟩,
⟨816,0x35920c905402600ae020,43,0x552ca36953d1cfe1508beb1731204e47248d403e9052e0b0410487d513f81e9870b17f80a4e1468294840a2ff244181800f3e0660536471f0ce6301e3940b178ce11b0c513c4bd09701b1401c057c8ce7⟩,
⟨1034,0x3593a9d07402c0140091045021c10006002b80f8040019,41,0x53d1d54317c9878eea1dd05ca0b9a17d42fb21500a3697181c7c3398728162f19c2513ca728e7f059e53646c302c1007a25e857c84d41a10335866c00f8002e5978c0f1817301e25c06c50ce7⟩,
⟨1711,0xda86c8c3f010007c83d01d20e106c02e016e0800388178082037,9,0x9ab1bb63aa8b06146c29165c60c0f1817⟩,
⟨1034,0xd6482a013008a02b80c4040019,67,0x14f47550c5f261e3ba8774177a2e505cd0bea17d90d5e10287358cd819ac3420160847d00c203e001e80dc0d28385800b83ed2ff0231c3cc079b0f762e9c5d402d005f4240c46b87d508782374485165e2e306078c0b8e3e19cc3940b178ce11af8513c4bd0af906601350a728e7f059e25c06c5180f29b2339c6c30070⟩,
⟨1935,0xd6489283f80f906b02000fe0760300178060020,17,0x14e32b5a3a647528a9b131619b057c94d92d3c5c60c0f1817301e36184b80d8a⟩,
⟨2185,0x1ac90fc84001fe0d806b03401580a00488238110060,11,0x40dc9710d751af235e06c317342e505f64bda97d8⟩,
⟨2185,0x1ac9d4ee9bb3441f90e004001fe0f606c03581820bc05c02dc140098048822010e080038818008203701800a004800c,26,0x1e388650a02220c60d1114239c44b44448f5328821eb48da130f2d3c6078c0b980f1b0c25e8c02045e2ede5d2cbec945e⟩,
⟨2574,0x9283f20bd0500244110087,8,0x1dd02d2057c94d92fa85cd0b9417d9⟩,
⟨2185,0x1ac9d4ee9bb34424a0fc87001f20d806b0280130091044021c10007603881800bc030014009004000c,17,0x88928e83aa83c79817301e2be46be0970289e3628a7294d91b0c5f84bea8a0e⟩,
⟨1344,0x3593a9dd3766881d00a004c022810e05701800a0040019,48,0xf5a52a098794e32b5a3aa87528b351668222450717e12faa1500a368ce51c7c3398728162f19c2513ca728e7f059e53646c3069400b40184160803d12f42be426a0d0819ac336007c00172cbc6078c0b980f12e036280380ce7⟩,
⟨2647,0xda86c8c1f20f503881a0088024,7,0x1ca86e28ea52c0e58dcc0f1817⟩,
⟨2185,0x36a1ac9d4ee9bb34424a07c83d01d20d806b0280130091044021c10007603881800bc030014009004000c,13,0x177a11125f64357980f15f235f04b8144f1b145394a6c8d86⟩,
⟨1344,0xd6482a013008a02b80a0040019,66,0xa5407ad29c64c68bf0945e28e856b450717d51d543a9443e8b351668222452b8dfd0a80336066b0d0805820184032805a01f000f40b306941c2c005cbfc07980f361eec5d38ba805a01ef417d0ce52cbc6078c0b8e3e19cc3940b178ce1289e25e857c833009a8539473f82cf12e03628c0794d919ce3618038040a⟩,
⟨1034,0x6b24150098045015c040019,20,0x4820ac42b38ba8060c0b342a0040a2cbc6078c0b980f12f42be419804d412e036280380ce7⟩,
⟨1034,0x35920a804c015c040019,20,0x59a1f543d38ba805a00c002050af9303c605c71f0ce6301e3940b178ce11b1401c06738330⟩,
⟨1344,0x1b50d64e6e83f00f9074036c16009804001a00ae03b0100060012005,44,0x250e13fc27c86360620196469d85cb1bc626ac7550ddb28e851c44fc8e6d291c295c030805e00ca016857c966b2e306078c0b8e3e19cc35f0a2785292ff227f04b80d8a1b0c01c0a6c8ce7301e3940b178ce1⟩,
⟨2185,0x1ac9d4e84001b60d6058028012208703881800a2049,16,0x18963ba8bcb17342f625ed86bd15532ad055e860d0c5f175c2ec064d0d86⟩,
⟨1344,0x1ac9d37e6e81d00d9058026012208704001a80ae04901d8080030005,37,0x17342fb23ba862f854005822dd402a818b111256f86840ce52d5e6078c0b91a8300e27f070b09701b14361803814d917ac38f86730e502c5e338473f8b0119b22be4673980f⟩,
⟨6175,0x3593a9dcdd668c3f2100058024411008704001800ae03e,33,0x6590a7a270431b0eaa25f44c3c9890c5f1dd03ba8b8c181e302e38f8673180f1ca058bc6708d7c12e0513c6c511a829b2339c6c317d42e685ca0bbd17d9⟩,
⟨6176,0x6b2753a1e008003601ac0a003881800a2049,6,0xab40c1a1af02eb864d0d86⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1344,0x1ac9d37e6e81d00b004c024410e080035015c09203e01d8080030005,42,0x6bc1568239c30680c1028917040154c1002c1303e5ed4bec146d0a803394b57981e302e513c29491a8300e27f070b09701b14361803814d917ac38f86730e502c5e338473f8b0119b22be4673980f⟩,
⟨6177,0x1ac9d3783e41b20b0048821c0d406002b8124076005,46,0x19d0c1a1b9e554c5f90db918be312823e8b7916ea2e24030805e00ca0b04044818b00aa2224adf0d0819b23394b5796bc303c605c4bd0af92350601c4fe0e1612e036286c314d919ce2f5871f0ce61ca058bcc078ce1⟩,
⟨6178,0x6d43593a9d0fc03e41e80e906c02c012208704001a00c005702480f0076005,37,0xd742b303a944448c9a2a1625f80c596092bf03aa85c18cd62c1851b0357948b19ca2be4b57981e302e38f86730d7c289e46a04fe09701b143618a6c8ce7301e3940b178ce1⟩,
⟨6179,0x1b50d9183e41ea07203881a8092005,6,0xc80dc51d4a581cb1b9817⟩,
⟨1344,0x6b24150098045015c062020,64,0x1af055a08e70c1a03040a245c1005530400b04bda981f2fb06088c1198210a80006075e0e7f2fea2f5858089fc0a4e2ea0c038e162ff246a03b687bb0f2c1ee435608d711a81f54430083b11ba242866c8ce515f25364b57981e302e38f8673180f1ca058bc6708d8612e036280380ce706605fe0294840a⟩,
⟨6175,0x6b273a226707b82a010005702480c0050020,34,0x3b688400eb019c83a4098b1bc62de47550ddb28e851c4736944f12f438585eb07961cfe263c71f0ce61ca058bc67097040cd25a78c0f1817301e25c057c8ce7⟩,
⟨6178,0xd64e9bc1b60b0050024411008704001a80c005802b8124060005,29,0x155318be30686250b7511302e240c5888919ca5abcb7b981e302e601c4fe0e1612e036286c314d919ce2f5871f0ce61ca058bcc078ce1⟩,
⟨6180,0xd64899c10006a02c015c0920300168080012005,29,0xc9603161d205bc8763155436e43390334065c2100b4f16af303c605ca27897a12e02be46738bd61c7c3398728162f301e338402d0061⟩,
⟨6178,0xd64836415009804382000ae0300140080012005,60,0x2fc04a24a7192a125c43a9427f8a800c2019c8432876d304805d0a2087ab16902d24c1102c119ca513c4bd06690d5c5a78a6c95be1b0c39fc4c789701b1401c057c8ce72e086078c0b83e9019a342066c8bd617501eec1980e3e19cc3940b1787962ff014a4c078ce10a4e5fe43dc840a⟩,
⟨2185,0x6b241b20a804c021c10005701800a0040005,63,0x4a8494705032f6c352c6bd0174288255a0abd0f4d0f562d205a48c1a18be22245d70bb019340a08c1103e9019a56f86840cd919ca513cc0385272ff227f070b0bd60f2c39fc4c78ba80f765fe029483301c7c3398728162f19c25c1035707b9081425c06c50d8600e05a78c0f1817301e536457c8ce7⟩,
⟨6178,0xd6487f01fa0f907603841ac0c1,3,0x52d0ad694be⟩,
⟨2185,0x35920a804c021c10005701800a0040005,55,0x21c03b68db9109822a875298221c6422c045798202f6a5f84bec17d529162224c0f86ae0cd23394b4f16f71af81ee4c0389fc1b0c53645eb18231cfe263c4b80d8a00e02be46739704303c605c5d407bb066038583cb17f80a52102871f0ce61ca058bcc078ce1⟩,
⟨6180,0x7f83f41f20e106e036c1820b7,6,0xbf317e028c4538cae895ce⟩,
⟨6181,0x19a408803841820a104c01c40920410100060014005,8,0x42e0a6003e83e909fe46a09678527⟩,
⟨2185,0x6b24150098045015c050020,72,0x712023431b0c5f07d24c2caba07ab1af635e0c10131a304a5270bda97e12fb05f54a3e15be2b306090a2f14742b5a52f87550ea5166a2cd0444982300303af073f97f5131e27f02938ba8300e3858bfc87bb0f2c0be83dc8ce515f25364b289704303c605c71f0ce6301e3940b178ce11b0c35f04b8144f1b1401c067383302ff014a42050540⟩,
⟨6182,0x6b274dc0c804c02280e204101d00dc052018,9,0x17f50cf4149c40397f91c505ff0bfc0529⟩,
⟨1658,0x1ac9064026011408003901c408203701800a4040018,19,0x149cbfc97f5060a19e816c8bd6113e2ea0c1306692d0a5a78b7b981e302e603cbfc0529⟩,
⟨1344,0x35920a804c02280ae020,68,0x237c4c681f483ba016a149c2cb891a100e5fe4c130e281d32056c5d4149c29c6005c16d17e11d760c0cbea97d928f856f8acc182428bc51d0b1b95ad297c39fc7550ea515462ccc59a8b341d6019e8444854019ca5364b42981e302e38f8673180f1ca058bc6708d861af8513c4bd09701b1401c057c8ce706605fe0294840a⟩,
⟨816,0x1ac905402600ae020,22,0x16f87d51c3a441c3d303000a805fe0294840a06602be471f0ce6301e3940b178ce112e036280380ce7⟩,
⟨1034,0x6b2413008a02b80c4040019,30,0x160824120e63420baf13a51d6c3aec25213cc1cfe155816784d42c5e5364b2f181e302e603c6c3144f12f425c06c5007015f2339c198090a⟩,
⟨1344,0xd64899c3800e106c8324160098040015c030010,23,0xfa429391a82ff24c3ca5f0e2719aa2c684e50e4c2a7a3420670962f302c603c57c94d919ce33984b8144f⟩,
⟨1344,0xd64e9bc4ce0e106482e0152098045015c062018,60,0x1c6431fca5b87682b5a52f82800dd61cd628ac25b84ec18342cc46f789c013943c7073813a52fca5e284fe10c711905ff47138ff71e685fe475e052707d00fa4857054021964ee067294d92d245bdcc0f1817289e25e84b8090a11ba10f071f0ce6301e3940b178ce115f2339c2941807⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1658,0xd64e5d81f20e106082e016e0b005482280e4071035012406e010,17,0x9ee2fb23dc0c119000216246a000c0ebc07d25fd4a7293cc301e3858728162f⟩,
⟨2185,0x6b274de0d9058024410e06a030015c09203b,17,0x1821002e39fc4c78e3e19cc3940b178ce112e0362857c8ce72e086078c0b980f⟩,
⟨4270,0x21c0fc04001f20f407403041700b705802a4140037,4,0x26b627c04f71775⟩,
⟨2185,0xd64e9bc1b20b0054824411406a030015c09203b,34,0x4f9133726244d8ca6090ae2eea5d7875b08892fb242c48d40d7c289e5394a6c8d86279839fc4c78e3e19cc394067089701b142be46739704303c605cb17980f⟩,
⟨4270,0x1ac9cd282840d006002c015c09203b0100060020005,23,0x2e0c145058d011001682d5031401ba18dc1d912f415f25364b3596722d5e6078c0b980f1b0c25c06c50ce7⟩,
⟨6177,0x1b230fc07002000f907a03a01820b805b82c014007203880f0076037,8,0x12fc3aa87529474297c52384f71817⟩,
⟨2185,0x1ac9d37836413008a035015c062020,52,0x21b63fb89a8935b21885f54bec9821215c608c80000181d780fa044488c82ff2149c33d0bd61c2c513c485043c11a814a0a7294d9279839fc4c78ba80a8010286be0d861c7c33987280ce112e036280380af919ce5c10c0f1817066058bcc078d08⟩,
⟨4270,0xd6483e416e0a904c022810006b02b80dc030010,15,0xfa4858852727445fe44cc0b301c4e605c57c94d919ce4f30b17980f⟩,
⟨1344,0x6b274de098045015c062020,49,0xf9f21b63cbcafe935126b03c284db90c41d765d8cbfc97d5274a149ca3708890cf4385885713cc29ca39fc4c78ba80a805364b82181e302e36186be0970289e362803803301214237421e0e3e19cc603c728162f19c22be4673840a⟩,
⟨1034,0x3592098045015c062020,57,0x15fd1f0e131c9a990db279e33582760b3113803df07bf89ca1c985d8080017762eee5dd43478f701fee46a075e03e92fea27f02938e162ff238a0bfe05402ff014a420508e508782374485181615f2536471f0ce6301e3940b178ce11b0c35f04b8144f1b1401c06738330⟩,
⟨1344,0xdbf6d43593a6f07c83c01ac0c906082e016e0a90450180082030,41,0x8a0166838dc7528c5f20306088a9615fd27b630686a90f121e382d0879a13eb2f105f84bdf10cc1d765d8c86997d82fae5f54bea13a5274854f4b7b981e302e38f8a728d86279858bcc079807⟩,
⟨1202,0x359209802b8124040019,31,0x46c425910732ff25d78160830306080c14180824105a0159ca6c965e303c605ca27897a15f213509e60e7f059e25c06c5007019ce0cc0b17980f⟩,
⟨2185,0xdbf6d43593a6f07c83c01ac0c105c02dc15208a0300120082030,2,0x5d40540⟩,
⟨6183,0xd64e9b813008a02c015c040019,34,0x83991b12ebc0fa075b0ebb052c0b0400c0017048203e0a6c965e303c605ca27897a15f213509e60e7f059e25c06c5007019ce0cc0b17980f060c5fdcbfc97fc⟩,
⟨1714,0x6b274dc098045015c040019,77,0xea529502cd032408791d3245e894705de1c6e163432513720c6c3ea490115fd1fd448541f490691e243c4ca208296058243445a40b49168400f435904a41fee005c8588ebb2ec65dbcbeb17d72fa84e949d20cd61a10609c18317fc2cbc59c8b4f181e302e38f86730e5019c235f0a27897a15f2102826a14e529b236189e60e7f059e25c06c5007019ce0cc0b17980f⟩,
⟨1188,0x3592098045015c040019,50,0x64d03431aa4019402d0f1c168400f479a04a4002e5e2075d97d82fae4e949d20e162a7a22245d418070d6412c89e614e51cfe0b3c26a0ce51ca058bc67094d92cbc6078c0b980f19cc36186be144f12f425c06c5007015f2339c198040a⟩,
⟨1714,0xd64e9bc1f009804501a80ae020,58,0x7890f341d765d8cbdb0d812af854b062f8c6e0e901d8c6e295ad0d0237582638dd214562e0866b04ec1a102cc44fe0def1394385867294d92d3c3618a27897a08142ccc4e0180727702ea04c78e4c302c38f86730e502c5e33844b80d8a00e02be46739704303c605cc078330⟩,
⟨6183,0x6b242000ff07e83701b20d006482f014008003c81d80c0038,15,0x5f84bd914b81af439acae895ce144654e86841704303c605cc078d86⟩,
⟨1714,0x6b274de0f804c02280ae020,53,0x101e210657f4bc38f122f665d886bc0d52304e326879a15ad297c1ab8459851a135c33805978e270d644ee05d40ce529b25a78b7b8d86289e25e8198040a09482ccc4c78e3e19cc394057c9704303c605c4e00e4c302c603c670962f12e036280380ce7⟩,
⟨1714,0x35920f804c02280ae020,64,0x279e4ab87cc0fe42fc25d44bd917b61af63e94985884e0c6c20b4325145e1d7856b434084c71cd65fd45158cd609d8342059889fc0a4e37bc4e50e160d5c5fe471417fc0d6427005998e4c19ca6058a6c969e303c605c71f0ce6301e3940b178ce11b0c513c4bd09701b1401c057c8ce708145fe029484a4⟩,
⟨6184,0xa004401c20c10508260100071024810406e0300100060020005,6,0x2ff06370764609497a0073⟩,
⟨1658,0x6b272ec0f907083041700b705482280e4071035012406e010,3,0x46c41f4867a⟩,
⟨6185,0x4001f20f407903a01820b805b82c01520a5050022810e037,7,0x5f5486d89ee1fdc4d449ad9000⟩,
⟨6186,0x6eac2000f907a03c81d00c105c02dc1600a9050022810e08002080dc060020,13,0x67213162a2075509ee27445f64862182920005a78c0f097a⟩,
⟨6187,0x65dc2800db05d826c13008002080dc060018,6,0x2ff04fe0c6e4a849538527⟩,
⟨6188,0x6b241b6098045021c10006a02b8124040010,48,0xcd83a9475514a227445f94947182b02e851043df0b48169260a8c140ce515f25944b4f181e302e205c20514e52798608c00b8e162ff2149c33d06b20660513c4b80d8a1af836180380e3e19cc603c728162f19c2536467384a4⟩,
⟨6189,0x35920f9070836c1ac0c105b82040e2041,8,0x304856b47550ea5166a2cd0c0b980f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨6188,0x1ac9d37836413008a04381a80ae020,28,0x19a60b000b8cd917ac222470b040a066035f0684182d2b7c1ac8a278d8a1b0c01c071f0ce6301e3940b178ce129b22be46738ce5⟩,
⟨6190,0x6b274de1e00c404001b60d6064030413008904302000e206a0300160092030,14,0x6bd15682af4306862f8bae176032688d402821d660b046c31807⟩,
⟨1344,0xd64e9bc1b209804501a80ae020,46,0x141044d053c0fa08d89073305c0c14bfc85272fea5d78b8e97b61d783ad875d982c305a56f86840e3e0a501290a728d862798603c44485401c2c1ac82050330289e36286be007019cc536457c8ce71ca058bc6708ce5⟩,
⟨6184,0x1ac9d37826011408003501600ae020,52,0x16f222280c5889c113a5fe4c100527305019e80668cd92ca25abcb7b84a42798601c5eb08891c2c35f06728e3e19cc394067097b52fb04e9000b8ebb274a1500a27962f29ca1ac8a6c8d86066019a4b4f181e302e603c20509701b1401c057c8ce7⟩,
⟨6184,0xd64e9bc13008a04001a80ae020,58,0x9b70f121f523cbc71b9215113a5104c1010d116843ce8a2f14741d541e3c66c0cd630505bdcc0f18171c7c4f30c0388891c2c10286be0ce615f239406708ce52fa85f58bb797632fc25f54bda97d82748603c7fb8ebb274a1500b1794e50d6453646c30330289e36280380ce7⟩,
⟨1344,0x6b274de09804501a80ae020,41,0x10d11e745270a2f1474297c56607550ea5305a2cd459a18282fc23aecbeb17d5274a4e902a00e1619ca605c57c8e3e19cc39406708d7c289e3628a7294d919ce361803813cc0d640cc0b17980f⟩,
⟨6184,0x36fdac9d4ee6e81f20d6064830416e0a904c022810e06002080c0040018,36,0x722317c7f5008d2a583268a2083e91aa43c4c8688b422ec65dbc5a017d62fb05f5073813a520243cd0a9e9651303c605c74314e51b0c4f30b17980f002e3fdc29397f9⟩,
⟨1344,0x3593a6f04c02280ae020,54,0xa4e10d12b924c3cbeb177a28e852f89d395be1ce656607550ea5305a2cd459a1825113e2ea0c1400172ff2146871382ff0a80601c6728af92ca25bdcc0f18171c7c33987280ce11af8513c6c5040a09483a18a7294d919ce361803813cc0d640cc0b17980f⟩,
⟨1679,0x6b2416009804502000ae020,32,0x29821a3cc1510001af8513c29494e527981ac8198162f1d785fd429397f90d5c5ff02a0040a094825c06c50d8600e05a78c0f1817301e536457c8ce7⟩,
⟨6181,0xdd583ec1b60bb02080dc060020,7,0x19b07550ea5294c5294b4f181e⟩,
⟨6181,0x35920db04c02280ae020,51,0x19c8540082d1d4a02fca5117e5251c6094049144107d21efc8d88b4816921a3cc168ce529b259acb4f181e302e38f8673180f1ca058bc6708d86289e25e84b80d8a00e02be4673881706601028bfc05290d640060bfa85272ff25ff02a004a4⟩,
⟨191,0x359209804502000ae020,58,0x8930d6c222a4b8827f8404105a02fc5a4068f0d5c5a78c0f18171c7c33987280ce112f425c06c50af908145fe029480182fea56a8acc174b2e505f601f490b11ce63a1867285272ff25ff02a004a42fc25f549d393cc2c5e603ca7294d9066035f067395be304a361803806b2⟩,
⟨191,0x1ac904c02280ae020,50,0x9cb8f3a29385178a3a14be1d543a9459a8b34017e5f84bea93a72b7c39ccacc18251d785fd42938e162ff238a0bfe05402798539474306b22ff014a42520ce5302e2be4a6c8e3e19cc603c728162f19c236186be144f1b1401c06738330⟩,
⟨719,0x3593a6f07c02600ae020,57,0xd7b2f624c2c31686360c941a04357043c07d256b476284c7145633582760d08166227f06f789ca1c2c149c28d052917500b3c4e0098f16663930672981629b25a78b82181e302e38f8673180f1ca058bc6708d86289e25e84b80d8a00e02be467383301e7c5fe488300bf⟩,
⟨1034,0xd4e86402900e1058028012208b03401600ae049,10,0x5ba829218be0b048e80c9a205643a887190e4⟩,
⟨1188,0xd64ea773a397607c83841700b7054822c0d005802b812406e031,39,0x27c899b931226c65304c1097792fac5d80b9997310814293042e11a8106c0fa446a0860107610f04850af92d5e6078c0b8e3e19cc39406709100220243fca7294d919ce4f30b17980f⟩,
⟨1344,0xd64e9bc322100074036c1ac0c806082dc1600a904c021810007103501800b0030,10,0x839982e2f685d80b8f97342e645cc4b178ba8⟩,
⟨1679,0x1a6f04001c40d405802480c002200a,3,0xa0814c044d⟩,
⟨720,0x3593a6f06c82600ae020,48,0xa8010288d883e90d1e1ab82520bd62ff0149c28d052905a060b45d415be2a7a34206728af92d3c5abcc0f18171c7c33987280ce11af825c0a278d8a1e7c0c00bfc9106017e601ca7294d919ce361803813cc059e0cc0b17980f⟩,
⟨1344,0x6b243380e106b030413a08b,2,0x87b92d6⟩,
⟨1714,0x6b274de09802b80c4040019,39,0x8cc24802c1077e39c07628ba809645978c0f181712f425c079f0e860a805d2c9d282d0289e3628a7282cf066002fc6c3007029b23394485043c1c7c3398c078e502c5e338457c8ce7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1188,0x3593a6f04c015c062020,69,0x130f26d23aa83b5853d0968336066b04ec0948246862f8bd6149847405d4085c21d43b148d4083607d25fe0293851a0a521ac846b8860107610f046e890a2d245c60c0f18171c7c33987280ce11af825e84b80af91e7c440088090ff2ff2441805f98072798603cb9a177a274a0b40a278d8a2c5e539416794d919ce36180380330⟩,
⟨1714,0x6b2734624a10e87f01f20d604302000ec06002f00f0060020,15,0x18b43250eaa0ce41e3cb4f181e302e603c6c3144f12f425c06c50af9⟩,
⟨3699,0xd64892844221d07c83c01b00d606482b013808603b01c40c005e0180080032015,26,0xa8613db23dc47a0a7116372b5a5660752982d16681ac82fd84900942126cc0b980f15f2513c6c514e529b23618bdf17e1⟩,
⟨724,0x3593a6f04c015c040019,78,0x76910852c0054b09ed8d7229c458dcad695981d4a60b459a0c440d641ac030817f616840efc1f48e70052c0b041198e7319b0335816a0ec5175012c8b2f181e302e38f86730e5019c225e84b80af91e7c43fc18010e32208601c74317812fa85e44bdf17e12faa5e20beb97b52fb04e90c0785402e964e94168144f1b1458bca7282cf066002fc6c3007029b2339c67284a4⟩,
⟨1202,0xdd5e68c43a0e105b821810004101b80c004001d,9,0xeaa0c5a262c2ff06722d3c60784bd0610⟩,
⟨706,0x19ba08803841820a104c02400a00300100060014008,6,0x161021d04360fa429397f9⟩,
⟨1714,0x6a743c010007f83841b80d803881800a2011,5,0x157c18be360422a0c9a⟩,
⟨3699,0x6c8f3741c008003c81c20d8064830417c0bc05c02dc1600a904c02400f0050018008003000a,7,0xb0816093121ce05944c0f1817⟩,
⟨1714,0xd91ea7737424a0f007002000ff07e83c81c20dc06c03541920a904c02180f007103000f806002000f806002c00a,24,0x7120db062f8d3b2a5835ec6b90b421ce61ac81f48ec515f259c8c0f18171af8149cbfc94be28bc513c6c514d9⟩,
⟨706,0xcdd04401c20c105082600e2049018008003000a,7,0xb0814c044d07d246a029397f9⟩,
⟨706,0x1ac9d3782600ae020,68,0x722317c1b615741a7646c46bd930f1ae40b085d406b209b418b487e95ad297c56607550ea5305a2a8c59a8b34096413fc29482d409481500bda977a2e965d44bec17d4274a4e9016814e51d0c0b3cc038ce515f25364b289672303c605c71f0ce6301e3940b178ce11b0c25c0a278d8a00e0339c1980f3e06005fe488300bf⟩,
⟨112,0xd6482600ae020,46,0x2fd854009205d2c11993a5052c15b868403e913f81a4c29497f61c2c5fe04f28e1e220e0b08c0498051dac0c0079f00bf066025e8a2789701b1436180380cd919723394728162f19c22be4a6c8ce72cbc6078c0b980f⟩,
⟨191,0x1ac9d378364132057,21,0x98f175039309399283302c2be4b82181e302e36184b80d8a1b2838f8673180f1ca058bc6708ce7⟩,
⟨706,0x359223007c03601920a804c821c0ae031,45,0x130f297c131c5158b3119ac13b06f78e160a861e58bfc17f607d2353046107d508782428c0b897a16662be44e00e4c302c25c0b99173d2ef25cf87e4144f1b1449506c30d941c7c3398c078e502c5e3384a6c8ce7⟩,
⟨719,0x1ac908081e40c0057,14,0x6f78ce0141a58bcc0b980f29b233986c3097a12e0362857c8ce7⟩,
⟨720,0x6b243800f805802640d4057,31,0x4c3ca5f04c7145633582760b311bde272870b181724a83618a6c944f12f42ccc57c89c01c9860584b80d8a1b2838f8673180f1ca058bc6708ce7⟩,
⟨720,0x35921c007c02c0132057,23,0x4c3ca5f09ae165e0b40c0b8af924a83618a6c8970289e36286ca0e3e19cc39406738e4c302c603c670962f⟩,
⟨724,0x1ac911808841f00d806482640d4057,38,0xacf126b1af63714ad684c71ba439ac5158cd609d82cc46f789ca1c2c3394c0b92541b0c53644bd0b3315f227004b80d8a19ce5ed81678e4c302c365071f0ce6301e3940b178ce1⟩,
⟨706,0x1ac911803e01b00c9054026410e057,31,0x35e064d15ad11662cbc16a173b05843f206728af92dee6078c0b92541b0c5364a278d8a19ce5ed81678e4c302c365071f0ce6301e3940b178ce1⟩,
⟨706,0xd6483e01b00c905402280ae020,55,0x4c2c31b0d7b0c9456b434084b114562cc466b04ec1bde38583dc85430f2c19a434417f812145fd816817f52eea3af075b02c219ca5a78c0f181712f42ccc57c89c012e05ed885e144f1b1449506c314d919ce0b3c72618161b2801c071f0ce6301e3940b178ce1⟩,
⟨724,0xd64e9bc4600f8054826410e057,37,0x8b30a000b5060d090a2e763c707da8fc82dee49506c314d9289e601c05f978a277042745d4098f1c9860584b80d8a1b2838f86730e502c5e338457c8ce72e086078c0b980f⟩,
⟨724,0x3593a6f07c02280ae020,38,0x8349202246a4130829975e2e743ad816a109d27700b0885e0ba8131e3930c0b0af92e086078c0b926224a83618a6c8970289e36286ca0e3e19cc603c728162f19c2339c05f8070⟩,
⟨816,0x6b242000f906c03241700b70500264114087,8,0x1e2e5f64798954b1f9642f0c07962f⟩,
⟨1188,0x6b2446210006c02a011408702b80c4050020,49,0x5cc15361db42c686592ff018d84e097f625f43aa81f49312261e3ca89029053216e5de8b9f96722e306078c0b926224a836184b80fa3289e36286ca00700f72242846e843c1076218071f0ce6301e3940b178ce111ae536457c8ce7⟩,
⟨1201,0xd64e9bc15008a043815c062020,45,0x18b1706335835798231c2c31f86fe946d30405f64bdb04a411ba3394b5796f712e0601c0a68ba80660539416a00bf289e362892a0d861b284988a6c80702d0a6078c0b8e3e19cc603c728162f19c2005c57c8ce7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1202,0xd64e9bf3741c007c83d01780b004e024010005702480c0040005,39,0x3358066878f07d25f8443c89c12faa4be875509ed26244c3c66c8ce515f25a78931125412e0513c6c514e529b2339c6c30d9400e02f5844f96f7303c605c71f0ce61ca058bcc078ce1⟩,
⟨1202,0xd64e9bc4620a8045021c0ae020,58,0x30806720bf0262cbfc0eaa303e51d07ea8b49096460b47998f2a2b30481490190531fa042dc85d10c02ef45dbcb9f8ce52d3c25e84b80fa30f7205345d4033029ca0b5005f944f1b1449506c30d9424c453640381685303c605c71f0ce6301e3940b178ce1002e2be467384b1⟩,
⟨1201,0x6b274de0a8045021c0ae020,43,0x3aa8a360de33046375c70b089c113a22d043e946d30405f64bdb04b209623394b7b981e302e25c0c03801717500cc0a7282d4017e513c6c512541b0c365071f0ce6301e3940b178ce124c453646738070⟩,
⟨1201,0x3593a6f045021c0ae020,19,0x4f307df04b124a83618a6c944f1b14365071f0ce6301e3940b178ce119ce02fc03802d4⟩,
⟨1202,0x3f01c007e83e41c20c105b82c0132037,4,0x13da58dca5f1254⟩,
⟨1390,0xd91e7443f01c007c83841b00c105b82a0132072038810406e031,15,0x5304987946c1d5425f875284b20eda23503ea886010762428c0b9254⟩,
⟨724,0x1ac9d3782280ae020,52,0x28d8580c7550dc51bc6371c6eb8e161138227445a087d0adc60805d417f82a965fd8a3697f52eea4e94bec97b61d783ad875d84b129ca0b506728af92dee6078c0b92541b0c53644b8144f1b14365071f0ce6301e3940b178ce119ce601c05f8070⟩,
⟨1201,0x15009004301c4082031,3,0xf303ea843c⟩,
⟨1390,0x3593a6f07c02a00ae020,63,0x54b06ab8c5f2616489c63706380e9019283b1945e2b5a1a046eb04c714562e0866b04ec166237bc4e50e160f261e9834404b119ca5a78a27897a300e3cf88720b331380354c5d4098f12e0362857c9704303c605c1678e4c302c02fc92a0d8605a8365071f0ce6301e3940b178ce124c401c0a6c8ce7⟩,
⟨1714,0xd6483e01d00b00548264110057,15,0x41ccbb0177a2eee0b40a278d8a1b2838f8673180f1ca058bc6708ce7⟩,
⟨1390,0x1ac9d3783e00ae020,78,0x60d131f108c38c8abe040107d2317c2fa97f618dc1dc831b074810ca19283b186811bac131c735873b150a28ac5c10cd609d82cc46f789ca1c2c293070e86692050391c5a4090a0d6442749dc08170adc354c5d402cf1380263c5998e4c302c5a78b82181e302e498892a0d8629b2513c4bd09701b14365071f0ce6301e3940b178ce115f2339cc0380bf00e0440488302d4⟩,
⟨1034,0x3593a6fce808c4160091034015c076020,38,0x2d5058d0c703358878840a0bf05d44b9a0af92ce45abcc0f181712e0513c6c518072ff02ea06a994e50adc02fc92a0d8605a8365071f0ce6301e3940b178ce124c401c0a6c8ce7⟩,
⟨1202,0x1ac90fe07e01fa0f907083601ac0c105b82c0132037,5,0x177528ae12c8ad694be⟩,
⟨1034,0x3593a6f054015c062020,53,0x14c111d251b0a2f14741d5425f875284b22fca5f642050bd614982ea042e0d530f261e983bb84b111a81f54430083b12143394c0b8af924c449504b8144f1b1402fc79f1100220243fc16a14e50adc53646738d861b2801c071f0ce6301e3940b178ce1⟩,
⟨1714,0x6b274de1f903f815c060020,34,0x6bd95ad1a763a943c789c10cd82cd46728af92d3c6078c0b925412e0362805f94e50adc53646738d861b2801c071f0ce6301e3940b178ce12fc25f54bda97d8⟩,
⟨598,0x6b274de23106482a00ae020,69,0x45204ac0fa431b08790582192859a104c110c3a94902931b261e517875506b20d605ed4bf097be2f225f60bea94612306552c6a996512d3c6078c0b926212f425c057c9807017e440087f90e322084418a72856e08145cfcbb4977a21e25d4492a144f1b141500ba582d41b0c36500380e3e19cc603c728162f19c253646738ce5⟩,
⟨598,0x3593a6f11882a00ae020,48,0x230646649878eaa297c2cd444305fe0c9417e031c17f80f4c0b685d4025621e25de8bb497512d0a5a78c0f181724c449506c314d9289e25e84b80d8a1b2838f8673180f1ca058bc6708af919ce02fc038110021fe0c0016a040a⟩,
⟨598,0x1ac9d3782a00ae020,47,0x51b0b018eaa1b8a378c6e38dd71138227470b18200f262ea016d954b10fa51b4bec97b604ac10286728af92dee6078c0b925412e0513c6c51807017e0c0016a14e50adc53646738d861b2801c071f0ce6301e3940b178ce1⟩,
⟨1034,0x1ac9d37815c062020,72,0x5242e0c66b058d0b54293042e0bd6106c3874c1006362ff02ea0bfb109d05820efc1f4905910c020ec21e090a15f259c8b57981e302e25c0c038f3e2200440487f910627984e7c93117632f6a5f609d211092e68438c87210f12ea249502a0174b274a0958a278d8a017e53942b702d41b0c36500380e3e19cc603c728162f19c253646738ce5⟩,
⟨1712,0x4ce1a80cc03a01b00b80548280132088,5,0x1069240448d48261053⟩,
⟨3699,0x99c3800ff07c83a01c20d806082c0152099,10,0x91a91d826d248149879254273e5394a279262⟩,
⟨5276,0xd64e9bc3fc1fc0fd03fc1f20f607082f817408002b8140092030,23,0x57387450e9930445314a640e321c6e227044e8ce52dee6078c0b8e3e19cc603c728162f19c25394a6c8ce7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨598,0xd64e9bc0ae020,61,0x9ea23c4482c8fe96372b303a94c168b34293842805a40e7330402ea084e86b028bc51d075506b208145ed4bf097e62fb45de8bb197d82faa5f509d2939f27484f3012b14e50adc440416a00bf300e3394c0b8af924c449506c314d912e0513c6c50d9400e038f8673180f1ca058bc6708ce7⟩,
⟨724,0xd6483640ae020,51,0x5f887df876e297039ac4098dfd1c3821c84258a612ba256b4a5f0a2319aa26f050902cf13802ccc7528e4c13844a0c93e8d0819b23394c0b1704303c605c92a0d8629b2513c4bd09701b1436500380e3e19cc603c728162f19c22be46738256⟩,
⟨1034,0x35920f8054015c062020,34,0x79503e920a65fd8b9e0fa32ff05ddc3cd877005a01f54430083b0878242857c92541b0c5364a278d8a1b2801c071f0ce6301e3940b178ce119ce601012b02d4⟩,
⟨706,0x1ac907c02a00ae020,64,0x2ea25ed87f38d7b18be4c2c63706380e9019283b1945e2b5a1a046eb04c7174e28ac5c10cd609d82cc41610def139438583dd87a70f301ef43c106880cd2102816789c0131e2ccc7260ce5302c5a78b82181e302e49506c314d9289e25e84b80d8a1b2801c071f0ce6301e3940b178ce115f2339c12b02d4⟩,
⟨1034,0x1ac9054015c062020,44,0x1d5425f8a2f0ea51ec012c81f497e52fb25fd825217f80f361e9c3b808c711a81f54430083b08782428672981715f225c0a278d8a3008095816a14e5058453646738d861b2801c071f0ce6301e3940b178ce1⟩,
⟨1188,0xd6488c41fc0a8040015c040008,33,0x5f82ff018403dd86720412262c4cc0eaa2d3c6078c0b926224a83618a6c897a12e036286ca00701c7c3398c078e502c5e338457c8ce7060c095816a040a⟩,
⟨1188,0x359223105402280ae020,35,0x3f54a2f147409483ccc160982d20a656609018fa31fa042dc75d976f2e7e339457c926224a83618a6c944f1b1436500380e3e19cc603c728162f19c2339c16a02c2⟩,
⟨1202,0x359223005401fc0ae020,35,0x35ecad68d3b1d4a1e3c4e0866c19ca2be4b4f181e24a85394a6c8d862f6c5f9443e97d912e00b08a278d8a1b2801c06738e3e19cc3940b178ce10814605cc0782d4⟩,
⟨706,0x1ac911802a00ae020,32,0x1af65170ae7159828f85178a3a0eaa09645facbec97b619ca605c9311254289e362816a14e5058453646738d861b2801c071f0ce6301e3940b178ce1⟩,
⟨706,0xd6482a00ae020,38,0x1f4902b1c8e5fd814b82c12ff0082470f11070f4e439087184a42e680b082051816302e49506c314d912f425c06c50d9400e038f8673180f1ca058bc6708af919ce0c1812b02d4⟩,
⟨1034,0x1ac907c015c062020,32,0x2fec0fa4bfc1109220e43908718eb62e663eecbbc977505a010f04850af924c449506c30d941c7c3398c078e502c5e338403814d919ce095816a02c2⟩,
⟨1188,0x8c41b00b7054828013208a,5,0x10531e603e8c75d973f⟩,
⟨1202,0x1ac913383f80f2057,20,0x1358385866b099819aa3aa8b821718303c605c4b80b331c7c3398c078e502c5e338457c8ce7⟩,
⟨1390,0xd6484001fe0e106c03581820b7054826411408704001e40ec038,30,0xa7094a82b5a57e05158fa01bfa5104834976121aa3e64bb5173d2e74414c9c6938f1fee3cc07d98fa32c5e605cc07926228bc5f942521254⟩,
⟨720,0x1ac907c02280ae020,46,0xa5c14a82b5a39ac8688b4814562cc41680def1c2c5dd470e0eb81d6c15b8bf284a419ca605c92a0d8629b2513c4bd025605a80b085998af9138025c016784b21c9860586c50d9400e038f8673180f1ca058bc6708ce7⟩,
⟨720,0xd6483e00ae020,47,0x5ec46bd974c261643c431c064a2b5a1a045158b311bde272870b0e1e220e0b40259040a059e27005998e4c19ca6058b4f181e302e49506c314d9289e25e84b80d8a1b2801c071f0ce6301e3940b178ce115f2339c12b02d4⟩,
⟨112,0x6b240ae020,61,0x11de13d4428090591fd261e56607551637297c60b459a8886080810f01f485f82fec1928bfc10910c70441c35810f109485de8bb197512faa4e949cf93a42798539416802c205a809584bd144f12e049506c50d861b2849880380ce515f25364673969e303c605c71f0ce6301e3940b178ce1⟩,
⟨598,0x35920f807002600b0057,37,0xf371128150c7a4851a0e0e1b3c287854512e03618af507140e14389c64d08b31424336436b06c01c98605835e807015f253646738e3e19cc3940b178ce12dee6078c0b980f⟩,
⟨706,0x1ac907c0364130057,50,0x6ab8fa5153c1b5c3720e1c1c502ea0c13945e1380513c4b80d8a0dde56b412b0ce50e282248a5f0c9a11661af471f0e502dee53b47550a8e1424336436006c52e306078c0b8b1a1c986058670962f301e342067306d600e0536457c8ce7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨191,0xd6483e01b2057,50,0xbd98fbf1af4513c3cc0e1c2b9857386c50d86017e35886ca02c229da204c6fe8eaa193422fc54708b31c2e2c6058d0a121c983364c0b16f72e085c60c0f18171c7c3398c078e502c5e338438a06bd0dac1b00362807015f253646738d08⟩,
⟨706,0x6b274de24a08083e41b20a804c01c80e206a033018409c021,39,0x3af062683e92fea4c0829386cf2ff2554c3dc953c100e2ea060d08af113830b43760dce14ea3a94a7594392dee6078c0b980f0e281c2835e86d60d8653642a2841315f2317cc038db9⟩,
⟨720,0x6b242000f907b03d01dc0e706483181700a6,6,0xbeb937228f6552cc07962f⟩,
⟨724,0x3593a6f07f03801900a804c021c0b0057,56,0x2e6240e80e18fa50d9c30681608f490d9e5fe444d028117ac2ecc07388bb17505bdc38a06bd0a8a1c1c6dc8ffb289e40806ed89ab19b438584cc0c5f1518270475509702bd438f86730e502c5e33846c306d60d8a01c057c94d919ce5c60c0f1817301e601c00d8017⟩,
⟨706,0x1ac9d3783f81c00d9054026010e057,58,0x40387b9115e1b3c3760dce1fd429d4752976f2c6e511c9ba02d02a960b508100ffb2dee1af43618d08292238dc4cb0c5f300e36e4a388ddb1c2c513c16109ab19b42a304e08eaa0d8a5c60c0f0998302e25c0af506d629b22be46c300bf00e038f8673180f1ca058bc6738ce1⟩,
⟨706,0xd64e9bc1fc0e006c82a0130057,56,0xed64dcca89873d100e0b6c45d87b9060a5fe429397f51d783ae875d82c228e2376c6dc8c5f1c6e26ac70b0a8c1382265866d09981d545a14b8c181e302e38f8673180f1ca058bc670870a0d7a1b5836006c529b2342005f8970289e57a82a28d8615f2339c0381807⟩,
⟨1034,0xd6483fc1fa0f906c83241820b7,7,0x5164a9e154b301e58bca76145e⟩,
⟨1347,0x674446210007f83f41c00c105c02dc1500a004f8274122028,9,0x128e253452a0a2087ab26265de8a2f14be⟩,
⟨1347,0x3593a6f07e83801b20a804c01a80ae005,50,0x69a0c7d29c45f945c18e320a861b380c5889c0d9e5fe45eb0bb301ce22ec16f8ba8081458dcb5796df2dee6078c0b8e3e19cc603c728162f19c21c5035e86d61a1052444b8144f2bd4151457c87071b0c01c0a7602c2017e53646738073⟩,
⟨1390,0x11883fc1b60c105b82c41300910438184082021,13,0x12a1251c5298a2090da0d9846e08da0f6f0e145178ba88b48⟩,
⟨1390,0x11884001fe0db06082e016e0980438184082021,16,0x1fc84c2494d86370a4e1b341f4856e0e2a5de8ba887140a8a104c31d945e⟩,
⟨1390,0xdbf6d435920ff07c83641920c105b826010e07d0388184082021,28,0x116a38dc376137414e8373880f0ffb1b8a57f4b03947b2fb215b8a9e154b2c5e5bdcb88981e302e603c35e86d60d865244a761474⟩,
⟨1347,0x1ac9d3783801b20a804c021c0d4057,31,0x2de46dc818b03202f585d98ba80adc3a942a18e1615f25364b57981e302e38f8673180f1ca058bc67080701a1002fc6c3144f2bd4339c1610017⟩,
⟨1714,0xd64e7441fe0f906c830416e0710358184082021,11,0x348c20506ec112822d0b7b981e302e603c35e86d6⟩,
⟨706,0x6b274de0e006c82a0130057,50,0xa53128b2a784a68a2088bb21ae18dcbfc91b823682d2029386cd0e2a0fa0bfa97751d783ae075b05430d645178a7602c21c7c3398c078e502c5e338438506bd0dac3420a4880bf29b2513caf504130c761c1c29405451b0c2be46738070⟩,
⟨706,0x35920e006c82a0130057,70,0xe00b8e237c319864d0a6b115e22fc4100dcf065c11ec6ed8db90e9c1d843b5871a00bc016809c012f00363d247d280181d780fa4bfa82c10a4e201c10482da1c2c1b3cbfc87bb1c500c18bfe02c22d0a5bdcc0f18171c7c3398c078e502c5e338438a070a0d7a1b5836006c329b225c0a2795ea0a8a104c57c8ce72ffe1c1c6c30070⟩,
⟨1347,0x6d4359224a07c83b81ce0e006782a413008a0438078030010,22,0x86894411e743fa897f06370a4e0fa4858976f26e24dd0810149129b24f30b17980f28e24de8a2795ea⟩,
⟨1714,0x6b274de0e006c82600fe057,56,0x5820a045d9906e175046c4a8983e82ebc4dd075e0eb61d76150c9bd14711bb6317c71b89ab151827044cb0cda2e306078c0b8e3e19cc1af43628d080c7614a09e6180f1c2c42b816100bf0dac53643850545289e25c0af504131b0c2be467380701ca058bc6709807⟩,
⟨1034,0x6dfb6a1ac907f83e41b20c906082dc1300870388184082021,5,0xea50adc1028c0b980f⟩,
⟨1034,0xd64e9bc1fe0f906c830416e0a904c021c0e40710350184082021,34,0x9b70f122fa85d8c5c48e37291c4e88160818b113a608c1408bd617662ea02050ff7002e5abcb7b981e302e1af436b0d0829224f30c078e161ca058bca761474⟩,
⟨1034,0x3593a6f0700364130057,38,0x8d8931329820fa0bba93a21d783ad875d840a29d83aa835918171c7c3398c078e502c5e338438a14910a5042b816100bf0dac53643850545289e25c0af504131b0c2be46738070⟩,
⟨706,0x1ac90700364130057,29,0x6f91fdc3d248d88ebc07d25fd496b12fe0a4e1b3836797f92ff8102816104130a8a513c6c315ea2c5e2be4a6c8ce70e281c2803800bf⟩,
⟨1034,0x6b274de0d905b02a0130057,32,0x300584bfa92d60a4e1b382a297f91b142300a27870a113e2ea0a9e82c2017e38f86730e502c5e3384b7b981e302e603c35e86d600e0536457c8ce7⟩,
⟨1390,0x6b274de0d905402600c2057,31,0x600b097f525ac149c36717f9117615143850d08113e2ea0a9e82c2017e38f86730e502c5e3384b7b981e302e603c35e86d600e0536457c8ce7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1714,0x6b240b005702480dc032005,11,0x38426a165e303c605cc0786c000e02be4a6c8ce7⟩,
⟨1935,0x6b2753b9bacd184001c20db04f026012208703f81800b0057,38,0xbcc97b418b235e88e8157a1e9a317c71b8b890a7a2a64267065909b44b8831b06e119ca5c60c0f18171c7c3398c078e502c5e338438a06d60d8a01c057c94d9138225c06c50ce7⟩,
⟨2498,0x36479d113384001b60c105c02dc15009f048821c0e40710248104050021,18,0x9468174254e51043d58b480e2a5de4ba80f6f25f4227cb7b981e302e1af436b0017⟩,
⟨3285,0x6b274de0d9054026010e057,62,0x94787ab25661c54bf3177a2f625ed86bd089e30485738a2f14741d544b883c786e113840fa4bfc05270a521ac8bfc80c602b2051000b8ce52d0a1c503600d0829225394adf1807113e2ea0a9e82c2017e38f86730e502c5e3384b7b981e302e603c35e86d600e0536457c840a12e036282b70ce7⟩,
⟨5276,0xcdd84a0150071024810406e030,3,0xb683dc8305⟩,
⟨1034,0x3593a6f06c82a0130057,53,0x112d222435e838a929b26104be831b053625c44b5829386e20e1a5fe4a4e17f62fea5dd4ba317b61d783ad875d8cd512e036282b7040a17503394b42981e302e38f8673180f1ca058bc67087140e141af40380af929225394a6c8ce72a7a56f816100bf⟩,
⟨737,0x1ac9d3703e41c20d906b03041500980388184082021,56,0x1e8646f8b9a112a14d65f9460d0820304422881970a751b7201683b4075a04ce38c809c012f174e224c45780181d780b8440383e92fea1eecbff88b40a4e1b383838d9f08261bdc37785452d0a5bdcc0f1817301e1c5038506bd0dac1b003618d082a7a0c18bfc97fc⟩,
⟨1390,0x3593a6e08003841b60d606082e016e0a804c021c0c005802080dc042019,27,0x444889697471aae4a1cba692e225ac3e9497d129b261018c437186d70dc81c38bfc07bb020a14d8c0f1817301e1c5035e8017⟩,
⟨1935,0x6b241b20a804c021c0d4057,69,0xd4b22c61e3c62f8eaa18cc3268c1215ad115e22fc7528dcf0e5436e423e805e00ca0fa45d38209016a050440396f70e281b5836003060a4e5fe4bfe17ff304c1c28a9e871a025e005cb42981e302e1eecbfc05290adc513c4b80d8a05c256f8a7282c2292202fc6840ce5081438f8673180f1ca058bc67086bd00e02be4a6c8ce7⟩,
⟨1390,0x35920d9054026010e057,27,0x38a03c797f80a5215b8684149129ca56f84b8144f1b140b8420502c2017e01c071f0ce6301e3940b178ce129b22be46728ce7⟩,
⟨737,0x1ac906c82a0130057,31,0xa6429382092fea38703cd8ebc0adc25c06c502e12ff20c18bfe040a19ca38f8673180f1ca058bc670870a0d7a1b000380af929b2339c05f82c2⟩,
⟨353,0x6b274de0e106c81840ae005,30,0x53a8b79297c062c0b096af0d86342037b8bd6175054f405f88b40dde38f86730e502c5e1b5835e807015f2536467396f7303c605cc078ce1⟩,
⟨353,0x3593a6f06c82600c2057,43,0x41cc45c91b12ebc0fa075b0ebb0030005c0b082c105022ea03850d0829ca54f4adf13cc05c202fc2098d9f0a50151445a06ef058438f86730e502c5e338436b06bd00e02be4a6c8ce72dee6078c0b980f⟩,
⟨353,0x1ac906c82600c2057,27,0x5cccbb10f6d1f0646c475e03e92fea149c36797f92ff805846cf84130a8a2be4a6c8ce70e1401c016113cc05c202fcb17980f⟩,
⟨1034,0x12504001f20f407903a016e0b0054821c06e021,10,0xbec90c413dc60a480007170e281c28a4894d9⟩,
⟨1390,0x3593a6f06c826010e057,71,0x316060d0c5f1e6a3ca45d70bb01e2422b4afc0eaa28e252889d113ce2fca5e5cbaf928e251405d0c1594410f7c2d205a4840a2ff2149c33d18230d64031800b8ce52d3c1c28684149129ca56f840b93cc05c225c0a278d8a02c2601c5eb0e16113e2ea0a9e82c2017e38f867316f7303c605cc0786bd0dac01c0a6c8af919ce3940b178ce1⟩,
⟨1390,0x1ac9d378364130057,62,0x8bd129b09420efc31b822809a814bc29b05282fee0fa014f068f060a1c348d88b4820e660b8baf171d2f6c3af075c0eb61d7615b844f8ba819ca5978b7b981e302e38f86730e5019c21c5038506bd0dac1b000380af91a105394a6c953d2b7c0b089e602e1017e58bcc078970289e36280b08ce7⟩,
⟨1658,0xda86c8f37424a08003e41e40db05b82c0152098044021c06e021,21,0x110e22521b8436c90d62e8e501097d14552ebe48247f70f0b08141c5c57c87140e145244a6c93cc⟩,
⟨1658,0x6d43647a6e12503e41e40e106d82dc152098044021c06e021,28,0x259841a4ba397622e9a43047f2129b26104f3c36c06d90e1c4e349c791b1169219e857c87140e145244a7294d927985fe4bfe0ff7⟩,
⟨1935,0x6b274dc0f9070836c1ac0c105b82a41300890438180082021,42,0xafc1342228851c489f912624123e6888a144122f25db0ba39724272e42809c68d572e985d38ba6928725c44b587a412fa25364c2036c06d90e1c3cac7948f2f0e285244a7293cc2c5e603cbfc97fc⟩,
⟨1658,0x1b7ed64e9b84940f9070836c1ac0a904c021c0c0021,19,0x46c4387040a1c502cc070b067a0f1e605c36b0af929ca53649e6162f301e25c0a278d8a⟩,
⟨353,0xd648364130057,32,0xc6c14d838811b10a4e5fd838697f51d7819e8bfc97fc0adc513c6c5016127980b84adf14e505843394c078e502c5e338457c94d919ce1c2803800bf⟩,
⟨191,0x6b241b2057,11,0x36189418d9402c202fc71f0ce6301e3940b178ce1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨353,0x1ac9d3784041c00a804c021c0d4057,61,0x17f90a4e1ee41f488071f165e144578ba826de1bb0a388ffb1b9c0640810019e14ea376c6dc8c5f1c6e26ac54609c1132c33687528eaa29d653b0b7b9718303c605c71f0ce6301e1b5836286c3017e25c0a2795ea0a8a104cc0388ba0e0e361835e807015f2536467380171c2c3940b178ce1⟩,
⟨706,0x1ac9cdd09282000f907003601ac0b004c024410e021,34,0x8ef136113ec4804ad615f81cee56607d0946d1ede5f58bb5174c2eec5ddcbba87151f4a4bf836706cf2ff2603cb178af91b0c25c0a2894d91d0c1c5ca2795ea⟩,
⟨720,0x6b2737626708003e41e00b8054021c10007203500f0070030,34,0x45f8e371b9e0b40a38901e08f6376c6dc8a570ec21dac38d005e00ca04e00978209100e05643dc96852dee6078c0b8e3e301e25c0a278073002e3858728162f⟩,
⟨737,0x23105f02b815809f04e825811c021,6,0x94d114921b45d4438a070a⟩,
⟨724,0x3593a6f11804001c00da054026010e057,24,0x17760b505d414742a9651f0a35159819ca603cb1780bf28a2513caf508ba0e0e361835e807015f2536467397d9⟩,
⟨724,0x1ac9d378380150098048821c0d4057,44,0x13842ea016d954b28da0b50bec82e1237046d07a482c219ca38f8c078e502c5e02fc4b80073002e1b38bfc92fe1f4a1b3c168016111741c1ca2886c30d801b5835e94d919cc338457c8d8600e0513caf50ce7⟩,
⟨353,0xd64e9bc1c00a804c021c0d4057,24,0x7d20b5029397f905a005846708ce60dac1b00361854508265144a2795ea11741c1c6c306bd00e02be4a6c8ce7⟩,
⟨353,0x6b274de0e0054026010e057,48,0x2e6840e8bec8c1a18be3d243670f2c291053b06fe8c2418ca1b3cbfc8894133022f428788b41c4e0584b7b981e302e38f8673180f1ca058bc67087140dac02fc4b8054528a2513caf5180711741c1c6c306bd00e02be4a6c8ce7⟩,
⟨353,0x3593a6f07002a0130057,46,0x3760a75115a26ac66d0eaa29d8537ca3682db100e1ee418297f90a4e5fd4bec851a1d783aec0b088ba2e306078c0b8e3e19cc603c728162f19c21c2835e86d60d86536405f8970289e57a82a28af919ce1c1c6c30070⟩,
⟨598,0x1ac907c0380130057,8,0x19ae09587260ce12c5e6058c078d86⟩,
⟨724,0x6b274de0e004c021c0fe057,37,0x5431bb6317c71b89ab151827044cb0cda2e306078c0b8e3e19cc603c362863b300e3858857025602c21b58a6c870a0a8a513c4b815ea0826361857c8ce700e03940b178ce1⟩,
⟨724,0x3593a6f070026010e057,43,0x3fa831b94410a4e43441f48f3a21625dbcbeb13a527805178a3a14ec1d540b507fb9817017e18eca2893cc301e3858857025602c21b58a6c870a0a8a513c4b815ea0826361857c8ce700e03940b178ce1⟩,
⟨353,0x1ac9d378380130057,42,0x5d9828117762ea01608ec220e650e41f4175e274a3af075b0ebb05a8385885713cc02c238f8673180f1ca058bc67087140e141af436b14d9017e25c0a2795ea082614a02a28d8615f2339c0380256⟩,
⟨724,0x1ac907002600ae029,52,0x237c0b0853594eb10403a94197072a1b721d3838d006500b404e00978209100e3394b42981e302e38f8673180f1ca058bc67086bd0d80536405f89702bd409581830e280e0e0fa42098ebc00305fd429397f92ff805842a28d8615f2339c3850070⟩,
⟨353,0xd648380130057,27,0xb0837c91b10f760b507a48ebc07d25fd497f05270d9e5fe4bfe016104ac1c1c20985451b0c339457c94d919ce1c2803800bf⟩,
⟨598,0x35920f805402600c2057,7,0x22e838386bd00e02be4a6c8ce7⟩,
⟨706,0x6b241c20d003c81a80c0057,43,0x5388bf08e322f6422fc6bc07682b5a37583a00e6b124a28ac5988def1424385866c8ce52d245bdcc0f18171c7c3398c078e502c5e338438a06bd0dac1b00362807015f2536405f82cf138025c06c50ce7⟩,
⟨724,0xd64834015009804381e40c0057,32,0x1aae3e9454f06d70dc856b43cb0b2f05843394c0b87140d8a058416786880d7a1b580380af91c7c3398c078e502c5e3384a2f04b2289e3628a6c8ce7⟩,
⟨731,0x36fdac9d4e83c01c20d106482000f2030,18,0x6e008a218dc37bc70b0c1a18be22dc459952a2a583268b1796f7303c605c71f180f⟩,
⟨598,0x3593a6f07c02a0130057,37,0xd782f6c56b475d8b2f05a80b0816d8ba8131e25c01678d8a04ac3394b82181e302e38f86730e500e281c2835e86d600e0536457c8ce7017e05847261816301e3384b179807⟩,
⟨724,0x1ac907081e40c2057,17,0x8b319b81bbcb7b981e302e38f8673180f1ca058bc67086bd00e02be4a6c8ce7⟩,
⟨598,0x1ac9d3783e0130057,51,0x1b68bdb10d91af04e349c791b12b5a52f838a8b2f1c4e5de41610d5205b64ee05d413aa04ac601c67287140e141af436b0070017e0b3c4c789701c7c33987280af92e086078c0b945e0964513c6c502d41c986058c078ce12c5e0584a6c8ce7⟩,
⟨731,0x1ac907c02a0130057,24,0xa5215d0bfc07980f7609583440d8a05a8058435e86d600e0536457c8ce71c98605871f0ce6301e3940b178ce1⟩,
⟨706,0x1ac907081e40d4057,33,0x768116e37583a0092519342cc41610a121c2c3364b4916f7303c605c71f0ce6301e3940b178ce10d7a1b5836006c500e02be4a6c89c012e0362816a0ce7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨598,0xd6483e0130057,40,0x2f6c42c46bc0dfd0e1c3268ad688bf1c5022cc5978e181c2e0b0816d8256059e0b507260ce5302c5bdcc0f18171c7c3398c078e502c5e338438a070a0d7a1b5803814d915f2339c05f8161⟩,
⟨724,0xd64e9bc1f20e106c035818209104502000e206102e014008203c01c00c0052005,17,0xa7529be1da05a0154b112604e00a208072c5e5a14a7288b42dee6078c0b980f⟩,
⟨731,0x6b241f20e106c03581920c105b8244114041,6,0xa308b402a96603cb1794e5⟩,
⟨1202,0x1ac9d3782dc13e098048821c0c2057,43,0x316498191d02f32317cba78b75171238dc358818b113a2f585d402db19ca5abc38a070a017e095837988b40dde058471f0ce61ca058bc67086d60d7a01c057c94d919ce5bdcc0f1817301e601c00b8f49⟩,
⟨1347,0x6d435920f907083601ac0c90608244114080038817008203c,14,0x53a0dc51d4a5208a6f8b402a9658bcb88981e302e603ca4894e5⟩,
⟨724,0xd64e9bc150098048821c0c2057,54,0x3b6832e0eb436e425d897116f213ac5c200610112062c44e828117ac2ea02a1877c09641b3c3dc82d419ca5a48b57870a0d801b1436180bf04ac1bdc37987071c2c22d037781611c7c339836b06bd00e02be4a6c8ce72dee6078c0b980f1ca058bc6708017⟩,
⟨231,0x6b274de0a804c021c0c2057,53,0x17e12faa6088add8a5714ea376c0328e320ed009d04578893027004bc40387b92ff2149caa583e901ce0b5000b8ce52d0a1b0036180bf04ac151437b84130e0e385845a06ef02c238f867306d60d7a01c057c94d919ce5bdcc0f1817301e3940b178ce1⟩,
⟨724,0x36a1ac9ca483e41c20d806b030415009804502000e206a03081700b004101e00c0030010,7,0x22ecbfc85430a4e0fa0bfa8528⟩,
⟨231,0x1ac905402600c2057,48,0x2fc25f54c1114df14ea38c83ae8768115e224c09c08070f76039c00c0ebc05a8385845a070708261bcc37b86ef0a8a3394b4296f7303c605c71f0ce6301e3940b178ce10e141af436b06c00d8601c0a6c8af919ce02fc0b08256⟩,
⟨724,0x3593a9dcdd03e41e80e106c03581820b7054026012208703881800a204902080dc050021,24,0xf56445098909f922544b58a4586e10dc85f58bbd174b1a9e5eccbdb0c1a18be60805d70bb019341c50a4894e5⟩,
⟨1202,0x359205702480dc032005,2,0x2b386b2⟩,
⟨1390,0x6b274de1f907c83b01c20d806b030414009104001c40d40680300140092030,14,0xab40c1a1af0229044f18222f6a5f84bec17d5302e603ca729807⟩,
⟨724,0xd64e9bc150098048821c0d4057,49,0xde31d54375ca3614610adc38c844e089d05a8608c5eb014417500b6c67296852dee6078c0b8e3e301e1c5038500bf12e0513cc038e161ca058bc00b82d029ca0584a4882561b14039c36186c00dac1af40380af929b2339c6730ce1⟩,
⟨731,0x3593a6f07c83c01c20dc06c03581920c105b828013e08a040018007c030,14,0x447130b1a7654b064d0d7b1aa45ed4bec14612a96603cb1794e5⟩,
⟨720,0x6b274de0a804c021c0d4057,66,0xaaf8d4b18be0ea863702101b7230680440b6e03040a2444e089d17041134066829807d2149c2590bd617500b6c97106d80db20b50bfc807305a0005c66c8ce52ca25abcb7b981e302e38f8673180f1ca058bc67087140e141af436b06c00d8a1b0c0380af9017e5244a72825629b205844b8144f1b14039c6739807⟩,
⟨720,0x3593a6f05402600d4057,49,0x89e1af060889710e320dc4227038697f9304052705d4154b28c25fd4bf297d92f6c3af075d82d019ca5a14b7b981e302e38f8673180f1ca058bc67087140e141af436b007015f202fca72825629b205844b8144f1b14039c6739807⟩,
⟨720,0x1ac9d3782a0130057,40,0x2fb035486fe946c19342ea045f89981168227c5980e181c2e0b4067296f7303c605c71f0ce6301e3940b178ce10e281c2835e86d600e02be405f94e504ac53640b08970289e36280738ce7⟩,
⟨724,0xd64e6e83c010007083601ac0d004c02000e206002080f006e021,16,0x1d544c2c4d58a750dc234ecad692e21a6835e46bc1718303c605cc078714⟩,
⟨731,0x1a6e11884001820b805b82a01300910438104050021,14,0x3d6929a0e2a45247d292fa0dc61b5c37217f80f761c50ba8977a⟩,
⟨1202,0x6c8f4dc1e107c83c81e00e106c030416e0a804c024410e072035010406e021,26,0xa45960c14ae376c032871a041204bc16d8dfd28c25f58bd997b62d0a6078c0b8e3e0d7a1b00a4894e5060c38587280017⟩,
⟨731,0x3593a6e0fc83e41c20d606082dc150098048821c0e206a028010406e021,22,0x45518221b7238c838d08af025e201cbf082db2faa5f64b4296f7303c605cc0786bd0dac5244a728017⟩,
⟨731,0x6b24150098048821c0d4057,43,0x51b0b018eaa1b8a378c6e38dd7115e22c06fe946105b6326816a04b219ca5bdcc0f18171c7c3398c0786bd0dac1b0c0380af9017e539412b14d902c225c0a278d8a01ce339cbfe02d01c2c3940b178ce1⟩,
⟨731,0x35920a804c021c0d4057,28,0x7d2149c05a806b100e1eec38702db002e5a14c0f18171c7c3398c078e502c5e338435e86c000e02be4a6c8ce7060c5fe4bfe02d0⟩,
⟨731,0x1ac905402600d4057,24,0x532149c10497f50f363af016d8ce1301e339838506bd0d8001c057c94d912e036280738ce7060c5fe4bfe02d0⟩,
⟨231,0xd6482a0130057,37,0x148405a837f464d08bf133022d070c0e1705b65ff016809701b14039c67296f7303c605c71f0ce6301e3940b178ce10d7a1b58361807015f202fca4894e504ac53646738161⟩,
⟨720,0x6b274de098048821c0c2057,35,0x523045c05431f0646c4672870a0d8602fca4894e52798039c12b06f70de6385845a06ef02c238f867306d60d7a01c057c94d919ce5bdcc0f1817301e3940b178ce1⟩,
⟨731,0x1ac9cdd83e41c20d806b030416e0a9050027c13a087,10,0x94d07be1fc43fb89d292fa2c5e539440b92d6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1202,0x1b7eda86b274de0f907083601ac0d006483041520a004e8240114087,17,0x11251e3644509f597882e505d2c86997d72fb2404879a1491279858bcc0792d6⟩,
⟨731,0x6b274de09804381840ae049,47,0x22284b88b79031622744478bd62d245abc36013cc0de622d03778e3e19cc3940b178ce10dac1af4b7b981e302e603c00b896905b618dc31d86cd01ce09580b080bf0e28536467297f90a4e0fa416804130a8a2be46738070⟩,
⟨720,0x3593a6f04c021c0c2057,46,0x7f2129a25f85d446d090d32fb212c88090ba805b618dc29386cd07d20b4067287140e1402fca4893cc01ce09582a284130c76385845a06ef02c238f867306d60d7a01c057c94d919ce5bdcc0f1817301e3940b178ce1⟩,
⟨720,0x1ac9d3782600c2057,34,0x6f48a752bfa4efc9de17d91d760b4070b08b40dee1bbcb7b981e302e38f8673180f1ca058bc670870a0d7a1b58361807015f202fca72825629b2339c0b080e7⟩,
⟨731,0x1ac9d3782600d4057,60,0x103e21c0426088a1d4a1b68535982221a22d205a48e320814227044e982330402f584448e1619ca5bdcc0f18171c7c33987280ce10e281af436b0af92922601c4b817d621624f30bf097d52f6a5f609d2180f002e3aec9d2944f1b140b40a7294d919ce0584b1780bf01ce09583850070⟩,
⟨720,0xd64e9bc130057,34,0x64d02d41168389c16d97b52fb04e90a2789701b140b4067296f7303c605c71f0ce6301e3940b178ce10d7a1b58361807015f202fca72825629b2339c0b080e7⟩,
⟨724,0xd64e6e81f20e106c03581820a904c0184082021,31,0x48248ed148609f25d20bec948c20f03cac8588f8323623af01f497f525c44b5829386ce0c76182820985450e281c28a4894e5279858bcc0797f9⟩,
⟨231,0x6b24130057,42,0x89d0fee222a35b0ad512e225ac4be8acc06d80db219e88588ebb2e505d2cbec13a52748513c6c502d42ff25ff016813cc01ce539412b016119ca603c728162f19c22be4a6c8ce70e281c2803800bf⟩,
⟨353,0xd6482a00f2057,39,0x5ed86bc10bc193456b45d4079811662cbc4c78688059e0b0867296f72e086078c0b87140e141af436b007029b22be405f8d8612e0513c6c50d9401ce38f8673180f1ca058bc6708ce7⟩,
⟨598,0x8003e41e80d806082dc140099048821c06e028,10,0xa4597d813f25cf877010531e541ea49310fa3⟩,
⟨720,0xd64ea7737410006c03581820b704c824010e0710288124082021,13,0x6dd1a9e42e862f97b61760608064d07140e1449886c30d94⟩,
⟨724,0xd64e6e84940f907403601ac099048021c0c0021,26,0x8a486dd169235a485d070f2ea25660bec8f292418518482890bf301e58bc57c87140e144988a7294d91b0c3e8ca278d8a⟩,
⟨731,0x1b50d9187e01f20f407483841b00c105b81c40de06d,5,0xde31d54375ca361817⟩,
⟨720,0x1ac9d3782a010e057,63,0x45247948d690dba2d2482997b51fa242e838797512e7e5f60bea17d905b60b5044e089d05a00958c118e1605b4227c0ac8ba800e60cc07d1801719ca5a14b7b981e302e1c5038506bd0dac1b000380af9017e49884b8144f1b14539473f816129b2339c6c30d9401ce38f8673180f1ca058bc6709807⟩,
⟨720,0xd64e9bc150057,45,0xdc52c0e371c16d8dd71138227470b1820113e2ea0aa594612fb25ed875d82d0300e3394b7b981e302e1c5038506bd0dac01c057c80bf289e3628a728e7f02c253646738d861b28039c71f0ce6301e3940b178ce1⟩,
⟨1034,0x1b50d9183c81c20d806b030416e0a004c824410e08003c01c406e030,26,0x4550c9a1b8a35d8b038e7729c0522cbd997d81bfa27e4b9e173e2e76414477010531e544664c0b92621b28539473f8fa3⟩,
⟨1202,0x6d436479ba12508c43f00f907483841b0099048021c0e2021,24,0x1a76454079486dd0d5e2d2482990ba21801c3cba8973f0e281c2836b0af924c425c0a7294d91f46513c6c50d94⟩,
⟨1202,0x36a1ac9cdd09283f00f906c03581a0099048021c0e2021,21,0x6af2b5434ecacc0d791aec5ed8259180f0e281b5857c926212e0513c6c514e529b2361816a0d94⟩,
⟨1202,0x1b50d64e6e84940f906c03581a0099048021c0e2021,14,0x6bb0fd12f6a5cfcbec17d42fb212c8b17871429ca53646c30d94⟩,
⟨731,0xda86c8c3f00f907483841b00c105b81c40de06d,5,0xdc52c0e371c16d8dd7⟩,
⟨724,0x6d435939ba12503601ac09904381e00e2021,43,0x45246b48f290dba2d247e890532f6a42e838797512e7e5f60bea17d905b622bc4580c9a096437f416a040a2c5e5bdcc0f18170e281c2835e86d615f249884b814e51cfe603ca6c8d861f46513c6c50d94⟩,
⟨724,0xd6482a010e057,43,0x35d490610bf1bfa326845f89981168386070b8e1605a83e8c67296f7303c605c38a070a0d7a1b580380af9017e25c0a278d8a29ca39fc0b094d919ce36186ca00e71c7c3398c078e502c5e3384bfe02d0⟩,
⟨353,0x6b24150057,45,0x715233227ac1f41053052e0b0410497752e7438703cd8ebc1d6c0b50bfb97f9060c5ff016814e51cfe058438a070a0d7a1b000380af9017e4988a6c8d8612e0513c6c50d9401ce38f8673180f1ca058bc6708ce7⟩,
⟨706,0x6b240f2057,33,0xd78193456b44598b2f059e0b0867296f7303c605c35e8af929b23618bdb04a402c21c2805f944f1b14365071f0ce6301e3940b178ce119ce1c5003800e7⟩,
⟨112,0x3592057,24,0x2748539473f82c22fb212900b0944f1b1436186ca00e7017e1c2838a00701c7c3398a6c8e5019ce58bcc078ce1⟩,
⟨191,0xfe07c03b01d00dc06d034019a0c906202f816e0a604b024411c088043813006c006,8,0x2fa03058a92101c12bc0718bb78c00⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨231,0x1b2308083e01c00d905402600e006102b8104062020,73,0x17a303884918a791508017e3fe442d8aad1bfa34d060c96272c38199c3488ceb1e920b2808d02cb0c2013b827891ca0c7017902301805021c047002f001b0f781ef416080181d781df416702072fea1a3829497f62ba85fe046508cc149643d02df88eb252c167cb82169e2cd65978a6c8a30303c38f446d8e7f302e33941831807301401c06840eb0⟩,
⟨353,0x69b84960b6054010406c031,8,0x1032292c3e287c314dc1df44b508eb⟩,
⟨706,0x1b22125838016c0a804c021c10007903501840b005702080dc050020,31,0x36fc2600e151ba42494c0689b82d1860784ce965d2cb003ec26a180c0d1c14a4c0497f8300a1eec3de8ce119b232e4c03980a00e03cf800b897a⟩,
⟨719,0x12584601500a104c01600ae03801880a4040005,8,0x2ff0142409002ce060c601cc050070⟩,
⟨720,0x1b22d37092c1f00e005402600f005801b80a0040005,10,0xc0f0e7e01f6603029498092ff060143dd87bd⟩,
⟨724,0x1bd7d370300150098040016008203801880a4040005,10,0x46617f80b800480b4f165e2ff8167c94b14d9⟩,
⟨706,0xd9103801800b6054026010e08003c81a80c205802b8104062020,26,0x2df969d05d45c0cb7f07e51c2a6034c0f02d430186024c0287c50f861fac1610306002e167c4bd016129b2601cc050070⟩,
⟨353,0xd9103e01c00c005b02a013008704001a80c205802b8104062020,19,0x6024c0618051cfc5fc4c0f082a05a81f143e182d0058425e80b09807301401c000b94d9⟩,
⟨706,0x10107e83e01e20e806e03681a00cd064831017c0b7053025812208e044021c098036,5,0xbf2c4e587000d8017⟩,
⟨1034,0xdd5edfb645a6dd2067f73a010107c03801b80c406002dc1600a104c024410e07903801a80c205802b810406c020,60,0x12bc588c8ad176f017e3000ab78dc41c180b087fc885b1934374860c86670d50288c9528f4902340b2c30804ed09dc13c431c05e41bfa118034a811c01fc1198b8216df2d3c59acb2f181e060c601cc0500701d603cf800d929614603444aea14d919b26030c04980501b814a4bfc0017⟩,
⟨1202,0x37afb4ed9169b74819fdce803e01e20dc062030016e0b0050826012208704001e40c205802b810406c020,45,0x115b017e3000ab70ff91b88216c6e90c190cce288c9528f490234184027704f10c7017908e50dfd08c01a5408e00fe08cc5c10b4f166b2cbc01c000d929614603444aea14d919b26030c04980501b814a4bfc0017⟩,
⟨1347,0x6b2348023108083e01e20e806e03681a00c906202f816e0b0054027012c091047021c0c205101d00d805c028,23,0x307862f00bf281a586c8ad113622b63fe4427085b0edc601cc05001b002e1ef0c0287bd2e5040b4b9a0f2c⟩,
⟨1390,0xd2008c423010107c03c41d00dc06803241880c005b82c01500a104c024410e06102c015c0a204101c00d8050020,35,0x599809416990eee199c41c8543205a4a947a486100c4013c431c05e408c004707581296300a1ef4aea0a6e29b2037029497f80f76601cc050070002e6004b9a0f2c⟩,
⟨1347,0x359023108083e01e20e806e03681a00c906202f81740b705802a014209b048821c0c205101d00d805c028,14,0x7d28543252e44a08168f4b10b61ef0525980730145cd0ba28f2c⟩,
⟨1396,0x8c838018008003c81840b005702080c405e020,16,0x19b617945118a800c201a6c333885f14605b40b2c969c2e045970b6d965a⟩,
⟨1347,0x46210107c03c41d00e006e03401920c406002dc1500a104c021c0f206102c015c0a204101b00c4050020,23,0x1a4455688400a861db82ba169c2cb815b8758090a252c28c0aea08ca149629b83dd88eb29b2601cc050070⟩,
⟨1711,0x1a9cd36832015008003c81a80d206102c0104032005,4,0x140e04385d38a30⟩,
⟨1347,0x369c10107c03c41d00e006e03401920c406002dc1500a104c021c0f206102c015c0a204101b00c4050020,24,0x2adc300060c95fa183c407862f107e1f125e282a195d430186024c0287bd1e58232853707bb29b2601cc050070⟩,
⟨706,0x1bd6d4de74049623108c04041f00f107403801b80d0064831016e0b0050826012208703c81840b0057028010406c020,42,0x7fc82c227a430647520128023411c0b3309142db45b6481686a8254a3d2430804ed09e218e02f20460059804701831807301401c07581296146057505370e513012338406e05292ff0005c7961734⟩,
⟨1713,0x4641c00c005402000f206102c015c0a004101b00c4050020,21,0x6240d22336832c08400d501db8b6d969c2d2615d0b2d165c2cb028c053707bb300e602803814d9⟩,
⟨706,0x37adb4e08083e01e20e807003701a00c9062030016e0a8050826010e07903081600ae04101b00c4050020,41,0xc1918300468afd1666203c5b68aaa907e1f121aa0bca978f2f1413b42f202c208c0047035885431e583ac04850a302ba8232853714d930186024c0287bd01b814a4bfc07bb300e60280380017⟩,
⟨1347,0xd36832015008003c81a80c205802b8104032005,5,0xb0d0d5e0438c050070⟩,
⟨706,0x364410107c03801b80c406002a014209804381e40e006a03081600ae04101b00c4050020,34,0x16111ca2a9212c870a8e091c9e102848501610f7823285258a6e11d63940ad487b829b23394670980c301260142a185292ff01eecc03980a00e01ef400b8eb0⟩,
⟨1034,0x6eaf5379d012584041e20e806e03241880b0050026012208703081600ae041,25,0x1734180040f860c961c1e92046816586380bc80470b35965e303c0c18c03980a00e03cf800b95d40a525fe079611ca⟩,
⟨1711,0x19d012588c41a00b00500244110087,8,0x27a43d2c771903e2e8a5cd094b15d4⟩,
⟨1714,0x3591a9b0e603c41ca0dc068032819204c,2,0x60c0c19⟩,
⟨1713,0x2020f207883a01c00dc06203001500a004c021c0f206a03081600ae04101b00c4050020,44,0xbc8047008d06b12cd45b7860f06a00d6457e8634101e18bc555483f0f892f2a5e3cbc506af1c2a393c20511ca19c22428aea180c3012601479605430a525fe03de80171d60232853707bb29b2601cc050070⟩,
⟨1713,0x2020f207403801b80c406002a014009804381e40e006a03081600ae04101b00c4050020,50,0xab78c001b881abc6e90c9a1832288c2d9811a059613b427705e408c00470b8216df2cd65978c0f0e3b1c181ac4183090a1e7c167c51815d41ca03384c061809300a037079605430a525fe03de80171d60232853707bb29b2601cc050070⟩,
⟨706,0x2020f807003641800a804c021c0f207003501840ae04101b00c4050020,38,0x7049546303c1abc233152f1bfa1ac41610f2c0a860370c0608ca1a2214a4c0495082b4456a453715d42ff060143dc07bb0f7a33646729807301401c06840eb01214039c00b94d9⟩,
⟨1713,0x6eab58e11904001e40e006a030815c082029,7,0x1fb04010800140c2c346708a30⟩,
⟨706,0x10107c03801b20c0054026010e07903801a80c205702080d8062020,24,0x11985fe027b0120059c1ac4c04981e300a0b503f582c214605ff01831807301401c06840eb0002e167c94b14d9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨353,0x10107c03801b20c0054026010e07003501840ae04101b00c4050020,58,0x600056e183258702d9811a0596102827685e42a924728230011c01fc5b7cb35965e303c39f871e0e1501b8156cc060e4c1496232829498092a105688ad48a6e2ba85fe0c0287b80f761ef46708cd919ca0c18c03980a00e0242879f00170b3e23aca6c816101ce3ac068402c2⟩,
⟨353,0x8083e01c00d906002a013008703801a80c205702080d8062020,20,0x30126030c028e7e2fe2607841502d40f8a1f0c3f381610584601cc0500701a103ac000b94d9⟩,
⟨706,0xd9104041c00c0054026010e07903801840b005702080dc050020,31,0x3aa43459627150a3a9071d89b813725a70c0f165d2cb803ec728868e0a526024bfc18050f761ef46708cd91972601cc0500701d603cf800b94d9⟩,
⟨1034,0x1b2208083801800a804c021c0f207003501840b005702080dc062020,23,0x2330bfc04f602400b383589809303c601416a07eb05845ff01831807301401c075800170b3e4a58a6c897a⟩,
⟨353,0x4041f00e006c830015009804381c00d406102b8104062020,22,0xc04980c300a39f8bf8981e10540b503e287c305a010284bd016129b2601cc0500701a103ac00738017⟩,
⟨724,0x9282020f807902a013008a03501840b005701c00dc050020,10,0x511068e30125fe0c0287bb0f7a601cc050070⟩,
⟨1034,0x4041f00f206082a013007903b01c00d406102c015c08203701880a4040005,31,0x2a6c66d0a622e243aa475216fe2e081f944660e152ff053a8a7489d302401f785110e5130186024c0287eb19c2601cc0500701d60231046b8b50⟩,
⟨1741,0x6b1c2020f8079030415009803c01d80e006a03081600ae04101880a4040005,23,0x2a6c66d0a6211983aa875297182ff053a8a74981e0240380873f0a223018601cc0500701d60231046b8b50⟩,
⟨353,0x2020f8070036415009804381c00d406102b8104062020,42,0xa748e0e1d48393806b181e0484597806e005f09a81a3829497f810425ffcc0298090d9a3a0c205012f0f8a1f0c16a0e6d2c542368a2789702bd42d185a70b5011a823100b080171e7c338468400e7⟩,
⟨1034,0x34dc24b0540218082031,9,0x8cc2ff029b4bfb17f51d7843d094b17fc⟩,
⟨231,0x10107c03801b20a804c01c00d406102b8104062020,24,0x1d78441cbfa97f80a4e14a41670a22081458b4c0487e7300a1e6c76b016101ce0c18bfc97fc300e60280380d08⟩,
⟨353,0x7c030015009804001a80c205802b8100062020,36,0x145038541e8980d1cfc605cc0617022d126078c04965c2cb65960b2f1805059c15403de0a420a52600022f0a6e29545fe057b0ac815ea338466c8306300e60280380af9⟩,
⟨1741,0x1b23ce8092c2020f806082600e006102c015c040005,16,0x63417901af00ef1d4a59acb2f14e90ab8607871e8e7f302e037029497f8⟩,
⟨1754,0x6eaf3a00e006082dc16009804382000c205802b8100070020,35,0x5cc8bbc103e19342b787a492fa0b6613b48d483210c70179016084600d280d7807782072dbe5978c0f0306300e6028038059f21e84a5857c80dc0a525fe000b9451⟩,
⟨1808,0x1b4ed36e7402300f107003701880c104c021c10007903801840b005702000c4050020,42,0xab70dc4180030646e906a014461abcb6e97002a924728b45168809da13b88d48ba705820f282300694022a081c0628306300e6028038090a21e84a58aea0af930186024c0280dc002e157029497f8⟩,
⟨1808,0xdd569b73a010107003701880c104c021c0f207003501840b005702000c4050020,22,0x5118ce31cce5c087548ea42cb8597838814ea29d2385471d980d1d603944c04980519c2157029497f8⟩,
⟨1808,0x1b22d36e7f73a010107003701880c104c021c0f207003501840b005702000c4050020,20,0x12d603ec36d181e0e201570758090a002e6024c0285292ff0292c53714aa15f2601cc050070⟩,
⟨1808,0x2020f8070036415009804381c00d406102b80c4050020,51,0x5d1cb9811151ed244a896b03c10bf60fa430e844f18321acc35006a719b43aa875296df29d453a4c0f09701c0439f816807102a105688acb86cd30185fd8c0495d42ff060143dd87bc0f7a3394c03980a00e0242857c816101ce3ac06840017⟩,
⟨1856,0x1b2308083040f207003501600ae029,10,0x515880219bc53a43fb8e3d302e338475807e8⟩,
⟨1885,0x3645ac708c82000f207003501840b4029,12,0xfd8200840007f314503854c0687e8303c5978b81165c⟩,
⟨1935,0x6c8b3a009804001e40e006a03081600ae04001880a4040005,31,0x26f80dc0cde00d2012467583d1084c60243ae97022d125a08b3c965c2cb6596002f81200a5229b8bfc0ce119b20c18c03980a00e02be400d87e8⟩,
⟨2185,0xdd584041e20c103c81600ae038,10,0x5118ce31cce3aa875294ea29d23ac0b82181e⟩,
⟨2206,0xdd5eb1c2020f806081e40e006a03081600ae029,13,0xa28101038304449704303c336475807e81ca058b43a00ce1⟩,
⟨2232,0x6eab58e07903801a80d2029,4,0xfd8200840007f3⟩,
⟨2233,0x2020f8070036415009804381e40e006a030815c062020,61,0x17472e6044547b4912a25ac13fc30e8c190d661a8066d16dd1d523a90b811704145022e0a7514e91c2a38ecc06889e07d25688211959709ec149c1678121059c1d747289809300a5ffc3c787400fd0338466c8ce5060c5fe4bfe1807301401c0485059f252c2be40b080e71d60342000b8710⟩,
⟨2234,0x6eac2020f8070036415009804381c00d406102b80e0062020,54,0xba39730222a3da489512d609fe187460c86b30d4033687550ea529d453a4ad10e022b2e6030c04980507d25ffc21197f809ec149c09002cf02420b38b6f965e303c339418317f92ff8601cc0500701214167c94b0af902c2039c7580d08002e1c4073f88b9⟩,
⟨2234,0x2020f8070036415009804381c00d406102b80e0062020,49,0x17472e6044547b4912a25ac17ec30e8c1b0d661a8066d16db1d523a908d4965a2cbc0fa409017f62ff05ffcad118052b3253a8a7498092baa383822f980c3022393873f08ba19c233944850af902c2039c7580d08002e1c4074188b9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨353,0x10107c03801b20a804c021c0e006a030815c062020,53,0x17472e6044547b4912a25ac13fc30e8c190d661a8066d0eaa1d4a5b7ca7514e9303c56887010e7e2b2e6030c04980507d21424bff84232ff013d829385290a4c154045d0e7f11721c4067297f92ff8601cc0500701214167c94b0af902c2039c7580d08⟩,
⟨231,0x8083e01c00d905402600e006a030815c062020,28,0xeba39f8c0b981e2cbc0b38c06052730125fd4c028ebc0f363b580b090f4252c2be40738cd9060c5fe4bfe1807301401c06840eb0⟩,
⟨353,0x1a6e06002600c2021,5,0x6d015ea5364bfe0707⟩,
⟨1808,0x4680c205a01d0084036019,3,0x168429b8530⟩,
⟨2233,0x10481f40f2038019009003a005,2,0x23800dd⟩,
⟨2234,0x215108882440a08003f81f40f206a03401780b005702000d80620290108060020005,32,0x1b0017841d0db000920ba85c381bb10c6133054c84d60b6e0eb045c891419c233641831807301401c000d812f0fd059e4b4105ca0b3e2be46719712⟩,
⟨2235,0xbf02000fe06102b80dc06202f,3,0x261c42f8863⟩,
⟨2234,0x375210107c036413008703c81c00d406102b80c4052021,79,0x40a4796112a239e4b585d38c1909fe052461685ae0dd829dc7a5883a1078216c17508bb11741c4052585ca19c6336873396ac2d045c30b2f97121d523a90b8117012dfe5bf8b820a2829d453a470a95a2240e22e0704980d2b2e58b444f07400fd0338466c8ce5060c5fe46840eb00e28105c35f17fe30186024c0297ff0e0e167c37f070515f21af40b097fc300e60280380017⟩,
⟨2498,0x1e20dc06a83341780b00500274122087,5,0x1747222a5cc08950f69⟩,
⟨2515,0x1ac8d4d8998496160070033010007f03e81840bc058,4,0x18c230807538c19⟩,
⟨2880,0x1e20dc06a83341820b00500274122087,2,0x4e112d6⟩,
⟨3285,0x1c107c03801b40d906682e81600a004d8260122087,8,0x1ec64914b9997a22e805de4bbb9775⟩,
⟨3292,0x1babda703f81f00f107003641aa0ba058026010e08003e81840ae04001c00a4042019,63,0x1246ef876504de188c6df883901b220c05440ade19aa4be831b05fb1680274cb4b89162cc6598438814510b9425a84b804ee09a8037014d00680a6e14c066c83061a101c50385180c30126014bff870702c2167c94b06fe0e0a2be4bfe1807301401c009780172b445978b4296df2e30607866d0eaa⟩,
⟨3302,0xd6467442c00f807883801b40d906a83041740b0050026012208704001fc0fa06102f010006c018,36,0x2ed4256c81a0ff91e584f545d393ec28882ed056f05b31f4a4be87a484ff0a4833545a0145113a625a84b817f91a106014bff95a2149613d894b059f15f25ff0c03980a⟩,
⟨3303,0x1b4ed6469b42f816009403c41c00dc06d03101820b0056024411c08704001f40d806102f0160078037014808403a01b,31,0x1ac8610155518bc3e24bc397912f165cc4b981034208055247960ba7027a1d446e20dbf1ba6326853b85b30b5c1880c05071430186024c028017⟩,
⟨3303,0x1b4e07c03c41c00d904c021c10007f03e81e00c205701880a4042018,61,0xdd314ee36e86168b871832133854c8b4009ac16dc27f83ac19ce20e841e0f4b27c2208042d88bb1382339852584f619b25fe4684090a0e28105c35f17fe0b3e4a5837f15a22a10565c73f8ce50e0a2be435e81612ff8601cc0500702d0a5b7cb889718303c39f8c061809300a5ffc3838cda⟩,
⟨2234,0x10107c03801b209804381c00d406102b80c4052021,33,0xcdc0aa0339c7550ea529d453a470a95971c0439f87268e7f117433846728eb012141c4435f180c30126014bff87070e0a2be435e81612ff8601cc050070⟩,
⟨231,0x4041f00e006c82a013007003501840ae031,15,0x3af045d17f50e0c2be435e81610f761c1c38500e72ff8601cc050070⟩,
⟨2234,0x2020f807002a013008a03881a80c205802b8104062020,15,0xb504b8162d2bd4236c5a807d511882404c03980a00e06024c028903⟩,
⟨1754,0x6eaf3fb9d0070030416009804382000c205802b8100070020,14,0x347096b2cbc1b68c0f0f3e2ff0292c53714aa15f2601cc050070⟩,
⟨3303,0x7c03801b20a804c021c10007903881a80c205702000c4050020,58,0x66a8c1915bc1a8018d92fa28a213b431c05e40efa1180077868e06bc5970b6e96662e045bfc51404661c2a3444c068ded302e1b688d483e90882157006e0a4b0a525fd853714aa2ba85fe03dd87bc19b234204850901300e60280380e51301260144818ce11e7c005c94b0af9⟩,
⟨3410,0x8c026c13007102c015c0700310148080036005,10,0x3e997f809ec048016717fc060c601cc050070⟩,
⟨3303,0x3e01c00d9054026010e08003c81c40d406102b8100062020,21,0xe1514226034c0b9702303c5970b2f0d520fd01f5c6738cd91a106024c028903002e167c94b0af9⟩,
⟨4066,0x1babd916a6f3a010107e83e01c00d906082e016e098048821c0e206102b8100062020,26,0x56f0aad19aa2a6460c88f00d401aa066d0e6d1d5423c8a7694be00e03420758090a252c5b7cb8c181e2ba852a88d48af9⟩,
⟨4270,0x3591a6dcd105801c00dc060828012809104382000fa07103081780b0020,18,0x895102925ac3d3479605fb18bc2e9c30e8c1918ca2ecc64d06b30d401a9cc051805⟩,
⟨4066,0x4041f00e006c82a013008703c01c40c205702000c4050020,48,0xb40c6811385e409da19608570ea51fc446a41f484411478126852585292fec5688903877d0db429b8a5517f80f700b403dd87bc19ca3420758090a1202601cc050070002e2be473f965e2cd65b7cc0f0e7e30186024c028903⟩,
⟨2234,0x8083e01c00d9054026010e06a030815c062020,27,0x1f4cbfc04f60a520b387f1165e303c39f867392960b3e2be445d0f3e2ff80c18c03980a00e03420758180c3012601448180e7⟩,
⟨4066,0x1a6e05402180e2031,12,0xfa65fe053697f62fea3af087a129615f21f543cd97fc⟩,
⟨5276,0x1bd704001e40d005802b80a4032005,10,0x2770ceb00d05c10b2f0306300e60280380550⟩,
⟨6175,0xd63840418207903881a80d006102c015c07c03c01900a4032005,31,0x3aa4a768a8f09da3a906df80681cce3748b2e04762e045bfc5140e15301a605cc0f149c19b20c18c03980a00e03ac0c060e5119c204bc2a800dc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨231,0x2020f8070036415009803501840ae031,62,0x3b40c7f1b7e34b406c8ea529da31f47550c8c1536138427684ee009201a023597182dee5b7cb42965e303c385473f0e4d303e037014d055009ec17302e312960b3e2488527012f0fae2be43e987bb0d7a1c1c45d00171e7c3f88c061809300a240c48080e719c25ff01831807301401c06840eb0⟩,
⟨2234,0x6f5f3a00e004001600ae0410180080032005,10,0xaf504db12e0118007c169e2cbc5fe006e055b⟩,
⟨1390,0x49611808083e01e20e807003701920c4054026010e07903081600ae04101b00c0050020,50,0x357856e1800587060c8ea40b66046845c96dd2ccc2450b4e16992d30136c27687af23941790166069508c02c7008e03061e7c3944c0498050f7a338406e055b117414a4bfc00171d60167c5a815d4149629b8a5507bb0efa601cc050070⟩,
⟨706,0x49610107c03a01c00d906482a013008703c81c00c205702080c0050020,34,0x3b7063f1080179033a060e111a5a70b2e056e2a10568816107b814dc2d40672855b302e38ecc0f08ba0a525fe03dd9807301401c000b8eb01a106024c0287bd⟩,
⟨724,0x9282020f8079038015009804501a80c205802b80e0050020,3,0x25c016a15ea⟩,
⟨706,0x2020f8070036415009804381c00d406102b8104050020,28,0x58455242a18e7e05a83854b168e3b301a605cc0f08ba0ab6342075800e71e7c005c29497f80f76601cc05007030186024c0287bd⟩,
⟨1390,0x37579fdce8038013008704001840b005702000e0050020,16,0xd281eb8b2f06da303c3cf8bfc0af63000292c53714aa15f2601cc050070⟩,
⟨1754,0xdebed3b5e9a6dce8092c1e20e006e03101820b004c021c10007903081600ae020,37,0x156e1b88300060c8dd20d5e1a8051191a923942e9c16084ed09dc37f434a0115040e118023317042dbe59781831807301401c079f180c3012601406e00172ba8157029497f8⟩,
⟨1754,0x1af408083801b80c4054026010e07903801a80c205802b8100050020,39,0x179030e80ef0d665970b6e97021446338c66d0e671d523a9036d14ea29d21edc70a8e3b301a15b82ae0eb0002e14a4bfc07bb1ca26024c0287bd19c22be457b18000f78601cc050070⟩,
⟨706,0x10107c03801b20a804c021c0e006a030815c050020,49,0xb400bf60f041f4861d089e1acc35006a813a633687550ea52dbe25c0a7514e90f6e60781680e021cfc1b68a8415a22b2e344436695d415ec2be4161180c2fec6024bfc1800300a1eec3de07bd19b23394c03980a00e034207580017⟩,
⟨1741,0x6eac2020f804c01e40e006a03081600ae04101800a4040005,24,0x9e618e430817f8252c167c33a0120059c5364b4f165e113c6078bfe0306300e60280380eb00fce6024c0287eb⟩,
⟨1754,0x69bb3a224b0a0026010004101c00c0040018,8,0x9e6184031c867416a04a582cf97fc⟩,
⟨1713,0x4041f00e004c01e40e006a03081600ae04101800a4040005,34,0x4c58676162625c0a7514e92bd4536436d169d2e065fe05140e1502400b3845c0e3b301a1ac4c0b86cd1ca26024c0287eb19c233641831807301401c075807e7⟩,
⟨1634,0x67402020f8070026010e07803801a80b005702080c0052020,37,0x66c1d523a904b814ea29d257a8331067d300a6024707180c04b2393873f169c2d046078b2e165b11740a6809005292ff033841831807301401c07580f3e025e005c3f38e83⟩,
⟨1634,0x2020f8070026010e07003501840b005702080c0052020,28,0x13163aa833b897029d453a4af514d90db40b38b4f165e303c380873f180c30126014bff86620d621f9c1831807301401c07580017⟩,
⟨1713,0xce803e01b209804381c00d405702000c0052020,50,0x357978a235241f88df8a42203c47287960ba9300a57f8a8403e93012383870a159908be60307270e7e100037543f78dfd1b5a01a80831682303c596cb2c165e059c14a4bfb0a6e29545750bfc0ce119ca0c18c03980a00e0342000b8af9⟩,
⟨1741,0x2020f8070036413008703c81c00d406102b80c0052020,54,0x27f8b400a1a187460c80630d661a801338cda2dba5a087548ea42b445c08b8097042b2e28a0a75142d29d2385409082ce117038ecc06875d113c1d003f40cd919ca0c18bfc97fc1d6004bc00b8af915ea601cc0500701ca26024c0297ff0d6219886840ce1⟩,
⟨1966,0xd3703c41b80d5066830416009d048821c080018,2,0x5a0050d⟩,
⟨6175,0x34dd9d107c026012007801d00e006e0300148044010005,16,0x10401d380598dba04cc04e4bfc97fc025e5a14c0f0e7e30186024c0297ff⟩,
⟨6175,0x1a6ece883e013009003c00e806e0300148044010005,2,0x3ef981f⟩,
⟨706,0x8083e01c00d9054026010e07003501840ae020,53,0x181f12e0113c1f480630f5c13fc30e8c192b441acc35006a82b2e13d82938cda02420b387550ea52dbe5978a75142d29d260787010e7e1cfe1b34c061809300a2bd4bff86b1252c167c57c86620584339418317f92ff8601cc0500701a103ac00738017⟩,
⟨1634,0x69b42020f8060828012c091047021c0f207003501840b005702080dc060029,34,0xe0101e23941dac1608dda174e04f0133871b05ae5a08b808a281c2a22e071d980d113c1d0066c8306300e60280380eb0003604bc00b980c301260143f38b4a⟩,
⟨1741,0x1babda769bb3a20fc03f81bc0c204d02080e8060005,12,0x10e236fc4100b0502ae30b4c061809300a5ffcc0f0ea5⟩,
⟨1634,0x2020f8070036413008703801a80c205702080c0052021,53,0xb402b444918bd117311ed230643668a51138233684c38eaa1d4a5c60a7514e91c2a60787010e111cfc19887a48fa507d2513c4b805272bd41b145a506ce0d9e15143680ce52ff2342075800170e28105cbfe0161300e6028038180c30126014bff8707⟩,
⟨1741,0x1ba9ce884041f00e006d03641820ba050026012208703c81c00d406102b8100060029,49,0x84902800ba86d6874e0ea233982e5013c00d4338c66d0e672dba5a08b890ea91d485c08b8096fe2e0828a0a7514e91c2a22e071d980d2b2e22783a007e819c2336467283061a103ac000b9809300a5ffc2cf8af9237c601cc050070⟩,
⟨1856,0x3757b4e07f03e01e20e006c835413008704001f40c205702000a4042019,12,0x19b815408df06fe0e082be4bfe070702c2601cc050070⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2206,0x369dac8d36e5d84cc24b0b003f81f80f107003701b40d506203041740b0050026012208704001fc0fa06102f0160030010,30,0x6100c1c18bc55cc7c494992f0e5f68b98972f20800f98aa48ba7176816cc7a484ff0a482d004e997f92ff8601cc050f3e30186024c02859f⟩,
⟨2515,0xdeb82dc10007f03381840b005701b80c0052024,10,0x2730987099c377c5c307192d0a5c6066d09c1⟩,
⟨3292,0x34dd9d10be03e01e20e006d03641aa0cd06082e816e098048821c10007d0328100042018,22,0x424883014ee2b782d705ad25f413fc2920b4019aa5fe438a11be2b4413d894b059f15f25ff0a288dd3⟩,
⟨706,0x4041f00e006c82a013008703801a80c2057,63,0x5e1cb988f891ef037f45d38c5e032e06306100c1919b836e84e9944f113c33983a00cda1d543a94b8896df2a105688a7514e91c2a6078acb8e021c2239f873f86cd237c1c1437f07040e0c2be4331180c301204bcc0287bb2ffe058438384170e221c501610ce52ff8601cc0500701a103ac00738017⟩,
⟨724,0x8083e01c00a804c02280e206a03081600ae04101800a0040005,29,0x169d2e06136c514046005a83854586962d1cfc60346f69817303c22e82ad8cd91d606030c0498050f7a037029497f80f76601cc050070⟩,
⟨1634,0x10107c03801b20a804c021c0f206a030815c050020,63,0x335456f0c1906364be835014510bc818e0276877d23520f3807784600d1c1a501af00662cb85b74b3317022dfe28a02330d111c2a37b4c0b8e4f0adc15842ae0cd9060c3ac07248e51301260143de8ce101b814a4bfc0af630001ef094b15d429542be416a02c2002e3cf80738d080f76601cc050070⟩,
⟨1741,0x6eaf4db9d0133092c2020fd07c03801b80d9062030416e0b004c024410e071030815c078020,36,0x250302486d97912f164c58b98172f19aa3ddcb0f0ba71832323c5d986a00d50336875514ed301401c06840eb01e7c005cc0297f8252c5750a5514512cd65b7cc0f11a9⟩,
⟨1741,0x6eaf4db9d0133092c2020f807003701b20c406082dc16009804a024410e071030815c078020,21,0x5a0634089c2f204ed0cb042b875286cd235201c06840eb001b814a4bfc00172cbc59acb6f981e⟩,
⟨1856,0xce8092c23011003881840ae0300100064022005,11,0x1790117807d042a0a5822a8306300e602803800dc⟩,
⟨720,0x8083e01c00d9054026010e06a030815c050020,42,0x36683ce07d21d00517165e2ca25420ad112070adc60783be89700f7039f81680e7f0cc42bd857c82d4301814a4bfb18092ff06000c0287bb0f781ef46729807301401c06840eb001ce3cf800b82c2⟩,
⟨666,0xcd1026011407103501600ae04101800a4040005,15,0x5a08133965b0ffe0a68090011f0a5233841831807301401c009787e7⟩,
⟨724,0x37af9d1070026010007903401600ae04101c00c0040018,9,0x9702bd426f036d17042d3c601cc050070⟩,
⟨1390,0xce883e01c009804001e40e206a03081600ae04101800a4040005,24,0xdb457a8b4e89702e0604785140e15301a605cc0f02d4059c2c3466c8306300e602803807e710206024c0297ff⟩,
⟨1634,0x3e01c009804502000e206a03081600ae04101800a4040005,31,0xcb84100dba027c1c684b815ea00b419c436d0267059c5a78b42965e303c39f82b7180c3012601440817ff2ff00a683f38306300e6028038012f⟩,
⟨1741,0x1f007103501600ae0300148080032005,11,0x1a84029682303c596cb2f02ce060c601cc050070⟩,
⟨2515,0x1bab08083040f207103401600ae029,9,0x14ed1d4a3aa85058cd40fd03ac0b82181e⟩,
⟨3292,0xdd5892c2020fd07003701920c40608298140098048822010e07103401840b005701b00c0040018,41,0x112a18121490bc8978b1f4a5878b98172f038030646478f7823903d3480e06a00d50317866d08a81d5453b4758001b002e1498c0297ff2dbe60788df05252ff825c04b51807301401c0bfc0529⟩,
⟨3302,0x37afa6ece883e00fa0780388110074030014809c04800c,6,0x3a788201b740cc83950810⟩,
⟨4270,0x375610107c03801b80c404c021c0e206102c015c08003801800a4040018,43,0x2a140c0032d109020806dd013e0e3433707528ce6174e14343b5806500b40a7416083e90270099c05a8306025e005c29397f909ec4a582cf8af92ff85ffcb42981e13a6204057a97f80a52601cc050070⟩,
⟨3292,0xdd5ed3849610107e83e01c00dc06c83101820b8050026012208703881a00c205701b00c0040018,47,0x3044bc895fa14925cc07fd93161ef033701f30cd5174e30645d98c9a0d401aa062f0cda11503aa8a768d081d603cf829397f90a4c13d894b059f30186024c0297ff2dbe60784b5045e237c1494bfe1807301401c0bfc0529⟩,
⟨6176,0x1b4ed90899849617007002000fe07d03881a00c2030,4,0x1d22323c64608b2⟩,
⟨6177,0x1ac80b003e01c00d905f02e013009104382000fa06102f0100040018,24,0x25ac2b7827f8cd50c3a306435986a02ff2342094b0526300a5ffc28691be0a4a2be4bfe0af52ff014a4c03980a⟩,
⟨3292,0x3757b4e08083e01c00dc06c8310170098048821c0e2068030815c0800360180080030014,45,0xf432e641ad01b3174f0c3a0c687f38c5e09e618d863406581a766084a2f0eaa30403a9466e11be0a1a3420758059f252c149457c97fc15ea6030c0498052ffe59acb6f96f7303c25c04b51807301401c0bfc0529⟩,
⟨3292,0x375610107c03801b209804381c40d406102b80c0052020,41,0x45508120fa466e07df1478126885715082b443854acb8e111cfe274cc0f0ce50a4e5fe429304f6252c167c57c97fc15ea601cc0500700cc43cf8758081030126014bff97f80a521b3400b8d08⟩,
⟨4270,0x1ac812585c024c0dc06483101600a004c024411008704001c40d006101b00c004e018,33,0x112a18121490bc8978b1f4a5cc0b9781c01ef040707a68c1918bc38c86120c65193422fc45801bb12d4006c00b85262ff8601cc0518052ffe5fe0294876b⟩,
⟨720,0x4041f00e006c82a013008703501840ae020,65,0x848028037484100dad027c1c6885711be0a1a0b045d383e904ce052009e00bc2de85a08b3c97012dfc2844a8415a20fd03854acb8e7e301a605c66e180c301260144080af52ffe5fe027b05260a4a149c29486cd252c167c57c8662025e0b406708cd919ca5fe4bfe1807301401c06840eb001ce3cf800b82c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3292,0x6eaf3a226708083e01820a004b024411c08703881a80b005702080f0060029,37,0xc9a115e07006e7901e08f637686dd07610ed601781608ba71c2a1c6809c0267029a3844b7b968513a66078c0500701d60006c408012f002e6030c0498052ffe1f9c5a50970⟩,
⟨3292,0x2020f8070026010e07103501840b005702080c0052021,46,0x6e904761b5a01783b0871a04ce04f0b4117012dfe5bf84cc8e7e19b83d247d283e9289e25c029395ea0d861f9c36785450da0338466c97f91d601c5020b97fc02c2601cc050070102004bc00b980c30126014bff8707⟩,
⟨6177,0x6b1c1f008003501a00b005701800a4032005,17,0xe15142239f8c0698172e026078b41168500d4154066c8306300e6028038180c⟩,
⟨6181,0x69bb3a224b0e003f41b80d006082dc1600a004c025c128091047022010e018,12,0x225240a45248524262c3e94a2884f6252c167cbfe14be⟩,
⟨6182,0xdd5ed3b4819d112584041f00dc06203041600a004c025012208703c01c40c205701c00c0052018,55,0x582862c8dda245c1c68912896b304a41f8bbc97872f2c5cd4b9997312e5e07007bc11c820383d3462f08a829da3a946730ba70ed6019402d029d058204e01338ce5060c3ac000d97fe102004bc00b980c30126014bff84f6252c167cbfe1807301401c0b42981e⟩,
⟨6183,0x33a224b07f03f41e00e006e03681820b805b82c014009804a024410e05702700a4030009,29,0xc5928004ad4a020eda262c6094bbc97c32f585e58b99972f1ef0472080e0ba7053a0b046728306300e602894b0f4d18bc01c0c0297ff⟩,
⟨6181,0x69bb3a397612583f41b80cf064830416e0b00530280130094048821c030010,12,0x2ef26094b9981c01ef0472080e03e61e7c006c00b8f4d⟩,
⟨6181,0xdd5ed3b3a397612584041fa0e006e03681820b805b82c014009804a024410e07103401840b005701800a4030010,24,0xac2ecc5d398250ed60968c138c5e115053b466c9807301401c07580e49025e005cc0498052ffe5a14b57981e⟩,
⟨6183,0x37afac8ce883e01c00da06c830417c0ba05c028013009104382000fa07803881a00c204001d00c0048009,22,0x6120c19116033544380ade1b742080418072a0664019402d0017300a5ffc94b0af9237c601cc0516f7⟩,
⟨6184,0x6a6c4cc24b0b805801c00ce04001f40e206803081600ae030,10,0x6970bfd115e31f46100c6818ca3178ab98070⟩,
⟨6185,0x19bacbb033c1920c105f02e016e0b005302801300910438100030010,16,0x25ac2b7829217791f4a5ccc0e00f78239040701f30f3e0036005c57c8f4d⟩,
⟨2515,0x37579d1cbb04041f00e006d03641820ba050026012208703881a80c205702000c0052010,53,0x5617662e9cc1498280ed60968c13945e1d546080752982512d425c03ef8a3c304c5420ad112071c2a565c7088e7f2dee5b7cb57968513a6607866c8ce5025e60308df0a4b09ec6084c0498052ffe204000b8eb01a104a582cf8af92ff8601cc050070⟩,
⟨231,0x2020f8070036415009804381a80c2057,63,0x21200a00dd2104036b409f071a215c0b045d38267029004f0b7a16822cf25c04b7f0a112a1056883f40e152b2e39f8c06981713a613d8c1091be0e0a1bf83820706252c167c57c8cdc30186024097980510201eecbff81610e0e105c38a02d00584005c6708cd919ca5ff0c03980a00e0342075800e7⟩,
⟨706,0x334410107c026010c06a02c015c052020,21,0xa1b1cfc205494b181e21e8597875e02ce0aa05fd429497f6060c601cc05007030186024c028ed6⟩,
⟨706,0x10107c026010c06a02c015c052020,30,0x70a8a111cfc603440a98172e046078b2e165e059c154029397f51d78441cbfc02c219b20c18bfc97fc300e60280380eb030186024c028ed6⟩,
⟨231,0x10107c03801b20a804c01a80c2057,16,0xa8a2be429387062fea3af038502c20f36039cbfc97fc300e60280380d08⟩,
⟨720,0xd9184001fa0f807403701b40cd06482f816e0b0057825812208e044021c0f207503801a8098036,16,0x17e53e48ad95f82c565f346f491ba2ae046f06eb0e3d0036005c8e38ff9⟩,
⟨2515,0x10007e83e01e20e806e036819a0c906202f816e0b0057825812208e044021c098036,9,0x115b017e5f34ab811bc0036005c8e38ff9⟩,
⟨720,0x12585e02000fd07c03a01b80d906482f81600af054025812208e044021c10007903b01c00d405702600e006c028,36,0x2ae6503860e915a017e3000ab78dc41c18274ca840e500f7058b41680dd2144633846728d080036005cc06180912e057503dd91c7183260143de8ff90efa601cc050070⟩,
⟨720,0x24b0bc05002000fd07c03a01b80d906482c0150096048823811008704001d80e006a02b813008203c01c00d8050020,27,0x54204e987b81c0439fc1680aad10b61a443338ce50f786030c04877d2ba8292c53714aa0f76601cc050b50183260143de8070⟩,
⟨2515,0x12585e028010007e83e01b80d905802a012c091047022010e07c03b01c00d4069030815c09804802080f00700360140090040014,16,0x1b9432c423e16e10f1a2ca41680dfd197229b83dd9807174e1ef4c050070⟩,
⟨720,0x24b0bc05002000fd07c03701b20c905802a012c091047022010e08003b01c00d406802b813008203c01c00d8050020,12,0x2a9238547010e4d19d60b406708d0830186024c0287bd⟩,
⟨720,0x1bab12584001f00dc06c82c0150096048823811008703e01d80e006a030815c09804802080f00700360140090040014,36,0x2f0e3e24be51573283e5524a840c1d2ae038543dc0eaa1c04393473f8b2b16520b404e98ce119ca601cc0618092d3c5c10c0f09701d4a471c60c9805174e1ef4c050070⟩,
⟨720,0x6eac49610007c03701b20a804b024411c08804381f00ec07003501840ae04802080e006c028012008003a014,22,0x701060e0f5e2428168180c301260143de969e149629b8a5507bb300e60280380610023459acc0f0017⟩,
⟨720,0x6eac2000f80700364150091044021c0f806a030815c09004101c00a0040019,28,0x1174240459402d01a680b285a802cc060c13c4277046001b81790af5097001f03d2431c00ef1a105978c0f00170f76601cc050070⟩,
⟨720,0x1bab07c03801b20a804c021c0d406102b80e0050020,56,0x29c45688ad21036248c5cccbf097242f445de4bbb0add262c4be88d483ce28a22bd81680ea506343d2496505e40c700a6c160835e01de1a50033004819ca0c180738f3e30001ef006e166b0efa5750a5515ea12e003e0b2f181e0a525fe000b8d080f76601cc050070⟩,
⟨2515,0x1b4ed90e74049610007c03c41c00d906203041700b004c024410e040,17,0xf5420fc2af0aa491ca07cc4914bd1178715ba46a422f0f3e2fec5fe0aea14aa⟩,
⟨3292,0x6eaf69c10007c03c41c00d906a83041700a804c021c0c205702000f0050020,40,0x29b63064bf086141d4a5dd818c007d01424be42f20638045e0a580ce83e913a61edc18317f630186024c0287bd01b859acaf5097001f05978c0f05292ff01eecc03980a00e0005c6841508⟩,
⟨4538,0x6a6c38216007c03801b40d906482e81600a004d826012208704001840ae020,10,0x6340c5e0d403de060c973319aa5de40380d08⟩,
⟨6176,0x69b84961c008003041700b70540244080028,11,0x1ed49f6140415c02b8cc0007bc23521eb4a5507bb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6181,0x1bab08003e01c00d906082e0150098048821c0e206102b8100050020,37,0x155e2ae63aa87528f781b223640b9991ba19aa5de4c1012452f442b743d691a9300a1ef4b6f877d252c5750a5515ea12e003e0b2f181e0a525fe000b8d080f76601cc050070⟩,
⟨720,0xdd583e01c00d9054026010e06a030815c050020,42,0x3a0043507d2609471e0cdc1c2a1ee07268e7f0abc15702ad8a3c145c0b40c008a4b14dc52a8af5097001f05978b28981e19c2339468400e7002e5fd829497f80f76601cc05007030186024c0287bd⟩,
⟨1202,0x1bd7da76c8b4db9fdce8092c2000f807883701920c405b82c013009104381e40c205802b810406c020,29,0x10dd2e5e306481f011a1e92179031c06af023a12c8b35965e1e7c005cbfc162d301260145258a6e2954601cc05007016a02ca479611ca⟩,
⟨3292,0x2000fd07a03c41d00e506e03401880b0,6,0xbe49342283e4d6cb021412⟩,
⟨6181,0x6df364210007e83d01e20e806e03401920c405d02c0110087,13,0x140f21b250809f997cc2fc25e24bc3107e203c57ec66e0f3e⟩,
⟨6182,0x4600fa07902c015c08203a01b0080032014,13,0xb192dfe13b823e046005980c18c03980a00e015705400e67⟩,
⟨1202,0x369db2212584001f80f807883701920c4054026012208703c81840b005702080d8050020,32,0x2685c0823e165c2cb260987338a801d4812c83be87bc30183944c0498050f7a338406e00170ab814a4bfc0b290f5e292c53714aa0f76601cc050070⟩,
⟨1202,0x6df369db2212584001f00f407883801b80c906202a013009104381e40c205802b8104050020,30,0xb810b191d4859704e000fb0d1c12c8c12954923941ebc79f00170a525fe0c060e51301260143de8ce1149629b8a5507bb300e60280380f2c⟩,
⟨6183,0x6eab58f9d012583e015007103501840b00570208080032014,21,0x4db2d3a1180b818b0d145037b44808cd9300e602803817f8302e3854c06855c16a02ca473f180c⟩,
⟨1202,0x375424b08003e01e80e006e031015009804381a80c205802b8104050020,44,0xedc18fc42005e4111a19d0021169c2c9c591414b165c2cb659601f488ca0d2812c871d98270a862ca45a803061e7c5fd806e0017302e3854c06855c1cfc6030c0498050f7a14a4bfc0a6e0f76601cc050070⟩,
⟨6183,0x369db2110c05e026c0b604001e40c205802b80e006e016,8,0x1b7e13006e90925137c26e066c8cb9⟩,
⟨6184,0x6df369db2108003f41e80f106e03401920c405d02c0122087,3,0x6094aa48f2c⟩,
⟨2515,0xdbe6d3b645ac7cfee74049610007c03d01e20e006e03641880b004c024410e079030815c080020,46,0xa0510dc15c65f84bbd17a12f405e94922982823ae3aa46cd0d97304e5c08b46165d2cb8596007d84d40d1c25aca2794512920274c6840f3e002e60307288ce10ab814a4bfc0a4b14dc52a88d48af63000601cc050070⟩,
⟨2515,0x24b07c03801b20a804c024410e06a030815c050020,61,0x12f9063646e8a2885e40c702e9c3be835e01de045407c165c2dba5998b8116ff08cc28a06f68d8f1c78274c3d691a91ca2338406e00171c2a60342ae0e7e30186024c0287bd0a525fe094b14aa1a2257503dd8cd915ec12c8a8415a22b481ee0c0b8ce505a0039c68418000f78601cc050070⟩,
⟨6185,0x6a6c2c00f1070034419208003081600ae020,6,0x6340c5e0d5054b464d0070⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<97 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7c00f401e003b303e00e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038806f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c0114022004300840104020003f else 0x17c02f405e00bb017402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c1d0004a8094012602480488090011e0238046808c011602280448088010e02180428084010602080408080)) else (if page<4 then 0x1fc03f407e00fb01f403e407c00f701ec03d445d00f401e603c836680f101e003bc07700ed01d803ac07500e901d0039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0 else (if page<5 then 0x26804cc0990131026004bc097012d025804ac09501290250049c09301250248048c091012102401e3c167811f053419882b7011e023a047008d811a1172046408c0d52022e045808a8114022604480888110021e04382a1810d0218042c08501092938042008381063042041408201030204040408000ff else 0x2ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139027004dc09b0135))) else (if page<9 then (if page<7 then 0x36806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c91823032206400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e02fa05f00bd817a02f205e00bb8176 else (if page<8 then 0x3e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc017e06ec0dd01b9037006dc0db01b5 else 0x46608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f4)) else (if page<10 then 0x4e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12a825404a609481288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238046e08d811a8234 else (if page<11 then 0x56a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b0275 else 0x5f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8016f82de05ba0b7016d02d905b00b5c16b02d505a60b4816882ce059a0b3016582ca05920b2034782c7058c0b1416202c305820b0015f82be057a0af015d82ba05720ae015b82b6)))) else (if page<18 then (if page<15 then (if page<13 then 0x6700cdc19b033506681404199833206620cbc197032d06580cac195032906500c9c6730326064a0c90191832206420c80355831f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb else (if page<14 then 0x6f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d0339 else 0x76e0ed81da83b4113c0ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd0379)) else (if page<16 then 0x7ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8 else (if page<17 then 0x87010dc21b0435086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c2048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f8 else 0x8ee11d823a847408e611c8238847008de11b8236846c08d611a8234846808ce11982328464304c118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439))) else (if page<21 then (if page<19 then 0x97412e425c04b7096c12d425a04b3096012bc25704ad095812ac25504a90950129c25304a50946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c8478 else (if page<20 then 0x9f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a609c26204c30984130426004bf097c12f425e04bb else 0xa6614c829885300a5e14b829687100a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0f5c1430285850a0a12142028385060d58141428206ae0a0660ac28110ae0db40b5027f84fe09fa13f027d84fa)) else (if page<22 then 0xaf215e02bb85760aea15cc2b905710ae015bc2b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8214fc29f053c0a7614e829c85380a6e14d829a8534 else (if page<23 then 0xb7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e0afa15f02bd857a else 0xbf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xc7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa else (if page<26 then 0xce819cc33906710ce019bc337066d0cd819ac33506690cd0199c2ba06660cca0b0833206630d620b404e984b20cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a else 0xd781aec35d06b90d701adc35b06b50d681acc8dd18290d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068e0d1a1a30345868a0d12339c34386860d0a1a1034186820d021a0033f867e0cfa19f033d86790cf019dc33b0675)) else (if page<28 then 0xdfa1bf037d86fa0df219e837c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db21b6036b86d60daa1b5036986d20da21b4036786ce0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd else (if page<29 then 0xe761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c14ae1cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e1e1c38386870c0e160b8438507090e101c1c383070502c21c1038187020e021c0037f86fe else 0xefa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e7e1cf839e873c))) else (if page<33 then (if page<31 then 0xf7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e383c6878c0f161e283c487880f0e60803c307850f081e0c3c107810f001dfc12b077e else (if page<32 then 0xff41d743fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0a841fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c34407ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be else 0x107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e103a207040d881a1032206040b8816102a2050409881210222040407880e101a2030405880a101220204038806100a201040188b81004200440007ff0ffc1ff43fe07fb)) else (if page<34 then 0x10f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c45d885e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a else (if page<35 then 0x117c22f445e08b7116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a1110221c44308851108220c4410881110021fc43f087d10f821ec43d0879 else 0x11f623e87f108f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e9081423a047388e611ca239047188e211c2238046f88de0962237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf)))) else (if page<42 then (if page<39 then (if page<37 then 0x127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc else (if page<38 then 0x12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c else 0x137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c)) else (if page<40 then 0x13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e089c0137e26f84de89bc else (if page<41 then 0x147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0d1418282c4448a0a141228205038a06140a28105018a02140228004ff89fe else 0x14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e))) else (if page<45 then (if page<43 then 0x157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a30545853d15142a245440a87150c2a145420a8315042a045400a7f else (if page<44 then 0x15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe else 0x16782cec59d0b3916702cdc59b182d166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe)) else (if page<46 then 0x16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822cfc59f0b3d else (if page<47 then 0x177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e else 0x17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe)))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then 0x187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e14006130c251848308c6110c211840307c60f0c1d1838306c60d0c190d64306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe else (if page<50 then 0x18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c else 0x197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c)) else (if page<52 then 0x19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a00380ce519c8338c6710ce119c0337c66f0cdd01ce336c66d0cd919b0335c66b0cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc else (if page<53 then 0x1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe else 0x1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e))) else (if page<57 then (if page<55 then 0x1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd86ad1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f else (if page<56 then 0x1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe else 0x1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc71702db1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe)) else (if page<58 then 0x1cfa39f073d8e7a1cf239e073b8e761cea39d07390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d else (if page<59 then 0x1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e else 0x1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd628383578eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe)))) else (if page<66 then (if page<63 then (if page<61 then 0x1e720cc079c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c609478a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc else (if page<62 then 0x1eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40b4013843d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0cd51eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a else 0x1f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f1260a07c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f77)) else (if page<64 then 0x1fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb6 else (if page<65 then 0x206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff7 else 0x20ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a0d60416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037))) else (if page<69 then (if page<67 then 0x216c42d485a10b3216442c485810af215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b9076 else (if page<68 then 0x21ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f025210bb217442e485c10b7 else 0x226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d054021f243e087b90f6)) else (if page<70 then 0x22e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135 else (if page<71 then 0x236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb1175 else 0x23ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91b9237046dc8db11b5))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then 0x246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f6 else (if page<74 then 0x24e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c739925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236 else 0x25684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b1275)) else (if page<76 then 0x25e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b5 else (if page<77 then 0x26684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f5 else 0x26e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b1335))) else (if page<81 then (if page<79 then 0x27684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb1375 else (if page<80 then 0x27e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b5 else 0x286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941419b8504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f5)) else (if page<82 then 0x28e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c46090a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434 else (if page<83 then 0x296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a1473 else 0x29e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374c1114dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4)))) else (if page<90 then (if page<87 then (if page<85 then 0x2a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f3 else (if page<86 then 0x2ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a1533 else 0x2b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba1573)) else (if page<88 then 0x2be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b3 else (if page<89 then 0x2c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f3 else 0x2ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a1633))) else (if page<93 then (if page<91 then 0x2d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a1673 else (if page<92 then 0x2de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b3 else 0x2e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f3)) else (if page<95 then (if page<94 then 0x2ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a1733 else 0x2f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba1773) else (if page<96 then 0x2fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b3 else 0x303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f3))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 44, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6188) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6175, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank41640) j)) : ∀ i<6188, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
