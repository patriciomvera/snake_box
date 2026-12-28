import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<97 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f07290703019d31d96008183e030707180a0302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060304b332880454200c070908025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,532) else (if page<2 then (0x3c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010102e9019d329b45090324070a071f0b02318a018008391f1816070202a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070201872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061103050800,535) else (0x36da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040332c701af0f3a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d080304180602019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c106190305019d31913001901f110f0a0710010e0c0232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b06032f8502b308019f100a271007090301e118060303338d03d8380319010408080231881f1c0445572907032eda02ae41202003780704048731e3042537410807080201872d02a52d32a8045c35080303c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e770408050900,552))) else (if page<4 then (0x1b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a120503048731f0602801161110080302ff30f9310197380504018e322f030432f004b70205018707120127050504a80f0709040301e32d01f72f850494120507080201c0011f18040401c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c441c0c050600,597) else (if page<5 then (0x2d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a022eef02b33d43412e0603318a018040200f050302d232b818070906090901170f0b0402b370070940011f07080903328a0e1808060c170705328a0e190712050718480e0a0f050a31d918481807080709090116110c045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da250335040332a55940241b0918031809017d032719011f07080905160b01039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f040332d371280721050433845020470917060333a52028070f09090116280a0201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f050336d7071110012e06032d33fb01b73018050333ac097603020211070301c137020433cf781602100127070436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f01390714050900,625) else (0x1f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080132a4200180410f0f050c33090131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f08071907023193602067040333c6280f06220811070231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022eef02b35d2308392e070232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a064017050301b728081804023485120807110f06022e33e776060417060401ef010801bd2001b608120807120e090202a301af11030501da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024020050300,590)))) else (if page<9 then (if page<7 then (0x1f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b0107051c060233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c3c050a00,600) else (if page<8 then (0x180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038060121060600,378) else (0x1c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f12070700,548))) else (if page<10 then (0x32934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e040333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c0201807050c080700,573) else (if page<11 then (0x2021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d0701083802026201032018020230010310100202300103100808030140010320010304040220581e0206080120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060230fe03d20f3a040301af1435030330df039b2908110503019d31a9724e2e0a060330fe03d20f32040430a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e080700,450) else (0x1801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e090400,474))))) else (if page<18 then (if page<15 then (if page<13 then (0x1e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202e9019d31d97b05072d0a0a070203180d0133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b844230301220b0200,487) else (if page<14 then (0x36e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c03050180700c030306380c0800,409) else (0x2a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201865b01f72e901b01eb62020b110402051103070a1008070a0701021c0306401c0201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b0e0700,435))) else (if page<16 then (0x2008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b3374009050202e9019d2e31c2202009183f0a1708070d0101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f110701318c01800806290a201710090130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a20117808100700,562) else (if page<17 then (0x19d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f85048a020330b801c00197030320200202200103101010030133946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e050233af0103400808110400,465) else (0x39901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d0205170903019b04210116070416070902402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09022001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb370920110500,501)))) else (if page<21 then (if page<19 then (0x1804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c3804060e10140700,419) else (if page<20 then (0x31df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060134a57e070301171d0a080236a136072101190707020180350b35040606022d328901a042018036071809011f0b0336f00906011c03012108014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038071110160700,439) else (0x8781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f0701121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232fd1507080c11130c0a470a0232a73831030202ea40092d2b28060102f0435d230401019d2f8603a3077005022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f20200905061730e301a20204050630b765202003183f0a07180a0130a303a317086110060130fd01db4a4a1305141008070901070f09072b06090f1401019d2f86028b01a8183f0605048631f148180711100116090810080d013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb4857200504180800,559))) else (if page<22 then (0x32d451020434c6126e030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e05190600,448) else (if page<23 then (0x201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e0140190600,406) else (0x2d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e100501047c60041b03060137040a012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202601c041b0400,473)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x19d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01801c0300,505) else (if page<26 then (0x180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090602392040071809011610020f0b01019d319101804044040c0c080132d40180180711102f07020960121c12012e070230851c02d85b5718060201c10e3005050e060231d81f4111170613171007090b0135b31807311011060602d318073110070a1d090a2f0b0232df02cb08041404181c10111d0909011619081101308501f601f1182711070504200a000180010132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f09090629011f0900,540) else (0x40100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070131da6168180601100f0a100503070a071f0a110232bb6f110f08491f0901370a010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806330503318a0180080533011f070232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a0702173185018d0208290719070902018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b0205171101180731101107070807090a170f0d0235f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f09050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b2003060810200900,604))) else (if page<28 then (0x38b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c2f0303202020030134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018001034008180301018a010201801010210400,373) else (if page<29 then (0x50010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504000394150318042506012d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c8487703012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b3082f40210600,416) else (0x33b80104329b0e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601018040380601050c070132c401804027110a060101c0032d0807032607000180250200,378)))) else (if page<33 then (if page<31 then (0x33c4010232d40102019d01032d32a902023293010201b430a302f5022c050230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c0459070230a3018b01c03f09010f1751180a0131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b0e280700,496) else (if page<32 then (0x32ee10305704045b33ae019907090609070333ef070f02070731070134af020c640707020612090235a3070708040e2f07012d35b8020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189280500,468) else (0x22d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020334d0010433f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a901860107040301e334ce09060140060110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c208100731290700,431))) else (if page<34 then (0x18041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c042d0300,389) else (if page<35 then (0x19c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf040530e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0a07300900,601) else (0x19d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac3505051748171008012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f03020438300700,427))))) else (if page<42 then (if page<39 then (if page<37 then (0x101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb203957c0402712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a40310500,505) else (if page<38 then (0x4001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a1510110151360a00,523) else (0x368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085002370700,558))) else (if page<40 then (0x10605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f80711100120370700,484) else (if page<41 then (0x19d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e200301329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080135aa20204811050301f807050c040301fb04080911050235aa10304821050333d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c120f060233d401f8071110010e11080101ff03020c0720060201fb041111160906015b33ae22132d37281a06380a00,510) else (0x18001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060133ac01043381067a030232fb40710302019d309101c03f09010710055b0a0231e03709180851063a0800,502)))) else (if page<45 then (if page<43 then (0x2f30a25d3004018c3f090817080a0c0202cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e043d0800,527) else (if page<44 then (0x18834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e48400a00,555) else (0x5b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477030333d0180605150a36100802020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b100716070132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320f08410800,516))) else (if page<46 then (0x1800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f40410600,338) else (if page<47 then (0x1f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189200402081802021b02d1019903031b03cc021c040310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100808470400,409) else (0x181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110490700,388))))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then (0x20010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330a0a023201ae0b070d031009160a02083b0d0101ad100f04433a4c0700,479) else (if page<50 then (0x101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf1402070f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c0309474d0800,399) else (0x180802020404020102550200349e01022d33f502022d33f30180030104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af01804f0300,369))) else (if page<52 then (0x2f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070034f20101018001012eef02b33d43081722070106022003011c01d201f906051d06011c010135aa2020480e140601080103021010030135ad7e06010b0d060209180731102e090a08011801021e020803010401011e0102180802020602020101f80106030401f90204111001570700349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d1204550600,390) else (if page<53 then (0x45a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a1808590500,374) else (0x5b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0a09021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908060a600800,605)))) else (if page<57 then (if page<55 then (0x33d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003011f2005040107110e0901260b012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef011069600500,354) else (if page<56 then (0x1800101019d31d930203f050132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d02640400,372) else (0x5b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a0700,389))) else (if page<58 then (0x1b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b30180700300,433) else (if page<59 then (0x1c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180780400,449) else (0x5b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a200406018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f0703018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f0901860600,538))))) else (if page<66 then (if page<63 then (if page<61 then (0x2c9100f11080710070333c907210f110117070f090207090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f113008025b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201807110101870900,493) else (if page<62 then (0x3801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c110505150708110c100604018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e090301c91806010c130a100503070b02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010131e801e10f2116020f070301cf0107019f29110804042d31f202b8030e2a060107071f0301870d00,510) else (0x100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e01906053305022e2d34a1030903150c07050a0a1f0d0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c30419100f0a01870900,504))) else (if page<64 then (0x60220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a05063012070709071201870800,468) else (if page<65 then (0x4019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c30070401c0032d03042d32fb01df0305338701d0020501c31c1108040331c401b60a1f120504070402a5030801c107073a01070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e022001870400,474) else (0x19d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab02020829100b030601880b00,583)))) else (if page<69 then (if page<67 then (0x1e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f080719072101880900,425) else (if page<68 then (0x61d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e02023330070102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050302b1071110080729070301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9201807050a018a0700,484) else (0x40010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f341e010212018b0700,411))) else (if page<70 then (0x20083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c24060e018d0600,381) else (if page<71 then (0x10041c0301400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c018f0400,427) else (0x2cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060201f0030c091f1c060240041c01910400,410)))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then (0x3c0010240010308101003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d138040301950500,390) else (if page<74 then (0x20010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c01970400,435) else (0x1e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f8070305283001990700,385))) else (if page<76 then (0x20200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec04033b040110010202af1c020930050101e01e0105041724019b0800,445) else (if page<77 then (0x20023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d019f0600,416) else (0x2ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb3e01a10400,395)))) else (if page<81 then (if page<79 then (0x8200202021e0202041c020201ff0302131805025a30a402cb070817020f20090102a809030903211b070102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a70600,418) else (if page<80 then (0x40838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010333e0010310010302ba010402ab09202001a90500,408) else (0x40438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa020b0109050301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f08200701030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc010414060210083801ad0400,430))) else (if page<82 then (0x80103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202063801b10400,442) else (if page<83 then (0x2501fc030b010c040b1a090101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11110801328801c10106030513200601b80a00060240030101f80304030e3101b70700,513) else (0x10010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b052001bc0700,434))))) else (if page<90 then (if page<87 then (if page<85 then (0x81802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120020201c50400,312) else (if page<86 then (0x1f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200801c90500,340) else (0x401011e010218080202060201d7030001f806011110050133cc1c04070401040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b101ce0200,307))) else (if page<88 then (0x2af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020801d70400,375) else (if page<89 then (0x5b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b30c0201e40400,304) else (0x35b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01f30200,290)))) else (if page<93 then (if page<91 then (0x1c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a10200,278) else (if page<92 then (0x1970101019302f1020001a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c602cb0200,280) else (0x198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b02f10200,278))) else (if page<95 then (if page<94 then (0x6901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c03910200,256) else (0x3f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d03bf0200,218)) else (if page<96 then (0x1804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014303e10200,222) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df70200,205)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6188 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6188, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6188,0x6d3b642214108883041210007e83c41b80d006082c00f206902000e006402400a0044010005,11,0xd8c2f780220070035c5b78dc6283a53287550dff⟩,
⟨6189,0x6f5b69d9fe10a084441820910284001e20e006e03241600a8048021c10007903481840b005702000e80700360140080028008,43,0x4de09fd87921838409c80206b00d521de46ee0cde1ce0212050d0a25090839a8753182c12301dfc72a0ce415f060343df03f1300660143de9814302e33a409f970f3032605800b8dff0d685ba0c0907bf⟩,
⟨6188,0x1baa12584642000f8070037015009004382000d406102c015c0800380140080028008,50,0xc160ea6125226f44de182d0d681ee45d48e3e141237bc509813f19b832f400b8e5419c8609074018191c2e6068c0b18120f7e60385268a6f296c2be0c0687be07e2600cc0287bd3028605c674966b2cca5998b34166a2e1e59a4b741667⟩,
⟨6189,0x36f9b4ed9084001fe0fd07c03d01e20e006e03641820b7058026010e040,20,0x26f851fc813941a20045820aab10e62982493cbf717af2f065e10bc10aef28d451747a214ca⟩,
⟨6190,0x6df34dc10007f83f41e80f207883a01b80d006483101820ba05802a010e028,19,0x4598a0a97da0f6c50b09ff161a2fe0582079c0f2e285a507478d1819302c60483df94ca⟩,
⟨6190,0x36f9b4ed37099849610007f83f41e80f207883701920c406082a010e028,13,0x156b2b0054e0a9d182e2aac6064c0b18120f7e52d83de87b9⟩,
⟨1640,0x12583e01c00d9054026010e06a030815c050020,63,0x36bc5e98bd5019e2ea4c17145b305a1ee45238eab1c7c366c6cc0d901b2e60b0b5c9712054259a0b32966b07e21a743348af80cd05454ad795b10f7429bc66e0ce80616342866f8f44301a1ef8c018e5419c8037000b963a3048385cc0d05641d0019a8c0c981630241efc29a18050f7a6050c0b8ce9⟩,
⟨273,0x3e01c00d9054026010e06a030815c050020,69,0x17a32faa3174ac690251eac56306310c6c1a7a133831f0eab2c222e20328098f1b8c37040690ea61ba82a1835a0dff137a26f0b740e3e161e59a8b3396652cd627104d404da0d30516c4ba0111165657dc57d86680ac8385c740181a0cd4037072a18190a686058c0298120f7a1efc6720cdc197a6050c0b8ce91a14337c7a20017⟩,
⟨1640,0x36f9b4ed9084001fa0f407883701920c405d02c0122087,2,0x7c911d4⟩,
⟨1641,0x6f5f69da6ecff67472ec24b08003fc1fa0f807a03c41b80c904c024010e07801d00e0060029,24,0x2fe04ff8810083c2c34409c05a096e1bb836f001d827107e20190c0318090274005cb49155630326058c09180c⟩,
⟨1641,0xdebedf369da6ece8e5d849610007f83f41f00f407883701920c405d026010e07801d00e0060029,9,0x668239419a4c070a4d30326058c09180c⟩,
⟨1642,0x375624b08003e01b20a804c021c0d406102b8104052020,47,0x5305d48dfe0cd25454ad795b11c2e56907538eac1c263a047020b2c165a2cac5950507119a1fa867416922d5604b000b8532300c14c027e12a10b4a6024c0c981630246030c02853405b059acc15830b3028605c6748d0a⟩,
⟨3986,0x1bd712584001fa0f807883801b80da06c832413009104382000f206102b8100040018,40,0x226e449c60e13000d5218f06ff84f309c02708266096f155e51745728ae20d6a14b0b888a4d09f84a842d294340a60602435a16ec3024603068514ca15f06034c0598050a686050c0b8ce9⟩,
⟨6188,0xcff674422010007e83c41d00dc06802c006002f0138080022008,6,0x1b69127043420f01cf883f⟩,
⟨1233,0xdeb892c2000fd07c03c41c00dc06c832413008704001e40d406102b8100052020,61,0x4d1072c0e6c0e481ad043408804e2007e03862098c1616b12ca65a1c6d90db01bfe09c41438144017210a81f880641f24339000d813a2cbc5a4809600170a646018c070a4d09f84a842d287eb17ce50d057c180d301614c0c0486b42dd86048c0618050a680b60b35830b3028605c6748d0a⟩,
⟨3986,0x375610007883801920ba04c022810007d03c81a80c205802b8100052020,44,0x21ce5e1cbc10aef25c21414a350623183858e875606b60d5251743fd8ce619bc25b850d0a25138239a8672180630125bb0b889816302460303f5943415f06034c0598050a680b60b35982b06166050c0b8ce9⟩,
⟨6188,0x358e1780b003801ba0da06c82000f206a030815c052020,11,0x201c67687fb19bc569035b15af1a6c33906740d0a⟩,
⟨1233,0x375624b08003e01e20e006c832413008704001e40d406102b8100052020,24,0x1d4e13447c90f440a6060b0c0b18123018601429a02d806163428096166b002e6024c0a181719d25c44b76182b⟩,
⟨3986,0x6b1c2f00f807802000f207003501840ae029,8,0x1c1428a8b1d080e1c80339066e07eb⟩,
⟨297,0x6eac4960f807883801b20a804c021c10007903501840ae020,37,0xadd025225b8bc3975202a62700bd90ba91bfc493c26894342d245c4409600170a606024c060af80cd4337cc06980b300a14d016c166b30560c2c6851814302e33a43f58111⟩,
⟨297,0x375624b07c03801b20a804c021c10007903501840ae020,51,0x1ad45778ba90a584720a65145d28d4054c1ec0ea712dc3ab034900bd141c270066c0f92101c04a4672180625425a48b7617110258005c2981809302c6048c060af80cd4337cc06980b300a14d016c166b30560c2c6851814302e33a43f58111⟩,
⟨1233,0xce8892c2000ff07e83e01e20e006e03641920b004c015c080036,28,0x28425600aff156b2b6c5304a7392502fb05fb8bd797852f065e10bc10aef28d451744b7097419d0532857c180d30166050c0b8ce9⟩,
⟨6188,0xce884001fe0fd07883701b40d906802e81600a0048822010e07903501a40ae029,21,0x13da27fc3d44bf815b1208c50b4ad20db91b6a20144038dff19c833a0c0a181719d26058c09180c⟩,
⟨6189,0x6c8c2000fd07a03c41cc0dc06c83541a00c905801c80e006a,5,0x141f2c0a3804a8a95b6⟩,
⟨6190,0x3b20da06802e81600a004d8244110087,4,0x1dcc5d04bd697b2⟩,
⟨6191,0x6c8c2000fd07883701b20d5068032416007903a81c80e006a,4,0x1bd660b46ec0e6e⟩,
⟨6192,0x1a6ece884001fe0fd07a03c81e20e806e03401740b00500244110087,6,0x9ed13fe1ea25fc0823142d⟩,
⟨6188,0x49617808003fc1fa0f807883801b80da06c8324182098048821c0f2076035015c052018,32,0x1ea24f808238ee52ea45d04aa998302b6c4940c170e6e143e60b08ea0f310a5833a06850a4d09f84a842d287eb286814c0c049814302e33a4c028534⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6193,0x1bd712584001fe0fd07c03c41c00dc06c832413008704081e40d406102b8100052020,53,0x4d4072c072464681ad04340880110807e2d62594c4130db00ea20a1c0a2042a04f20fc4032182c13881344672001b02745978b4917110258005c299180609f84a842d287eb17ce50d057c180d301614c0c0498050a680b60b35830b3028605c6748d0a⟩,
⟨6193,0x375624b08003e01e20e006c832413008704081e40d406102b8100052020,45,0x12f8282a4b549f012cf1d463a94b1c17ee2f685678bf997b92f5c5eb492815af306233a00960017149a14c027e12a10b4a60247560d9829943a9c6cb8af8301a602cc02853405b059acc15830b1a146050c0b8ce9⟩,
⟨6194,0x34dd9d112583fc1fa0f807003681b20c906082e81600a004c024410e036,12,0x2b003e04ab597401eb85e18990946a28ba25b84ba12a1⟩,
⟨6195,0x3820da06802e81600a004d8244110087,4,0x2e803b98bc31782⟩,
⟨6196,0x13607f830417e07601c00dc064026,3,0x1d0ca350aaf⟩,
⟨6197,0xdebed3849610007f83f41f00f407003701b40d906482c013009104381e40d006102b8100052018,55,0x13e4270061a09a80d205c00c6c1c6a3188a7791d2193c3070bf718331eb85e0c572983400cc016c3aa02791252370450f8a16138860c8798852c1a1404e800b85a525425a48b4f96c92e2214c0c049819302c6048c060af8301a602cc0285343028605c67487eb⟩,
⟨6198,0xd3767472ec24b094026012006801d00e0052005,7,0x10a813903f100c86018c04813a⟩,
⟨6193,0x1bab12584001f00e006c832413008704081e40d406102b8100052020,45,0x1835239060d8ad795b11c145690b1d0e40101c60c46720ce82d2404b000b8532300c14c027e12a10b4a6024c0b181230182be0c06980b300a14d016c166b30560c2c6851814302e33a43f58d901d4e365c7560d98⟩,
⟨297,0x1bab12583e01c00d9054026010e07903501840ae020,47,0x2184a0a875a15ca012829611c82f0e0a9c0a998362f642ea46ff124f30623ab06cc01290fd6005cb490532300c293429804fc25421694c04980c15f019a866f980d3016601429a02d82cd660ac088830b1a146050c0b8ce9⟩,
⟨6193,0x1babdbe6d3849610007e83e01e20e006c832416009804382000f006102b8100052020,56,0x2fb05fc0ab70c6229ce55f422d0c1c0d621aa466e8eac09a200ec215160707e20190a0e86682aac1ad0b760532300c14c027e12a10b4a6064ad895af2a2a56907408ce80258005cc04981630246030a650af8301a602cc02853405b059acc15830b1a146050c0b8ce9⟩,
⟨6199,0x1bd7d3769033a20f806082e40f007103400e8052005,18,0x543018a066821386de075400cc016c3a7896f0e3609c8a2e8a3e02745a48c0587d6⟩,
⟨6200,0x12585802000f807003681b20c905e02e0160098048821c10006102b8100040018,16,0x15c21ad429612a10a606024c09180c15f06034c0598050a686050c0b8ce9⟩,
⟨6193,0x6eac49610007e83e01c00d906482c013008704001e00d406102b8100052020,41,0x45c08220fc4c1c18370fac3810407183129943390b76012c002e14c8c030a4d0a6013f095085a530126064c0b181230182be0c06980b1c2e384cc02853405b059acc15830b3028605c6748d0a⟩,
⟨6201,0x34dd9d10e0040016e0b0050026c08003a,5,0xa4128ba2be0c06980b⟩,
⟨6202,0x3757b4e133092c1fc0fc07883801b80da06a83101820b004c024410e08003081600ae018,18,0x1dd8cdd1d585bb0c158532300c14c0c0618050a683a9c232852c30126050c0b8ce9⟩,
⟨6203,0x3757b4e12584001f80f807883801b40d906a8324160098048821c10006102b8100040018,33,0x6a91838197828b863c0a5e4c20c1d145b30722b9435a852c1a145bb0c15853009f84a842d298093024603057c180d3016601429a1814302e33a4ad79515⟩,
⟨6203,0xdd5ed3849610007e03e01e20e006c832416009804382000f006102b8100052020,57,0x17d82f0a50b0577958c28d43188756045a08ac1ac0354865e28ba13e44b70974014400ec215009107e20190c1d95560d6859e0b760532300c13f095085a530322be0c06980b2b483a04674012c002e6024c0b18123018601429a02d82cd660ac1859814302e33a46850ea7⟩,
⟨6200,0x92c2c010007c03801b40d906482e0160098048821c10006102b8100040018,21,0x13000a5e2b949fb92e10d6a60e029612a10a606024c09180c15f06034c0598050a686050c0b8ce9⟩,
⟨6193,0x375624b08003e01c00d906482c013008704001e00d406102b8100052020,41,0x45c08220fc4c1c18370fac3810407183b30623390b76012c002e14c8c030a4d0a6013f095085a530126064c0b181230182be0c06980b1c2e384cc02853405b059acc15830b3028605c6748d0a⟩,
⟨6203,0x37af9d1cbb03e01820ba05881e00d406102b80e8052020,16,0x8221170702080e07e250d08e4090e19c86050c0b8ce930326058c09180c⟩,
⟨6204,0x3757b7cda7092c2000f407883701b40c906202c0130094048821c10206102b8100040018,42,0x34b10320cbc44d09fb863c0a5e4f6898414151d5825bc5578d9a30722b94753983323a819a0798852c2cfe60ac526853009f84a842d2980930326058c09180c15f06034c0598050a686050c0b8ce9⟩,
⟨6205,0x24b088018409a0300148080022005,2,0x588458⟩,
⟨6206,0x10007e83c41d00d506803341820b0,5,0x17d82fe050aca73957d⟩,
⟨6204,0x6eaf6f9b4e12584001f00f407883701920c4058026012808704081e00c205702000a4040018,50,0x87397872f042bbca350eac1b343a9cc1f1538183860f4a2e896e007610a804883f100c860f0aab0f442cbc14c8c03053009f84a842d2981915f06034c05963a2b483a04674012c2cd660ac00b98093028605c674981630246030c028534⟩,
⟨6207,0x1b4ed37092c25010007f83f41f00e006d03641920b805802601220870388100052018,29,0x14151f2021846ee178202921c7457118320a5804e800b8a4d0a606064c0b181230181f5827e12a10b4a6024a650af8301a602cc028534⟩,
⟨6193,0xdd5892c2000f8070036419209804381e00d406102b8100052020,53,0x41107e260fc7538eac1b2260dc3eb0c911b243810407183c30623390b490a4d3032385c70995b1242256bca8a95a41d0233a00960017302c6048c06183b15f06034c0598050a6813f095085a50a6014c816c166b06163428c0318093028605c674982b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨297,0xdd5892c1f00e006c82a013008703501840ae020,62,0x98011370a5e2b947a485170a5830701f88e04175e114c5da8c9e2f0e5d0402b82a72f642ea46ff124f306260ecad78e172b48384c740812915f019a8c0c981630246034c06180b300a13f029805320a6804b016c16bc2cd660ac66e0ce806166018c049814302e33a46850cdf002e04442d292a1⟩,
⟨1642,0x364411904c01e40e006a0308168082029,5,0x18160ffc604859587ee⟩,
⟨6193,0x1a6c02080e8062029,3,0x209c3e387c5⟩,
⟨6199,0x1baace8092c2000f807883641920b004c021c0d406102b8104052020,50,0xbec979628584220b0d1027165c37786ff8687021001acc1891d4302454541f703f1302c3858ad3046630323944740066a1c98339066e0ce806166050c0b8ce91e886090af08a6f300614d0b35968f2cd05aa4b34812b300a342800b87ea⟩,
⟨1642,0x1b2208c82600f206a030815c082029,4,0x102819a85878cdc⟩,
⟨6203,0x37540f8078036815007803501600ae03a0148080032005,6,0x788e10119c33707288ce4⟩,
⟨6199,0xdd5674049610007c03641920a804c021c0d406102b8104052020,21,0x17fe239e6048c1b83f1302c60ec23318191d0019a80958534300629bcaf098051a14005cc1207ea⟩,
⟨6204,0xdd567444960f807002a013008a03501840b005702080a4040005,28,0x14265c3440416a7024c141c46684fc05b019a85958e171d006068c0c98163024603066e180906166050c0b8ce90b4a4a84c1207ea⟩,
⟨6199,0x12583e01c00d9054026010e06a030815c082020,31,0x1fcc094006b30622eacc09181630323a00b47866a2cd004ac29a183714de6014c1e07ea19c80c2cc0a181719d2342866f8f44002e0444c120129⟩,
⟨6207,0x6f5b755ac7cbb082425010007c03c41b40d906482e810e08103c81a80c205701d00c4052019,25,0x42507e20bc0334006a2a2a56bcad88e171b362020ad2181a1ca860646720ce806166050c0b8ce9002e6090726090e⟩,
⟨6207,0x37559d012584001f00f1070036419209804381e40d406102b8100052020,53,0x1553285856d8a0b17da24a02b944320eed305c60cc03511d423680f641f703f12ffc200c2169812302c60fc095090e0cd639306720ce81e88005c95098242bc252d853798032cd65994b33168f2d2c59a0b54966905b014d0c02830b3028605c6748d0a⟩,
⟨6208,0x3e01c00d9054026010e08003c81c40d406102b8100040019,5,0x69201e2342800b8111⟩,
⟨298,0x33a024b07c03801b20a804c021c10007903501840ae020,11,0x4a833598401a14005c0889824025260dc29a1805⟩,
⟨6207,0xdd5674049610007c03801b20c904c021c0fc07c03c81c00d406102b8100052020,75,0x48bc47a81cd2c5e4bb096a95212fdc4580ba1103c30665e0cbc10ae5282a3d4442a076d10c80bc0025006a23685698a6503d907dc0fc4bff08031c163aac753042d30245900c1418161c1c384071f183f19c833a07a2001b002e4a84c1518242bc252d853798030ab00a90b3596652ccc5a3cb4b16682d5259a416c0534300a0c2cc0a181719d23428487066b⟩,
⟨4682,0x37adbaad63e5d849623111488744121fc09404001f00f106d03641740a804c021c10207903501840ae04001d00c4052019,45,0x135923d850b456c924a23c24c0ca0a944c28b63e1c7c883f12838109486f876d05e04ff8025006a2b5e4844ad88eab1b362020ad2163a1ca860646720ce81e88005cc12055805480c2cc0a181719d236406cc090e⟩,
⟨6208,0x6a6b3a024b0e0066823210006401e80f206a03081600ae04001880a4010005,30,0x5ff945b18ca2b745d78bb1236801541ec83f110062eac216981219c83370c0a181719d25784a5b0a6f30066014b3296962cd05aa4b34890e⟩,
⟨298,0x19d012583e01c00d9054026010e07903501840ae020,44,0x249438f8c0b18402fdc5e1cba917b02f5c5eb4bd9124f307e19ac5238d981b20365c0950cdc19be005c09498372bc252d85379803054859acb3317122cca5a3cb3402d80a686014088830b3028605c6748d0a⟩,
⟨4682,0x3699a3ece8092c2000f207883241880c1058021c080010,24,0x27fe4f84b059416204e50b0a1590882aa65f68bcb8ae51dda60cc8ea03ee1e884a84af094b623680fc4c019805⟩,
⟨298,0xce8092c1f00e006c82a013008703501840ae020,62,0x98112a221be3dc089b8c1e15ca3d245d78c9e2f0e5d48ba0828a2f5a5ec85d5924f249446d052217fe121c604833595152b5e0fc4c0b0e4c1c2c5698233163e303260ec7288e8002540a9016c0534300629bca5b15e1300a339066e0ce806166050c0b8ce91a14337c7a2001702224a840949837⟩,
⟨4682,0xda76c842f012803c81a00b005701b80a4048008,5,0xdc1142c09e44e207eb⟩,
⟨6203,0x3645ac706e83641ac09b,3,0x569096295af⟩,
⟨6207,0x37559d112584642000f807883801b20c904c01a80c205702000a4032005,36,0x9a22438755924a00d6366c6cc08080ffc393066e0d0a027439506720e803032385cc0d183b302c6048c061824254233a0152030b3028605c674966b2d1e59a0b879669⟩,
⟨6208,0x24b07c03801b20a804c021c0e206a030815c040019,14,0x3490d9001e2342800b8111306e3a00c0c9816302460300950129⟩,
⟨2046,0x12583e01c00d9054026010e06a030815c040019,50,0x577978728d45174bd9096e121c493ca650eab249401acc1f8d9b1b30202071f07fe30805c3cb4796692cd059ac15202d819b80c2c6850cdf0274044400b982415ee6050c0b8ce9306e39506720e803032385cc0d1816302460300950129⟩,
⟨955,0xda769b44cc24b0b003f01e20e006e03541880c1058028013008704001fc0fa06102c015c030010,12,0x776337475685300a620fc4299180630126050c0b8ce9⟩,
⟨6208,0x1b4ed9169b73fa26612583f01e20e006e03101820bf058028013008704001e40d006102c015c0700370188080030010,36,0x6e6138032f03a10c78218498414151d560eecb7516791d4c5c3cb8597111426337072a0ce40a6856902988ce8302c604852684fc2542169429818093028605c6748aaf⟩,
⟨6209,0x36f9b4ed91674449610007c03d01e20e006e03241880a804c021c0f206803081600ae04001880a4040018,52,0x9c012fc160063c143e492898417112d3e5a486cc8d9b30802710557896f28b62b94c1c98330cd047501f703f10854144c7a2013a002e602cc0c8e54302c6048c060ce40fd614d029918060a62293427e12a10b4a50d057b853030126050c0b8ce9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨6200,0x6df369db22ce8892c2000f807883801b20c904c021c10007903401840ae04001800a4040018,55,0x50544308eab0ea20eec572896f28b63a98c19945d0cd03cc428c06b4307002e40a398362dd45a3cb87970e2e22284c66e0d0a002e602cc0c8e5419c81facc1d8532300c293427e12a10b4a56c4a8a95a40a6233a0c0b1812301850d057b853030126050c0b8ce9⟩,
⟨6210,0x6ea76f9b4ed37674449612808003d01e20dc064831013008704081e40d006102000c0052018,32,0xea221844b7941515ca60e46cc98330cd047507988518028e60d800b980b30326058c09180c0fd614c8c030531149a13f095085a528682bdc2981809⟩,
⟨6200,0x24b07c03c41c00d906482a013008703501840ae020,50,0xc1f1538183860f41f886682cb8366cb481692308460e0c2088082aac50d07260d0a19be005c0888af7306e39506720e803032385cc0d183b254214c8c0305302b625454ad205310ffc6024c0a181719d233a0c120129302c6048c06012a⟩,
⟨1717,0x12583e01c00d906482a013008703501840ae020,65,0x84e0e5037506e0874f0e3a60e428406b500cc3cc48e40518028e09c8c1b16ea2e025a3cb43170f2e1c5c2c50986921b20203871f183819c833706850cdf0274005c57b98371c2e60683f58e8030320444c1d8532300c14c027e12a10b4a5454ad205310ffc6024c0a181719d233a0c120129302c6048c06012a⟩,
⟨6200,0xda76c8b4db9fd133092c3f810007883801b80c406082fc1600a004c021c10007903501a00c205802b812406e0310148080030010,23,0x2ebc0aa0c1c2d725a3ca73970e2e1661005098ce419b8005c3f595a40a626024c0a181719d233a0c0b1812⟩,
⟨6208,0x6f5f69db2103c81a00b005701b80a4048008,3,0x4928b889692⟩,
⟨6200,0x6d3b6459d1125889043a1fc0e006682000f807a03c41c00dc06202a013008703c81a80d006102c015c09204001880a4040018,39,0x4398a0a8eab1b3661006cc183812de516ca4e8ae515ba2b7c21505131e8804e800b980b30323950c0b1812301833902988a4d09f84a842d282a7061650d057b853030126050c0b8ce9⟩,
⟨6200,0x369db22ce8892c44821d0fe070033410007c03d01e20e006e031015009804381e40d406803081600ae04902000a4040018,32,0x29ce30706cd8baf1426015cb8716ba2d1e5a40b4901533070337000b8af73032395067207eb2b4814c4c048ce8302c6048c0602a706166050c0b8ce9⟩,
⟨297,0x92c1f00e006c82a013008703501840ae020,48,0x2d225c400a98a130d24364071f18382fdc5e1cba917af2f5c5eb4bd90ba91bfc493c35a95152b62569029887fe30761fac70b8e8030346064c0b1812301804a8c1b982402524a8466e0ce830126050c0b8ce91a14337c00b8111⟩,
⟨298,0x33a011907c03c41c00d9064830416e09804381a80c205702080dc062029,65,0x134924a027b0bd78edc2e7c5cf081b036d299400807530b7101ac37786d784810ac0093849308d811aa60c43e28ce80fd4517406e04da2ccc59a4b3c966504d05a3cb3402a40a680c2cc0a181719d204e800b8e8526de38587288ce430246058c0c83ee1e88472c8ea03f108cc3a003351824305659acc019805⟩,
⟨1682,0x41206a02080f405c00a,3,0xbc04230a50⟩,
⟨298,0x33a011907c03801b20c906082dc15009804381a80c205702080dc062029,14,0x708012a11ca3944672181030246058c0c8e800cd46090c15966b⟩,
⟨1717,0x334426704c02280e406a02c01040780300148080010005,8,0x47c04a006e05342d1e59a009587ea⟩,
⟨298,0x67401f00e006c82a013008703501840ae020,63,0x55f460f1428175e3278bec0ea605145ec006b0dde1756493c1270e10025460c43e288e5121c1ad434918103024605870b18191ca23a00742866a04d06090b47982b2cd05998b3584da01b80a900958534300a339066e030b3028605c6748d0a19be3d1009d001729ca1fa857d811112e8516cafb8129⟩,
⟨1717,0x1b2107c02000d405802b80f006e0320148080032005,12,0x1d0060ac06a16692cca59ac06e02d806166050c0b8ce9⟩,
⟨2046,0x1bd7cd189282000e0048822010e07903501840b005701d80c4052020,34,0x7740626235e17ac31e04f309c05b7025e0daf0ea605683f389c11380271067218093028605c67480170fd425d0a2d95f7121c23a847694e515f65a7cb761711⟩,
⟨6199,0x1b7cda76c842000fd07883641aa0c905d02c0122087,4,0xcd05454ad795b1⟩,
⟨6200,0x3757b7cda76c842000fd07c03c81e20e006c83241740b004c024410e080030815c082037,14,0x4cd0e3a1d5850b0a1697d82f604940c1b8ce82e4a60acaab11d4⟩,
⟨6209,0x4941c008003801740b004f8244110087,9,0x12e1263a3ba08d7930928ba516cafb94e5⟩,
⟨6209,0x9282000f107003241740b004f8244110087,7,0x5cfcbc29049308246bc7a794e5⟩,
⟨1225,0x1babce889282000f8070036419209804381a80c205701d80c4052020,62,0x254903201b244d48d612e11b7834d860e050509921a5835b06a909c016c02ca065e0c786104753983823a8385cb1d0e041c263a043ff16ec2cfe60ac3f5090e11da1f6046c053407e20fb829906b5124c235447514e530326058c09180c12e857dc00b8d0a300c6024c0a181719d23d102158afb⟩,
⟨1225,0x7c03801b20c9054026010e06a030815c062020,57,0x3a503660dcc35884d22dd45948b3c84e00cbc5c3cb85863c0fd061044e20e171c7c3a00c0d04c907dc0fc429905340d6a249846c08d5119a1f60476842b0f8e23a8487180630126050c0b8ce91a14337c7a2001b002e044457d94e512e857dc0949819302c6048c06012a⟩,
⟨1717,0xd90899c1f006a02c015c0820300148090040019,14,0x74002872d1e60ac13a966805ae0a9016c0ce406166050c0b8ce9⟩,
⟨2046,0x37579d108003c81e20e0064830416e0b004c01e40c205802b810406e0300148080030005,34,0x8d793200c783ab00a20650131e1d94557867d150c3a9c6ff8a2513821ad028317112dd85aacb49182b300c6024c0a181719d21fa8a2e9812301814d059589c4⟩,
⟨6211,0x3755ac713383e010007903801a80b005702080c0052005,26,0x23f06921ba81d8c3a8805f1b82051c139071c2d1e5c38b86099d1c2e2020c0d0cdc06166050c0b8ce902741fa84ba1819⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨293,0x33a226708003e01c00c906082600f206a03081600ae04101800a4040005,33,0x67d0eca2a180a20a2523965c44b5596920ffc60acc2187e12c7404944e207e316563390c0318093028605c67487ea12e8516c35a9819302c6048c06013a⟩,
⟨2046,0x3757b7cda76c8734624a08003e01e40f107003641920ba058026012208704001840ae030,12,0xc8e18f0c1c184130126050c0b8ce915f625d0afb8f31⟩,
⟨6200,0x66e82800c1050826012208002080dc060018,4,0xa1646b08d78534⟩,
⟨2046,0x6eaf6f9b4ed9089282000f807903c41c00d906803241600a804c024410e080030815c060018,30,0x9ad934928564940bec17af2f0a5e0cbc2131d30705134a3094ab0ffc33a0c049814302e33a457d897428ba516cafb94e50a685aacc159556⟩,
⟨2046,0x36f9b4ece889282000f807883801b20c905802a013008704001e00c205701800a4040018,29,0x3b05440fc43ff06b40cf80c2c68500170fd42bec4ba15f70a646018c049814302e33a4b1d0e812d565bb0c158e8030326058c09180c⟩,
⟨6200,0x36f9b4ed9084001fe0fd07c03c81e20e006c83581920bc0580260122087,9,0x14a9306e56bc92817b02fe050b48ea1556⟩,
⟨2046,0xf807883801b20c905802a013008703501840ae020,64,0x193c50b011097d701064ddc242947f2c34409c65c8ddc00761db405a80b7054405101f8983829943a9c7560b2c165a1ff865e8ce806161fa84ba145b0a641ad409d180630126050c0b8ce92c743a04b2f169230563a00aab1819302c6048c060e171c26049426495f729ca2bec0948111002e337c685012a⟩,
⟨59,0x7c03c41c00d906482a013008703501840ae020,32,0x54400ec1f88a6c239650d03ff030b12e814c835a9819302c6048c06013a300c6024c0a181719d20494264812a2bee539457d81290222005c66f8d0a⟩,
⟨59,0x3e01c00d906482a013008703501840ae020,21,0x126165438fc01d8e13024a13246850cdf1e88005c0888afb29ca57dc0949819302c6048c06012a⟩,
⟨293,0x1ac713387c02000b004001e40e006a03401840b005702480e0052005,31,0x38d43930dd4031c50a06ee0dc1193c385c13c015430345ae4b4787e130565c38b86170b136c057c4e10ce4027425d0c0c82a706166050c0b8ce9⟩,
⟨293,0xce8899c3e010007c03040d406803081600ae04902080c4052005,36,0x1d4e55f46ea8c1c285005745d78c9e1bb836f002b82782d785a4870b982b1c08384c74001250fb023a84870cdc02741fa84ba1819302c6048c0602a706166050c0b8ce9⟩,
⟨59,0x1f00e006c82a013008703501840ae020,36,0x1c2e2c04740181a30485c38c15968f2d240b8009297d82f602ea46ff124f00766064c0b1812301804a84ba15f729ca2bec0948111002e33701859814302e33a46850cdf⟩,
⟨273,0x1b2108c83e013006a030815c082029,5,0x66a1d006090c15966b⟩,
⟨293,0xd37026010c018,8,0x1d7c4448c0118050a6414d0c031809⟩,
⟨59,0xf8070036415009803501840ae020,66,0x925073409a23718c0294c121d6600c7558e3e249e60086cc0d9025725328bf697ad1d7c3af05098ea62b623b3487f0e170b165690c1d8ed625423a00c0d081b30482be057d970f2d1e60ac08896692cd059ac15202d80ab0049472a1819302c60483cf0ed71db000ec6720cdc19d060241859814302e33a46850cdf⟩,
⟨273,0x4001e20c906082f81780b8050024411c088,5,0x17852e7e4c7482491cb⟩,
⟨294,0x1ac713382000f206a03401840ae03c01c00c0052005,19,0x11f86ea076300be370470b814304e41c78c0d168f30565c38b8617111384606409d0974⟩,
⟨294,0x33a397613384001f00c105f02f01500a0047022810007903501840ae03c01c00c0020005,15,0x4441f708101bfc04983de9814302e33a4c0b181230180fc4a2e945b⟩,
⟨297,0xce8e5d82000f8064830417c0bc05b825811c08703c01a80ae04101b80a4042010,38,0x8e4071814d85e084130edc066a016c6ee0dbc029209c838e0e04101c04441f70ce43028605c67487170e1a04e800b86c00fd40fc4a2e8e171c265a48c158e8030326058c09180c⟩,
⟨294,0x4001f00e0054026010e06a030815c082021,41,0x14c175237f8094969230563a000930f4f1f5e0fc4a2d897425c24c2429915f70d961b183f506d00da2153436906c0300c1c5c386841e30121c1c3de9814302e33a4c0c9816302460303850017⟩,
⟨297,0x34dd9d10e004001820ba05b82c0080021,9,0x13da27ee503c57107180e2e6034c05945d⟩,
⟨298,0x67442000f807003681b20c906082e8130091044021c100079035015c08003601880a4042019,29,0x7d61c7c1748c158e8f0216560040711d223a83d70c19812912dc25d06720d0a0e2e6058c09180c002e16949508afb23906050c0b8ce9⟩,
⟨298,0x33a210007c03801b40d90648304174098048822010e08003c81a80ae04001880a4042019,23,0x385c3f4181a2e1e60acb34966b046813680950d0a30326058c09180c0fd60a901859814302e33a406e0017⟩,
⟨1225,0xd3767442000f807003681b20c906082e8130091044021c0fc07c038010006c021,21,0xe9a1d1e3a9c75615801c7c47548e911d41eb860cc094896e12e81c5cc0b181230184a8457d91c8⟩,
⟨298,0x8003e01c00d9064826010e07903501840ae04001880a4042019,34,0x71f183f305659ac11a04da099236606c80d9702540370152030b1a141c1cc0b181230181c2800b87060e001c203f583ee0e1a1c2457d841e30126050c0b8ce9⟩,
⟨1225,0x8003e01c00d9064826010e07903801a80c205702000d8052021,31,0x13246cc0d971f245c44c158e3e23a860cc094896e0e2e6058c09180c25421c208e407060e001c2838383ee0e1a1c2457d841e30126050c0b8ce9⟩,
⟨1233,0x37ae0b604001e40b005701f00dc062029,9,0x74312521d4c51289c02e225a7c3f589c4⟩,
⟨955,0x10007c03c41c00d9064826010e08003c81a80c205702000c4052021,65,0x4bd09b81d4431e08612610505475583bb2dd45a64b87970b1d4c2708c1b8e1710106068c1584d12a2a56bc557945b24a02b94c1c982e306647506740d0a0e2e1c50c059819302c6048c06070823901c0038387eb07dc1c34384841e0a68293438309c409921f5827e012a2542169457d98090e146050c0b8ce9⟩,
⟨955,0x8003e01c00d9064826010e08003c81a80c205702000c4052021,22,0xb1d87e11c1e0eec6851819302c6048c0607eb09921f5827e012a2542169457d98090e146050c0b8ce9⟩,
⟨2046,0x375624b08003e01e20e006e03681b20c9060826012208703f01f00f2076035015c052018,5,0x182c2e223ab0753982b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨4983,0x37539d108003e01e20e006d03641920c105d0280130091044021c0fc07c03c81a80ae04001b80c4052018,43,0x1d0c49482c0143e6100b88969f1d4c19a070b880830341ff8a8a95af2b622abc9280ae5307260b8c1991d419d03428c0c98163024603009d001723901fac3eb04fc2542169457d98093028605c67489c4⟩,
⟨298,0x4001f00e006c832413008703c81a80c205702000c4052021,45,0x18352b623828ad2183b1d583a9cc15963b1c8038f84070e0f26ee36606cb83bb09921f5827e012a19c833a038b8714302c6048c0605a525421c208e407060e001c2838383ee0e1a1c2457d841e30126050c0b8ce9⟩,
⟨955,0xdd5e9bb3a224b07c03801b40d906483041740a004c024410e08003c81c40d0050027813406c030,4,0x306422a445591c8⟩,
⟨955,0x4001f00e006c832413008703c81a80c205702000d8052021,58,0xa185082e025a3cb43170e2e16284c70b981a30480eecad78c6224a030708e91507193c5ebc0838f5c30662b7c6c8080902525174264896e19c833706740d0a0e2e6064c0b18123018005c950870823901c18380070a0e0e1fac1f7070d0e122bec20f18093028605c674812a⟩,
⟨1225,0x1babd6384001b40d906483041740b0050026c12208804382000f206a02b80dc060029,27,0x3b98ba097922f2e42208138dae2a2a5074a6511d42b4860ecb1d0ea7100a20406ff87fb138227003e69711305633906740d0a⟩,
⟨1225,0x37539d108003681b20c906082e814009b04c024411008704001e40d405701b80c005201b,43,0x19a07530e3e109e213841304fc0ea2052c15207411ba820141438dc10e3c5a3cb8717110fd05454ad88e172b4860ecc0d1824099233a0c04830b1a146064c0b1812301804e800b91c83028605c67487eb⟩,
⟨1288,0x8c01600ae03801b80a4032005,6,0x3484da06166050c0b8ce9⟩,
⟨2046,0x1bab12584001f00f107003681b20c906082e81600a004c024411008703f01f00f2076035015c052018,7,0x4940ad7982e0ffc475067412a1⟩,
⟨2046,0x3757ac712584001f00e006d03641920c105d02c0140098048822010e07e03e01e40e006a02b80dc060029,20,0x1b82382850b163b101c383c3ff05080e3c5c44b49166b3056339068518190274005c3f589c4⟩,
⟨298,0x2000f8070036419209804381e40d406102b8100052021,49,0x18420a105a48b358ea6306e5454ad88e172b4860ec4040e3e303460903ff0d981b20365c26483bb02540fb86740d0a0e2e1c3438a041e30326058c09180c002e169495087090e104720383070015f6602438507073028605c67487eb⟩,
⟨955,0x1ac705b02000f206a03401840b0057024810007c03701880a4020005,30,0x421072807b437500c7075a1b822ed470b804a04f20550c0d16962d725a3cc15970e2e1613444e10ce4303204e83f582a706166050c0b8ce9⟩,
⟨1225,0xdd5e9033fa0c105f81f80d003801880a4010005,7,0x1d68430804a282a5a48756182b⟩,
⟨955,0x1ba910e87f01f00f406c82fc1780b604c01e40d4068030815c09204001880a4042005,46,0x87314151d56366cc200e17307638f8c0d18240992293427e050800aa36606c806ef0776339066e0ce81a141c3420f070730166064c0b1812301804e82d292a10fd60a9c185896c0e141c1857d98093028605c6748aaf⟩,
⟨298,0x1f00e006c82a013008703c81a80c2057,55,0x1503778e1713806068b8716ba30565a3cb48169202a60eec4b614a3293a2b9456e8ae32fdc5e1cba902a72f5e5eb8bd697b2175237f8927812a0616342838b87140f7a6064c0b18123018005c38411c80e0c1c0057d812619be6024385070700766050c0b8ce9⟩,
⟨955,0x33a20f804001e00e2068028013c09a030,11,0x36f063908a7116a5c10c158e8030326058c09180c⟩,
⟨955,0x4001f00e006c832413008703c01a80c205702000d8052021,46,0xc190ea71d5836446c903bb0fac17487478c622b0038104070c1c23a4475064f0f5c306604a44b7097419c81c5c2d292a10e10472038307000e0e3a00c0c98163024603038503ee0e1a1c2457d841e30126050c0b8ce9⟩,
⟨1225,0x69bb3a224b07f83701aa0d006082fc1740a004c0244110018,12,0x2ea85cf4890103822684fdc29793da26105054c0491c8⟩,
⟨2046,0x6eaf6f9b4e08003d01e20e006e03541920c404c021c0c205802b8100042018,32,0x1b3460e875604c928b604a45728ea7306619a08ea071730326058c09180c25421c208e407060e001c2838383ee0e1a1c2457d841e30126050c0b8ce9⟩,
⟨955,0x2000f8070036419209804381e00d406102b8100052021,48,0x150c062819a084e00cc016c4130dbc04e4052438e07d61c0820383ff04fc0a101f881dd8ce41a1404e800b85a530764a8470b8e132b625454ad20e8119d01c2057d98093028605c674966b2d2460ac7401819302c6048c06070a⟩,
⟨294,0xf8070036415009804381a80c2057,62,0x29793000a103dc089b896c1838381051f0ae515ba3d245d78bb5193c2b8cbc397522e82015015397af2f642ea46ff124f07765af0b358e1730565690c1d8e131d003a0409511c80e101c0038312a115f6049800b8ce830120c2c6850cdf0e2e1c1c3de9814302e33a4c0c981630246030385003b⟩,
⟨59,0x7c03801b20a804c01a80c2057,13,0x70915f660082a68ebe024a0498386803b30126050c0b8ce9⟩,
⟨294,0xbf02000fe07a03c81b80c2057,3,0x34dc6730cdd⟩,
⟨298,0x3755b7b0be03e01e408003e81e80d8041,2,0x53e8a81⟩,
⟨955,0xd6384641e007902080a4048008,5,0x81404fa38f8c15966b⟩,
⟨2046,0x1b7cd91674025012608003f41e20e006c83581a00c9045021c0d604101c00d8052008,26,0x78d15152b620fb8ad2183b1bfe10ac48714b62bc24a8402502642bee07144ba1803300a006c09d001730326058c090e2c⟩,
⟨3295,0x6df3645ac7ce8092c28010007e83d01e20e806c83401920a8045021c10006102b8104074037,19,0x3c68a8a83ee121c5690220983b10fc52d8af08b52254233a0c0a181719d2600cc029819⟩,
⟨4983,0x4d8182076034810407003701900c4052016,3,0x12e43a988d8⟩,
⟨2046,0x12807e83801b20c905401e40d606102b8104040019,62,0x78067d26ee57dca728cdf1cdc24a45430dff137813684e309c40ffc1ad066e0cbd19d029887100e2a0ab059a8b4316992d525c3cb3496e82cce6090c0d182b2c680eec152013a002e3878c0b18121c583aac0930b2b2e3e599470e0e1a2cd60b603cd830b3028605c6748d0a304a370c6f20dcf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2046,0x1f00e006c82a00d606102b8104040019,47,0x714025099d0ff22ea43ff0ea602542cac66e0e191c3838a0c130e2d304a370c6f20dcf0036156015200f4002e3878c028e2a2d0c5994b8c96662e1e59a4740182b2cd60b603cd830b3028605c6748d0a30326058c090e2c⟩,
⟨3295,0x37adba9d6385f82f010106081e80f206e030815c052019,10,0x40a058b1c7c3a98a7b94fa1d560498759182b⟩,
⟨6188,0x8003fc1fa0f207883a01a00c105f02e0160040,4,0x2f0a2bbca1694ca⟩,
⟨6197,0x1bd610488142f013009404001e20d004001e40d606102c015c08003801b00a4028008,54,0x63283f817fe13d02f50c31144a11e06930e6a1d4c60b06ff83da121c51a8a2e804a04c8215848c093b038a25d0531085110f238647140e2a003604e800b8e1e2d0c59e4b50171915f62be07159814302e33a475581262e3e387070d18251b8637906e78e4c⟩,
⟨6200,0x13608003fc1fa0f20788340182076034810007003701900c4052016,7,0x60b0a2e983409761d4c4870dff⟩,
⟨6202,0x1b7cd646a6f2ec24b08804001fa0f407883a01b80d506803241880c105d02c011408703080c0052020,8,0x307a0fb860e0f1a307c005cc0c9816⟩,
⟨6197,0x12807a03c41c00dc064831010007903581840b005702000a4040019,67,0x38909f8940d307460e04948ea61bfe26f04e084da138c2710c1a86b419b832f47140e203006601406e00171c3c156015216662cd45a64b2d96962cd05ba0b33981a296c5690af08afb1c5433a0c12182b19be2be0715970f2cd26058c090e2c1d560498b8f96651c383868b3582d806166050c0b8ce9304a370c6f20dcf⟩,
⟨6200,0xbc05c02500e004001e80f207103701b00c205801c00a4010005,6,0x648076c0094320c6760814⟩,
⟨6197,0x4a01e80e006e031010007903581840b005702000a4040019,32,0x38a01284e007f9175260d471f18381c32386870e1816302438b000d80171c3c1560152182b2cd65a18b3297012cd05c3cb3482d806166050c0b8ce9⟩,
⟨6200,0xdbe69b849610007f83f41e80f107403701a00c9062030416006b,22,0xbed1166282a50b0712161a27fc3ce079716082fe03c68a0f942d1c503878c0c9816302438b0a5b0e2a⟩,
⟨6202,0x6df029c14c09804001fe0fd07a03c41d00dc06483100e006b030815c080031,29,0x5ea072018681c48c6c033e318860e153a2a703278c1c03da121c214443c8e1a17e438a8c090e2c002e387857d8af81c566050c0b8ce9⟩,
⟨6207,0x6b2353797608803c41a20c90180080010005,7,0x1fc1f88c1c044e4750a9c0c9e⟩,
⟨6209,0x34dc24b078830416206b,3,0x38909f8940d⟩,
⟨6200,0x1b7c0a7053026011008003fc1fa0f407883a01b80c906201c00d606102b8100040008,17,0x183f307060e8c090e2c002e3878c0198051c54610457c0e2b15f66050c0b8ce9⟩,
⟨6200,0xdbe053829813008804001fe0fd07a03c41b80c906201c00d606102b8100040008,8,0x2c105538aa8183830326058c090e2c⟩,
⟨59,0x3e01c00d905402600c2057,73,0xc1c0196539c1ed17ee02a61fe4bd70ba9249e60e07558e3e1b3636606c8183519be5454ad895a4307657849508af815f61ff8740181a30485c3cb4b165b2d725b10b65171f305659a4b3416662cca59ac07a02a405b0606429a1816304a005c38518053024370c70f0e2a0f3638b070e0e1a1bc8373c43c88511c5600ec674030b3028605c6748d0a⟩,
⟨2046,0x69004620f106482c0152091045021c06c02e,6,0x42c8fff1f144344bb813bf⟩,
⟨6197,0x6eaf3a010107c03c41c00d906482600f206102b8104040019,60,0x269a4d78aff10272ed85dacadb10882022545492817b22f2e1ff873706722c52289430b0ea709e817a8235846701dc037000c0ebe23a860085268b1e0d30600ca5b180519d05c4416593bf07ec00ec15082132cd60c2cc0a181719d217145068a322d5660ac59585a521fc4a846778d0a⟩,
⟨6202,0x6eac2020fd07c03c41c00d906482600f206102b8104040019,59,0x305ca0c15152b6450a4928176c2fb45ec883c10d127024f68477885412dc19fc338046d150c129869b0c1c144a1ad83548ce619ba3ab0b14963419d02f9cb55971105964efc50683f600760a84109966b14640c2cc0a181719d243f89508cef0d686048c0618352dd860ac5958d0a⟩,
⟨6197,0x375610107c03c41c00d906482600f206102b8104040019,43,0x41e0bb593811d70218400b8a4d01b825b833908ef08d6270454086851d4e60e8c05983521fc17141fb12a10b4a28346778b2b17ce5aacb8882cb0542084cb35982b1a1428c81859814302e33a49df803b⟩,
⟨6202,0x6eaf3a00f807883801b20c906002600f206102b8104040019,51,0x409cb0190882c225454adb142b24a05f68bd917970ffc19c830b0ea70bd411ac07700dc00303af834c0a4d21fc52d853792a129ca33a059596ab05964efcc1a9802237c00ec8ea03f13006601415082132cd660ac6850a3206166050c0b8ce9⟩,
⟨6202,0x37579d007c03c41c00d906482600f206102b8104040019,17,0x69807bc25d0afb8b523074601415082132cd660ac6850a3206166050c0b8ce9⟩,
⟨6210,0x1bd7ce884001fa0f107003241800a903c81840b00570208080032005,40,0x21a24e04bed13da285623bc42a157d0cfe19c060e0a860d52289427984f412dc119c07d00dc17ce5aacb8893bf22241ad0c09180c2dd82cac1fb14e50542084cb358a3206166050c0b8ce9⟩,
⟨6210,0xdebe7442000fd07883801920c005481e40c205802b8104040019,36,0x27104f6883c142c238252d4bb597da07e0600875c0ebd0030005cc211804300c602416593bf22241ad0c09180c2dd82cac1fb14e50542084cb358a3206166050c0b8ce9⟩,
⟨6210,0x6eaf3a210007883801920c005481e40c205802b8104040019,42,0xa1617da28383af44308eac002e293467300dc0ce423bc58d846b13822a043428ea730840fd834c94e517ce5aacb8882a1042659ac519030b277e602c8891814302e33a435a181230185bb0c158b2b⟩,
⟨6212,0x1bd704001e40b005701c00dc040019,6,0x2530a2508da2710b359711⟩,
⟨6197,0x1bab07c03c41c00d906482600f206102b8104040019,12,0x308460e8c1a803b16a457dc4ba184430562cac5190d0a⟩,
⟨6202,0x3f41e80e807283701b40d006683241880b0054824410e04c,7,0x4044bcb177026a03008abe135e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6210,0xdd5eb1f3a00f007003641920a904c01e40d406102b8104040019,81,0x17311db22150bb6176b1e82209c78613b730243070c1d15152b4837187200e0e1ba839b84788dff193c34d83390a2519da16e409002d40c2c4b5475384f309e824382f5063e08d6119c07a80ee01b8394c00c0ebe0b1a600868a0b1e300652d8af0980519c8337067418192cf05bb0b8882cb042659ac18585c60b4a2d48b5598093028605c67490fe254257dc4ba184430562cac5190d0a⟩,
⟨6213,0x1bd7d63e74449610107e83e01e00e006482dc15208803c81a80c205802b8104040017,49,0x10cd2a0c3e8c75c14e11b8c5dacbfe0e0a20f04344b1d93811c1e4f68477890e10822150557867f0ce030703520dd4150c37fc3548a2519da13cc27a04f73028605c6748a32165660645f396ab2dd85c445a910fe25426048c0613ab⟩,
⟨6214,0x37af9d112582dc15208804001e40ae0480208080032015,25,0x107827025dac9ed0eb81bfe23bc4870854002e283c33f867001b812982519814302e33a451916ab2e222d4887f12a1⟩,
⟨6197,0x3757ac707c03801b20c904c01e40d406102b8104040019,71,0x530cabe14501b8c257cbf90e0a20f84344b1d93811c1e4f68477890e10822150557867f0ce034d860e06a41ba839b85430dff308a1ad83548a2519da3a9c27984f409ee11ac2339846275660484b7180c308460d487f05c616a44a842d295f712e86110165821330120c2cc0a181719d2342801d8a32165660645f3966b2d565bb0b88982b⟩,
⟨6210,0x1babd4de9002020fd07c03c41c00da06c83241800b004c024410e079030815c082020,31,0x54549280c022f641ff834a8672150c34d860e0a250d6c1aa46730cdd1d5858a4b1a0ce819d228c8b5597111e884efc01d86b42dd860ac5958d0a⟩,
⟨6210,0xdd5e9033a210107c03c41c00da06c83241800b004c024410e079030815c082020,33,0x11622c585db47a88eac1f142abc430877b19cc25b834d0672163627045408ea730846050c0b8ce91a1420745190b2b2d565c44c15980b302460309df803b⟩,
⟨6213,0xce888c02000fd07c03c41d00e006c83401920ba0580260122057,15,0x580ca0d13da2c2256d8a1611c128564940bed17b219d06050c0b8ce9⟩,
⟨6214,0x1a40ce888c428013607883241800ba054824410e08003c815c082020,19,0x1d0c49389c410d819c84b6077b0eda3e288689770103a28c87a213bf27486050c0b8ce9⟩,
⟨6210,0x375624b07c03c41c00d906482600f206102b8104040018,56,0x12c441f055790061f6639c04b7069a21102c6c4e08a812a2a56d87539250308a5ec8bcb984630840fc421d0a4d2748171828385310a602d4895085a519d028c8b4f96ab2e2214c8c0318091e720494c0a181719d24efc01d86b42dd860acc09180c300a14d05958d0a⟩,
⟨6210,0x1bab07c03c41c00d906482600f206102b8104040018,42,0x813960321105844a8a95b628564940beb97b12f2c5dc0bb6976f1d4e405c4e0945b12e84e9467795f729ca610835a13bf19d0342859596ec2e2260ac79c81253028605c674803b30246030c028534⟩,
⟨6213,0x1a9b11805801fa0f407903a01c00dc06d03241880b0054824410e08003081600ae020,14,0xb0190273074422064f0c1c0d621aa46360c621f265e5c6748f39⟩,
⟨6215,0xda76c874dda40ce888c42f013607403241740b0054824410e08003c81a40b0041,13,0x97610d825b06ee077b20fc3e248689770103a28c87a20f39⟩,
⟨6215,0xdd5eb1c4960f007003641920a904c01e40d406102b8104040018,65,0x137f2836409c7560ddc10c21dec6730e70143419c858d8e6a15023a9cc22984714263814a8a95b11c14394cad2183b2c76390070783f1119410e84870a4d0b8c141c298853016a44a842d28ce419b833a0685081d14642cacc0c969f2d565bb0b88982b0a646018c0481253028605c674980b30246030c028534⟩,
⟨6216,0x1ac7ce8858026c0fd07903c01c00c405c02c015208a03c81a80d206403081600ae04101b80c4040011,22,0x3548c1c09e6433425e135e0ed237186e08e0a088610e8c0a181719d228c85959819302460304e20dff⟩,
⟨6216,0x3757ac707c03801b20c905802600f206a030815c082020,64,0x298638d4a7d033400fc3ab0419898f0cfa61201f898452a2a56bcad912502fe45ec88688ce82d3e5aacb760532300c60247a2001730246030c028534276a4000a2d81253028605c6748dff138458e84e68a860e7e39b86ea0a25138828c8a650ea7138225d0afb8d0a2e2260ac59594e5308e6108c1a803b⟩,
⟨6197,0x1babd6383e01c00d906482600f206a030815c082020,63,0x3e8c8f617ed2fe44844a6415a41c6a3ebc7f794b4066801f831e0eac106619404c7944d07e219f49d111bc169651145a2090e30905328737073f150c3a9c51289cd13822710a2d8974276a57dca7298473084005cc0281250a6414d0c1a97112d5660ac674180630126050c0b8ce91a1400ec5190b2b⟩,
⟨2046,0x1bd7da76c873a024b07a03c41d80c906202c015209804001e40b005702080d8040019,33,0x135e26a237183ff0dd40ce4289430b04f40bd4119c0770b1e2e225aacb358a32277e2d4852694b614de6050c0b8ce91d7c037000c10fe25426008c019805⟩,
⟨6210,0x348197607a03c41d80e506483101600a9045010406c031,17,0x43407e221648ea0fff20224344bc9976c27564d449a690d426bc4efc75f1802⟩,
⟨2046,0xdbe6d3b58f9d012583f81f00f407883b01920c405802a413008003c81600ae04101b00c4040019,36,0x23a80fc484402a12f2e090c8688dd4204e40046e316083084339875587fe0616606472a0ce4277e2934a5b0a6f3028605c6748f391d7c037000c10fe25426008c019805⟩,
⟨2046,0xdbe6b1f3a024b08083f41f00f407883801920c405802a413007903501840b005702080c4040019,28,0xd2a1a48b548eab0ce259a4b33184401f41ff8b14963406166050c0b8ce914642cac72a0ce41c2e2d4800c10fe25426008c019805⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2046,0xdbe6b1f3a024b07e83e01e80f107003701920c405802a413007903501840b005702080c4040019,25,0x2f3086219c4b3483f10d3a19a03ff030b3028605c6748a321656606470b8b5214de52d875f10fe25426008c019805⟩,
⟨6215,0x6d3b643a4011883a01920c005802a411408704001fc0ec05e02080d8060020,14,0xb8f96a515361a30438087810b237707ff900120fc4344bb80f39⟩,
⟨6216,0x8c01e80ec07403941880a9,2,0x9a8935e⟩,
⟨6217,0x36f9b4ed90e5d84600f807a03c41d80c906202a410e08003c81d80b0041010006402800a,13,0x3f10542475012190881ba8409c6e3160830905e5c9df8f39⟩,
⟨6218,0x33a024b04001840ae04101b80c0040019,10,0xb54966910fc03e800c10fe25426008c019805⟩,
⟨6215,0x37adb7cda76b1f48197608083f41f00f407883241880c005802a411407903081600ae04101b00c0040019,20,0x308e61246730cdd1d5658a4b1a030b3028605c6748b2b3032395067213bf1d7c037000c1802⟩,
⟨2046,0x6df358f9d012583f41f00f407883801b80c906202c015209803c81a80c205802b8104040019,40,0x865aa4b2d96520bd40a84b3496682cca02b01f8869d193c19a078d1847309403d43ff030b14642cacc0c8e17277e2d4852694b614de6050c0b8ce900303ce475f10fe25426008c019805⟩,
⟨2046,0x1ac7ce8092c1fa0f807883801b20c904c01e40d406102b8104040019,52,0x211060fc78c165b27566048b34096927ba5dac15097962ffc1a74c25139927364e8c1fb10dc275046f848707fe1e725454ad880181d7c5690c1d90fe296c57849508ce806166050c0b8ce91a1428c8595981a2c746090c1a93bf00766008c019805⟩,
⟨6219,0x66884ce09804382000f206a03081600ae03e01e00e0040019,9,0xd201b81a6000b8f4419c8516c26d0974⟩,
⟨6219,0xda76c8734424a070032413007903501840b005702080c4040019,28,0x1b8213186ea092613782090b350431086810081ef0ebe3096236046a8cdc197a6050c0b8ce914642cacc01180329ca13684ba15f7⟩,
⟨6220,0x6d3b6439a207e83e01e20e006c83241820b704c021c100079030815c06e020,21,0x14c11b8c56bc6ea125013785ec4bf7166a2ede5db034c10171e88337065e8ce81a1400eca6514f6⟩,
⟨2046,0xd63e7401fa0f807883801b20c904c01e40d406102b8104040019,53,0x1105264018f87558650155e21f433e8a860d6826f0b7416a92cd4599cb34840207bc604875f0ed83098612cc22145b12e853d89d293b52bee53943ff0cdc197a6050c0b8ce91a1428c859598191ca83390b1d18241c2e6068c1a93bf00766008c019805⟩,
⟨6219,0xda76c874dda40cbb08c41e80f106483101740a9045010406c031,14,0xc2113ff2c0e25a47ff900120fc4344bb813bf1e723af8c01090e⟩,
⟨6220,0x23007903c41dc0da06483101740b0054826c122087,20,0x208244cc81b16031dc85d00b988f5a204e5db4bb7976c2852422080891d4277e3ce4bcb97da⟩,
⟨6221,0x66881c00c004c024011407903501840b005702080e8062020,13,0x2ef086219c4b3283f10d3a0c2cc0a181719d228c85959803⟩,
⟨6219,0x1b4ed90e6881e80f207883801b40c906203001740a904d82600f206a03081600ae04101d00d8062020,30,0x8209842226640d8b018ee42e805cc47ad10272eda5dbcbb6108820224750c269797309624389df8a4d3028605c6748f391d7c43f8c011803⟩,
⟨6222,0x369dac7ce803f01e80f207883801b40c906203001740a904d82600f206a03081600ae04101d00d8040019,19,0x5aa4b34867f08d62a0475300f5309628c859598191ca8339006e001821fc6008c019805⟩,
⟨6222,0x6d3b645ac7ce8092c1f80f107003641920a904c01e40d406102b8104040019,25,0x9bd2cd43a9834c1844309c5454ad895a421fc52d8af08a6f16a44a8466e0cbd19d034285190b2b1ca83390b1d1805⟩,
⟨2046,0x6b1f3a00f807883801b20c904c01e40d406102b8104040019,27,0xf7820106982cd426f4753184412e857dcc2707fe300a337065e9814302e33a4685003b14642cac72a0ce43048385cc0d1835⟩,
⟨6222,0x24b04001c00b004101d80e00620280100064014005,11,0xf3803396962cce5aa0b5385c510de21142d28b52⟩,
⟨6217,0x1b7cda76c874dc24b11803e01e80f107603241880a904382000f207602c0104074036012008003c019,17,0x170c0908289430b0dd40b563718c24984830120c2c51913bf0b4a4a8406e0017⟩,
⟨6223,0x6df369db21ce8e68c49623010e84601fa0f807a03c41920c405d02a410e08003c81600ae04101d00d8040019,23,0x3d5476e13da2c10500cb08984909e813dc31e046701dc0b58c04830b146425b8c0a181719d23ce406e0017⟩,
⟨6219,0x36f9b21ce8892c1fa0f807903c41c00d9064826010e07903501840ae04101b00c4040019,46,0x9a8961126bc371806b8692123019c4b3496662cca613cc25984e2a2a56c4ad912502f645dac868907e01b8400079c801719d00c2c685081d14642cac70b8e4c277e00ec88912a116a425b8c0a181719d224384778be7⟩,
⟨6219,0x1b7cd90e7444960fd07c03c81e20e006c832413007903501840ae04101b00c4040019,23,0xfc0850043a20fa29b8bb598021d7a3b3475f184b121c6010c031809277e00ec88912a112dc6050c0b8ce9⟩,
⟨6199,0x6df369dac7d4de9032ec23007e83e01e40f107003701b20d506483001740b0054824411408703c81840ae04101b00c0040019,11,0x5bb0c239845306e34285959819277e56c8ad89515⟩,
⟨6199,0x1b7cda76b1f5379a211803f41f00f207883801b80d906483001740b004c022810e079030815c08203a01b00c0040019,28,0x307e3c68b2d9847054259a0b3583f10d3a60dc526830b3028605c6748d0a146460649df80171e7200ecad8951524a05ec86741803⟩,
⟨6215,0x21d0fe07d83901b607e83e01e80f107403701920c405d82e016e09b045022010e036,8,0x2a6242208730954295e4adca0a0974⟩,
⟨6199,0x1b7cda76b1f3a224b07e83e01e40f107003701b20c9058026010e079030815c08203a01b00c0040019,42,0x2d3863f0a7a5aa4b3616692cca613cc1b8cdc1a1428c85959812301816945a918472a2a56c492817b219d05fc8bf0179721a24000bb5907e303241f079c93ab12dc4a848891814302e33a49df803b⟩,
⟨6223,0x12583800f807903081600ae04101d8080032014,16,0x9e6119c2f596ea2cce5b74b5496a72d4c16dc2e28a32165616949508b52⟩,
⟨6199,0x6df369dac7ce8892c1fa0f807903c41c00dc06c832413008703c81840ae04101b00c0040019,39,0x169c02180ac2d52596cb36165208c059a4b34166525744f78150818127484e649cd83f6237c60dcc2780dc002e3370c04830b3028605c6748d0a007628c859585a525422d484ba0eaa⟩,
⟨6199,0x1ac712583f41f00f1070036419209803c81a80c205702080d8040019,44,0xb4e18fc29e96a92cd859a4b328213057c4e90a5a8a6e2ed6600875e8ecd1d7c60dcc258cdc30120c2c6850a3216566064b1d0e17303444482d28b5230764a84c12183519d04eac4b71814302e33a43ff003b⟩,
⟨6217,0x1b7cda76b1f53624b11804601f80f807a03c41c00c906202a410e07903081600ae04101d00d8040019,27,0x3718abd8dd41838289435497112dd8612475304f309e811ac23380ee05ac0c2cc0a181719d228c859598191ca8339006e0017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨6219,0x358e24b07c03c41c00d9064826010e07903501840ae04101b00c4040019,46,0x242013f1cd41a48b878ea60ce259a4b33166b30925454ad892502f644344c2700dc2000005c674030b1a1420745190b2b303239506720e17303460d472613bf00764448c09180c16a425b8c0a181719d21ff8c1b890e⟩,
⟨6219,0x1ac712583e01e20e006c832413007903501840ae04101b00c4040019,27,0xfc0850043a20fc29b8bb598021d9a3af8c25890e30086018c0498191c2e6068c1a93bf00764448950896e3028605c67487fe⟩,
⟨6224,0x1ba908c83f018008002080e0060020,6,0x33f8a812d523a98b34966b⟩,
⟨6217,0x6df369dac7d4d892c2300fc07c03c41c00d906482dc13008a04381e40c205702080d8040019,31,0x39a823f16a6309e24982e28a5030925454ad892502f6443441fb006701b8400000b8ce814642cac9df803b0b4a2d4816b030b3028605c6748d0a⟩,
⟨6199,0xd63892c1f00f1070036419209803c81a80c205702080d8040019,35,0x41f4bb583f61d7a3b3415082cb3092084cc28184b306e25b81858d0a14642cac72a0ce42c74609070b981a306a4efc01d91123028605c674981230181ff89508b52⟩,
⟨6217,0xda76b1f5379fd12583c41c00c905481e40d406102c015c0820370188080032005,46,0x9af13452c6837187558ea61ba81ad034a84ca10c21a484de89bc2dd05c3cb549699149a19c4b3516672cd25998b32984e01f4337065e830b3028605c674881d303239506720e4c277e2d4826d1844165628c84778be7⟩,
⟨6217,0x6d3b645ac7ce8892c1e20e006c832415207903501840ae04101b80c4040019,51,0x44cc81b1047208245c4c240ecf1da8580c9c6107820fa422085011d407e010e8a8a95b114dc5d98bc897922ed65cc0b9e15a430043ae475e8ecd1dac006000b9849121c33a0c02180630123428b1d13bf30164448c0a181719d26048c0612a1⟩,
⟨6199,0x6b1c4960f807883801b20c904c01e40d406102b8104040019,23,0x129823689bc2cce5aa8b538678309260dc5a90cdc197a6050c0b8ce91a1400ec59598241c2e6068c1a87fe⟩,
⟨6217,0x16e08003c81a80c205802b80f807803801b8080032005,5,0xd201f4037067204da⟩,
⟨6219,0x6d3b58fa9b12503c81e20e006482a410e08003c81a80c205802b80e0040019,29,0x16111b8c50ac7530dd40d6826f44de16e82fae288cb3516672eda03e880b801719b832f4c0c8e5419c84efc9d294e528b661104ba15f7⟩,
⟨2046,0x358e0f807883801b20c904c01e40d406102b8104040019,49,0x16111b8c3a986ea09bd137850ac511966a2164084c83f02be2ed65f6875c0ebd30966110a2d8974274a4ed4afb94e5306e6048889180c0ffc337065e830b3028605c6748d0a14642cacc0c8e5419c858e8c120e17303460d49df803b⟩,
⟨6199,0x69bb3a397610e86301e80f207883681920c405d02a413608702080e806c031,25,0x113c22824ffcabd9842206c580c7ad152f21103b98c2611d407e210e8526907b1e725e5c868900012dc4efc7a213a4⟩,
⟨6219,0xda76c844960f407903c41c00dc064831015209803c81840b005702080d8040018,46,0x3548c6c18363188ab11603204a409c84406b42dd45aa428398372e625e88bce17972ed85dac868907e200025b85190b2b277e14c8c030f441e720494c09180c0a6213f095085a5274814c0c0498050a686050c0b8ce9⟩,
⟨6223,0x1b4ed9086a01e80ec07403401920c405802a4122087,6,0x9a8135e2c0e5e587c49011⟩,
⟨6223,0x1b7cda76c841e80ec07403401920c405802a4122087,9,0x10272c104220c2417962ee05dbcc278f39⟩,
⟨6225,0x36f9b4ed9083f41e80f107683701920c405d02c0122087,2,0xb148668⟩,
⟨6226,0xda76c874dd9d111883c41da0c905d02a4122087,10,0x9ff93da2c0e3ffc7c490d12ee04efc7a213a4⟩,
⟨6226,0xdbe6d3b643a6ece883d01e40f106d03241880ba054826c122087,22,0x89e1041206c580cb988ee61e223d68813976c2ed658a0844101130985e5cc29184f23a84efc79c93a4⟩,
⟨6219,0x1b7cda76c8b58e24b07883801b20c905482600f206102b8104040018,59,0x3aac4cd16341bc2507c6e30dc11d4c375035a0a13137a26f0b75170d2e3e5aa8b5496a72d4a5aac33c043a07e26148c2595152b6256909d2183b09f814c42980b522542169466e0cbd19d034285190b2b30323950672163a277e14c8c031809024a6050c0b8ce930246030c028534⟩,
⟨6227,0x36f9b4ed9088c03180f407903c41920c406082a4122087,16,0x2358410482496031eb4409c844184f23a84efc79c8f41276a4e947a21797⟩,
⟨6228,0x36f9b2113388743f81fa07e83d01e40f107403701b40d906483101820ba0580298110087,13,0x147f26f25820acd1521294e530478d14c429de53d8a65145b⟩,
⟨6229,0x37539d111088741f80f407903c41c00dc06d03401920c406082e816e0a904382000f206102c015c06e020,35,0x5c344e916e82dd850708b006a927b443946360c1b27fe435063115622c0640947ad102721106050c0b8ce91e726048c0613b52f2e5e70bd110d120004efc7a213a5⟩,
⟨6229,0xdbe6b1f3a226711088741e80f207883801b80da06c83241880c105d02a410e08003c81840ae020,24,0x13825c3475316e82dd81ad0c2a98541a14606472a0ce41e726048c0609742fd85fc8868900028b64efc7a213a5⟩,
⟨2046,0x1ac707c03c41c00d906482600f206a030815c082020,58,0xb75170f0d6828948440dd4204e3718b04135e23d05134a5598552a2a56bc90895b12b644940bd917972ed85dac868907e20002710a2d8974274a4ed4afb94e530966048c060f391e88601409285340ffc4efc6741814302e33a4685003b14642cacc0c963a3048385cc0d1835⟩,
⟨6219,0x86423411807002600f207103501840b00570208080032005,23,0xbd042086720a7a18582d385c616a44a842d295f712e803b807d0cdc30120c2cc0a181719d228c859596aa⟩,
⟨6230,0x69b849621904c02000e206a02080f0070020,11,0xbd042086720cfe17185a912a10b4a602418596aa⟩,
⟨6219,0xdd56b1c1f00e006482a413007903881a80c205802b8104040019,40,0x2ed641f48de0eb81d7a0f2c1ef09c728b625d0afb94e530ac128c0f98004002e612c15082cb04260c2cc0318093028605c674963a161e5c40b36170b142637bc66e0e1730342cacc120a32⟩,
⟨6231,0x34dc24b0a0026010007102080e0040018,9,0x8ca0b8c141c5a912a10b4a6024c028534⟩,
⟨6232,0x1bd6dd4ea6f2ec16007c03c81d00e006c832414c09804382000e206102b8104062020,23,0x1ac06360c6918c43a987c998452a2a56bcad895b224a05ec8bcb83f121a2110c4870ce819d2342801d8f44⟩,
⟨6233,0x67442e01600a0044021c0e004001c40d006102c015c0820370180080022005,12,0x36a0e8c636008d0d622264054045c3028605c674801b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨6234,0xdeb6ea753616007c03c81d00e006c83241600a604c024410e08003881840ae020,20,0xd6031b06348c621d4c3e4cc2295152b5e56c4ad912502f645e5c8688ce819d2342801d8f44⟩,
⟨2046,0xd6383e01c00d906482600f206a030815c082020,51,0x46f0c2d03f130b2616080009c728b625d0afb94e530ae6048c060017300a0494299053430965aa8b75165b2e025948b88170f2e1c5c2cb888a131bde38f83ff0e172c746068c12183519b86018c049814302e33a4685003b14642cac72a0ce4⟩,
⟨6197,0x6f5f3a024b11086a01900ba05802a413008804382000f205802b8104040019,16,0x1bfe3b6867693b709e82ea42338b002e2259acc0b8ce914643d1006e0017⟩,
⟨6219,0x6d3b64222911088743500f407883a01880ba05802a4122087,10,0x9ff934f2c0e4d948698f891db441e07a20f30⟩,
⟨6222,0x358f9d012588a444221d0d403c41c00d906402a413008703c81a80c205702080c4040019,36,0x1fe2c3c9e90dff30965454ad88e172b4858e8c0d1824305660d4798184d2bc2601466e0ce830323d104870b52309c005c7260b2b14642074685030b3028605c67488ee⟩,
⟨6232,0x3c81a80c20570248104032005,9,0xa09161e01bc1859814302e33a45190b2b⟩,
⟨6222,0xd6388a444221d0d403c41c00d906402a413008703c81a80c205702080c4040019,17,0x184928b625d046c08d52bee5394c270d0a14642cacc060ba930b0005cc0b8ce9⟩,
⟨6233,0x1a6c12587641e20e8054821c082019,12,0x1db44ea02c814b62ffc2d48bd717702f643d10c0613b7⟩,
⟨6222,0xd6387641e20e006c832015209804381e40d406102b8104040019,35,0x26f06ea166a1b8c03e88078974274a57dca72985927a458e85d61824305603d4c2713b730182ea4c2c001719b832f4c0b8ce91a142cacc0c97ad2f5c5ec0bb817b2⟩,
⟨6222,0x6b1c3b20f107003641900a904c01e40d406102b8104040019,14,0x5048b0f04260a945d48ed8309c0c2cc0a181719d234285190b2b⟩,
⟨6235,0x1bd7d2067443500f107403001740a9048821c10007902c015c082020,15,0x1a90512886c13881dec4b60f861f146050c0b8ce9103a28c8b559711⟩,
⟨6236,0xdebeb1f4819d111486a01e20c005d02a412208703c81a80c205802b8124082020,12,0x2c743760b008a0f279a4f3c6ff985b177e5c445190b2b⟩,
⟨6219,0x369db21114888443a1a807a03c41880ba05802a4122087,4,0x2c0e4f349e7984b⟩,
⟨6236,0x358fa40ce888a444221d0d403c41b40d906002e815209104381e40d406102b8124082020,16,0x30965454ad88e172b486068c12182b30b833a0685181927486050c0b8ce9⟩,
⟨6236,0x6b1c49622911088743500f1070036415209803c81a80c20570248104040018,33,0x2272cb601f4b5404f90a0e02b021d045305460fc4c2e0a4d09f814c42980b52254216941858d0a14642cac29918063012601429a0017024a6050c0b8ce9⟩,
⟨6237,0x36a1b2111888a444217807883041740b7054821c10007903b0160092037,15,0x457c87290e4136e3cb89b8900f1db437fc67697701e884ed49d29000⟩,
⟨6238,0x6df364222911086a01e20e805f02e81700b005782a414c087,6,0x8af96081e5c403c76d0f44⟩,
⟨6237,0x36a1ac711888a44420f106082e816e0a904382000f20760350160092037,18,0xb0393cd279e617887290e4200e385cc0d182b2e226174c0c97701e884ed49d29000⟩,
⟨1286,0x6eaf6a1b210db06a01c00be05c02dc1640b0054826010007902c015c09204101b80c0040018,24,0x1d583ea04c78f34136e19f483c100f150c37fc51285062e225aacc158a32300a14d04e21000024a6050c0b8ce9⟩,
⟨6239,0xda76c872ec1a80a403c41d00b805b82c015208703c81840b0049,10,0x229805805960fc46e310781f14403c00b9000⟩,
⟨6239,0x6d3b6439760d405201e20b805b82c015208703c81840b0049,4,0x2c0e4f349e7985f⟩,
⟨1286,0x358e1d907883801b20c805482600f206a030815c082020,45,0x185f2d725c384dc0e1730341418a2688ed28c2617470c0e532c74265c4e2145b12e84e949da95f729ca61705d4980c300a04942990534309c3390c0318093028605c6748d0a16566064bd697ae2f605df0bb817b2⟩,
⟨6197,0x358e24b11086a01e00c805802a413008704001e40b00570240104040019,21,0x16aa2e201a945098e3e175860906ff982b1e1860d466e0a32276e52d8c06059016a42ea4c0b8ce9⟩,
⟨6197,0x1ac712588843500f006402a413008704001e40b00570240104040019,15,0x599cb53869d0d0e1ec84871835103a28c87a2180530182ea4c0b8ce9⟩,
⟨6197,0x1ac711086a01e00e006402a413008703c81a80c205802b8104040019,13,0xe3e135060ac07d184412e857dcc1a985819c828c85958017⟩,
⟨6222,0x37afac712583c013008003c81a80d005802b8104040018,13,0xe0a142658ec7200e0f30ae5c44b558cdc3028605c6748a32⟩,
⟨6236,0x1ac712583c013007903501840b00570248104040018,19,0x5c34b538b0230ae385c71f181a304860acc270cdc3028605c6748a3216562f8cc028534⟩,
⟨6197,0xd6388843500f0070032015209804381e40d406102c015c082020,25,0xb850d6206545da8e3e2dd45ae4c15970f2e1c5c444e109742bee61705f18ba93018601429a1835002e605c6748b2b⟩,
⟨1286,0x6b1c1f00e006c82600f206a030815c082020,22,0x5048b0f04260a945d481251db060d428317702f5c5ec892787fe06166050c0b8ce91a1400ec5190b2b⟩,
⟨2046,0x69b04961a807883a0152088,7,0x3c309d414b62ffc603076c13b7⟩,
⟨6197,0x34d81a807883801920a9,8,0x28b6405cafb94e50ffc3ce476c13bf⟩,
⟨6236,0x46021d0e406403180f407903c41b40c906202e81700b0054826c122087,13,0x10412278435081b16031eb4409c773108823a83d1079c93bf⟩,
⟨6237,0x34d824b07a03c81e20e006d03241880a904c01e40d406102c015c082020,27,0x5aa43439669309a1a74c2e13a8296c29bcbff0b52254228c859593b7300a60307a20ed82ed65dc0b98976c2e805e58bb79835⟩,
⟨6237,0x3e01e20e006c82600f206a030815c082020,58,0x43833c183c38d486f10d42c06209c6f5898310d823606d798491ba81cfc54309bc2cd45998b3280fa28b625d09d295f729ca6174a8a95b12b6c56c892817b12ee05dbcc1a93bf19c8337065e8ce81a1428c859593b700763d1076c0bab30b014d0c02980c00346048c0b0506⟩,
⟨6240,0x69b04961a807903641920b005482600f206a030815c082020,28,0x3a2400027b8f5012e6119c0bc80fa161e54909e08dff1e18342851913b70036037029a180500343ce476c0b522ffc29bca5b180c⟩,
⟨6241,0x34d824b058826010005702080e0050020,10,0xb3396a70d3a1a1c3d9090e300a60307a20ed8⟩,
⟨6240,0x12586a01f00e006c82600f206a030815c082020,36,0x1f4a13dc4b989742f5a119c07d1250161e56d89df0dff30c03c308060ce81a144edc06e0f391756616029a180500343b60a5b180c30c26048c0b0506165628c840e803b⟩,
⟨6242,0x3757ac610e83d01e40e006e03681920c405802a412207903081780b005702080e8040019,29,0x15fe1db860e87a78ea7183c327827b863e12e611ac35486b108ce03b8c2216ec2cd660ac5190b2b3018037000d0f391db06048c0b13c0⟩,
⟨6243,0x6d3010007903081600ae04f01b8080032005,13,0xdc31ba82e004de04ce2cd4599407d04da1388337065e8c6c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6244,0xd6309f849623010e84601e40c906202a414809804881e40c205802b810406c020,45,0x14a61d5a433460f8c1e0c54580c090069a1db819c8b5116742d4e3d3c27b862d0c7018f82f5046701dc4edc7a200dc0a68601400d0f391db02d4853795e1296c6030c308b2b14642074bf393c012e825ccc091816⟩,
⟨215,0x1ac612588c043a1c807a03c81e00e006e031015209803c81a80c205802b8104062020,58,0x7530e6a219a121060f0dc802761aa406b88270d245ba048c06712cce59a4b3316652cd66190c31936f1c1a382c706186218d860a063215801c203e4c484184d06166050c0b8ce9276e3d1076c00dc16a429bcaf09861165628c840e93c01756616029a180530180068c091816⟩,
⟨215,0x92c1f00e006c82600f206a030815c082020,34,0x31c017901dc599cb53868701ae5454ad795b12b6c4940bd897962ee05dbcbb59860296c29bc5a90ce81a1400ec5190b2b003414d0c02980c30246058283185d⟩,
⟨215,0x1f00e006c82600f206a030815c082020,56,0x20dc46bc8de14fa07e218f8755846626de5328328098f155e382c75318492c8060a05430e0e1c2037fc4de89bc305426a0587966a305603e8c22145b12e857dca7280d730ba3ce45d598580a68600cc028ed800346030c0918160a0c339066e0cbd1a1400ec5190b2b⟩,
⟨1286,0x1a6e07c03801b20a904c0184082021,30,0x86a924f2c6e5ec898e8f0920e01bec7a791bc1e6040001f8945b25c24c2409285322bee4ed436806d10a9a1b48383841e0e1a1c5cc031809⟩,
⟨1649,0xdd5edf369db22d63892c3500f106c83241600a904c021c0c205702080d803c019,33,0x184f280654548ea14a305aa25a4ad20b1e201817a8a5b15e1300a581c4b70fff200241f883c0ce806166050c0b8ce91a1443f89508f39303259acc1593bf⟩,
⟨6217,0x1babdbe6d3b6439d012583d01e20dc06483101600a904c021c0c2058020807803200a,13,0x184f30a2475016a8b1e0bd452d8c0290fe254259acc1593bf⟩,
⟨6221,0x369db21d4d87303941c80b003c41d00e006e03681920c4044021c10006102f01600ae020,9,0xc1b2ac4581c812902721101ad03548ce9⟩,
⟨6237,0x1babda76c8753624b11808743f81cc0e406403180f807a03c81e20e006e03681920c405b82a410e06102f01600ae04101b008003c010,29,0x1200b5630701f890e730b8611c7538b2c1d646134c0485a521fc4a8400b8f392cf05bb0c1593bf07ec6050c0b8ce92eee5e60bed93ab⟩,
⟨1649,0x1babdbe6d3b645ac712583e01e20e006c8324130087030815c082019,43,0x6048c06185d12dc6124a8a95b12b644940bd897962e805fb8bcf17312ee05dbcbb6176b0ce20fd8c0c963a30764a8467400fa00ce0c2c07704f308ce59acc158d0a0ac6141801d9814302e33a406e0017⟩,
⟨6217,0x34dda4012585001520a704382000e204101c00d8040017,7,0x1384c02886712dc21648000fff⟩,
⟨6237,0x1bd712583801740b105482000b00570208080032005,19,0xfc42d591bb0a7a03d448718090b4a4a845a916ab00ce0c2cc0a181719d203b8b358563⟩,
⟨1649,0x1ac712583e01c00d9064826010e06a030815c082019,58,0x343890830186048631102521105e589e0176f2ed63ff4c2e98492a2a2934ad212ba259231a46498c9e0d6217185950e040ce213cc4ba046701f45bb0b55966b3056385c740163a1ca060646720ce83012342874080d70a0c6050c0b8ce90ac616949508b521e7200ec06e0017⟩,
⟨6217,0x19a207c026012008a03c015c070020,7,0x3a00c1584662cd60fc434e9803⟩,
⟨6240,0x34d824b07c03c41c00d906b0324152098048821c082019,23,0x6170a8a95b12b6c5d00b98979724a05dbcbb6176b273e6164c1a93bf25424edcbff15e1296c60303d9081d⟩,
⟨6242,0xd3603e01d20e0064830015207803501840b00570208080032005,11,0x60ac72880f51c2c242059513c4172e33905f3980c⟩,
⟨6243,0x3757ac612583d01e40e806e03641920c4054824410e06102b8104040019,44,0x2c0660e8a908edc183c07347a7812005aa400027b863e0bd425cc23380ee01f459e0b35982b06166050c0b8ce91a14158c87f12a10036037000b95e1273e5ff8bb58f0c296c603079c93b70f642074c091816⟩,
⟨1649,0x12583e01c00d9064826010e06a030815c082019,45,0x16ea2d521ac43438c6912102ca87080e8230c631b06320f932a2a56bcad895b624a05ec8bcb939f30c461803d91849300a5ff8c061812302c19c400b8ce81a14207406b850600766050c0b8ce90ac62d4887f12a1⟩,
⟨1649,0x92c1f00e006c832413006a030815c082019,55,0x194025d05ab094012ac23384da12dc1db483e907823760fc015082cb04265a7cb35982b1d006014c0c9639296a600cc0b0d1330045dac5d398121dac3af875c0ebd1db019c487f12a10b4a33701859804300c60246850e8101ae141801d9814302e33a42b18be7⟩,
⟨6242,0x3698205064831c10e05e02c015c06e016,5,0x9c31bbc13388138b8b⟩,
⟨6242,0x3e01c00d9064826010e06a030815c082019,53,0xb2a1c201ac48ea0c9e211061886360c641f26545492818492f625e58c02976f301841ccc0913c4302c38589b798191d043a00b74182b2cce5994b3580fa20003ce400b8f4419d0342806b85063028605c6748563276a539401d945b09b425d0afb8671⟩,
⟨1649,0x1f00e006c832413006a030815c082019,38,0x83e976b174e46f075c0ebd07960f7815082cb042659acc158e802c746064c0b18121db06188a2d89742bee53943388be706166018c048d0a1d02035c283003b3028605c6748563⟩,
⟨6242,0x1ac712588c444221d07c032015209804381e00c205802b8104040019,41,0x152e039a57f87a78eda30921e9831f03ef296c601480013b7301813dc4b98ba9059603b8033846701f401bc109966b30563a00b1d181906166050c0b8ce9103a3a042b197701e88006c06e0017⟩,
⟨6242,0x24b118888443a0f806402a413008703c01a80c205802b8104040019,33,0xbb500aa38246ff8f0c1d041ec8c1598492cd652d8c0282a5022e16409db980c17566048c0b186216a4339066e030b3028605c674881d0ac65dc07a20017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3046,0x23111088741f00e006402a413008703c01a80c205802b8104040019,28,0xaa2ed45f302a51c7a2eacc09181626de60647410e8030565994b3580fa12e857dca729862002e339066e030b3028605c6749770⟩,
⟨1649,0xf8070036413006a030815c082019,25,0x182b2cd63a001099819054a60585d498121db02f98bd717ad2f64493c33885630616342806b850600766050c0b8ce9⟩,
⟨1640,0x19d10d403e01e80dc06483101800ba05802a413008703c01a80c205702080e8070020,40,0xcd00f2c7538e0408742cb05950eb20cfc19c84938743138621b04b70ddc0ef64000800876d1ffa6018c04881d1e88385c709966b2d3e5aacc158e8030326058c09180c149a6050c0b8ce9⟩,
⟨1640,0x24b0d403e01e80dc064831015209803c01a80c205702080e0040018,26,0x5950e040a0e4e9c4870668024a5aacc158e8030326058c09180c300a14d05a90a4d09f84a842d2853030126050c0b8ce9⟩,
⟨1640,0x4961a807c03d01c00dc064831015209803c01a80c205802b8104040018,51,0x3a9c610012001443ab01d804f919ba023405606b108b82ca81f88e0423764e9c4870ffd200025b84ba097e0cd014c8c030017024a385c709965e2cf05bb0c158e8030326058c09180c300a14d05a90a4d09f84a842d2853030126050c0b8ce9⟩,
⟨3046,0x34dc24b0a002600e206102080e0040018,2,0xc2b8b2a⟩,
⟨3645,0x37579a40fe03701aa0c004c01f00c204d02080e006002d0100060022005,9,0x12e20658141403f81202cf060ac753813b⟩,
⟨3645,0xd64092c46021d0fe03e01e80dc06a83241880a904c01e00d406102080e0040018,43,0x307087393a41c7a20f09ff0ea716583ac8283843a07e261487020be60a6460187a20017024a590470b8e132d5660ac7401819302c6048c0618050a682d48298980e149a13f095085a50a606024c0a1817⟩,
⟨6242,0x19d10e403e01e80e807003681920c405d02a413609104381e00d406102c015c082020,21,0x6b118d831a45950c621c083e4cc291814302e33a4b208e171c265bb0c158e8030326058c09180c⟩,
⟨6221,0xda76a6c3981ca0e405801e20e807003701b40c9062022010e08003081600ae020,9,0xc62204a31b0844184d0d6833a4c0c9816⟩,
⟨6243,0x6eaf6f9b4ed4d899849623010e87303900f407883a01c00dc06d03241880ba058022010e06102c015c082020,18,0xac0153a2ad63c687538eac21ce2cb05968eb2309a3d10b209819302c5bb0c159798⟩,
⟨6244,0x19a30cf05802800e006002dc14008703881840b005702080c0040011,19,0x31887f8063c18d834f455780ac0d621a3022e0b2a30126050c0b8ce9002e6048c061805⟩,
⟨1640,0x4960f8070036419209803501840ae041,61,0x186327483810c32043a23120fc4c31096e12e825f871e97962ec65fb8bcf13c02eb25dc0bb7976c2ed619a0a8a95b12b4860ec27e05310a602d4895085a519d034287408532300c6024b208e171c265aacb76182b1d006064c0b18123018601429a00d70a0c3ce409286713028605c674803b⟩,
⟨3645,0xcd1e5d84941a807c03801920a904381e00d406102c015c082020,53,0x14d128fe562cbfc0c621d58105031e0c6c19ba34f4b0400a80d623c5822e09c707e22ca88de0b4b288a2d104870e041ffa405c66e18093028605c6748e811e88005c70b8e132cbc5aacb76182b1d006064c0b18123018601479c94e512e84000a2d95f7⟩,
⟨6228,0x6eaf6f9b4e13388c043a1fc0e607203180f107003641aa0c906082a413006102b8104040018,40,0x30a852a47538eac01222cb05968eb207e26134c2993a51a1414c8c031809002e6064c0b18123018601429a16ec30563ce4800145b024a6050c0b8ce92f305f9c9e016412b6456c4ad79515⟩,
⟨6242,0x3757a9b11807201e80f207403801b80da06483101600a9048821c10007103081600ae020,10,0x3580c6918d83a9c63118451f2633a4b76182b⟩,
⟨6243,0x668c43a1600a004401c00c905b829811008703881840b005702080dc040011,22,0xe690251f5e31881d8863c18d8023405406b108861170c049814302e33a400d801730246030c028b2a⟩,
⟨971,0xf8070036419209803501840ae041,59,0x61888de03cb30c62ca870218542a2a56bcad895b224a05ec4bcb17ee2f3c5cc49e017702ede5db0bb58e3d2000516c4ba15f729ca19a079c8ce81a1414c8c0318091e880494b208e171c265978b3596ab2dd860ac7401819302c6048c0618050a6819c406b850600766050c0b8ce9⟩,
⟨1640,0x6f5f69da6ecff06803380e006e035418009804801840b004902080e8040018,28,0x22404b7441e003200fc02201b6813e044e10e822982a323120fc41858532300c602400b812530326058c09180c300a14d0b2f16bc⟩,
⟨3645,0x1b4ed9085802900e003881840b00570248104040005,6,0x5c281950d622f885da8b2a⟩,
⟨1640,0x1bd7da76c8849622911088743501a00ce03c41c00d905482600c20570248104040018,28,0x309619a0a8a95b1301c56909d20a4d307613f0298853016a44a842d28ce8301234280929814302e33a4c0c981630246030c028534⟩,
⟨6228,0x1b7cd9083c41d20a9,3,0x58209e793cd⟩,
⟨215,0x7c03801b209803501840ae041,60,0xd6233745968eac08a63e8c1f88f341f1441e09a1985421ca4000803945b274a4ed4afb94e50cd0381071e97642ee05d60bd817ae2f5a5ec85d4924f07965bb0b5e182b1d006064c0b0e173024384cc0600171e88601409285320a6819c474080d70a0c6018c049814302e33a4685003b⟩,
⟨971,0x69b83500e805d02d81600ae054821c080036,6,0x7fc13b526b82be04b48972⟩,
⟨1286,0xd63e7403500f807883641920a904381e40d406102b8100040019,47,0x5fbca6093ba293a366c759100c09945454ad896081c2e5690c1d981a30485c3cb4c982b2cd459a4b32966b01f613681e594b62bc233a068512a115f6005c2b218191ca833908008fff200041e09df8aeb3028605c6748f39⟩,
⟨1286,0x6b1c3500f807883641920a904381e40d406102b8100040019,21,0x181a30565820b35900f01f64ed44b70af70a0c4000800907815d64efcc0a181719d2005c79c9819⟩,
⟨971,0x34dc1a807402e81600a9044021c080036,4,0x79640007ff9078⟩,
⟨1640,0x1bd7d63e7403500f006482a413008703c81a80c205802b8100040019,31,0x58ec7050e0f2c0e33b09df13bd1bfe0f2c56784f40d3a119c07d97112cd643f89508f390ac8037000b9819300a2934a5b0a6f15f66050c0b8ce9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1640,0x1ac7ce806a01f00f006482a413008703c81a80c205802b8100040019,33,0x1608277c4ef41e58acf0d3a03ecb34970f1426385c6f78d90303438f8c12182b0cd02934a5b0a6f300a3370c0a181719d243f89508afb002e3ce42b21819⟩,
⟨1649,0xdebec873a21a806482c015208703c81a80c205802b8100040019,21,0xcec1bfe381483c0e5320002bb027a096e08ce03ecb88966b19c86050c0b8ce91e72159006e0017⟩,
⟨1649,0x6b1f3a21a806482c015208703c81a80c205802b8100040019,14,0x8008ffd2c10385cc0d182b0ce24030c0c93b515ee6050c0b8ce9⟩,
⟨1286,0x6b1c3500f806c832415209804381e40d406102b8100040019,30,0x5098e171bde3640c0d0e3e30485c3cc1596692cd6019c1f893de27304e688de067115ee19a02830cdc06166050c0b8ce91a142bec00b8564⟩,
⟨1640,0x19d011808743901900c604601e80f207883681920c4054826010e07902b8100040019,18,0x4b90af827564ed4c2e069d01f643f895080170ac86014a5b0afb15d66050c0b8ce9⟩,
⟨1649,0x6f5b753b7cda76c8446021d0e6072032018c0b003e01e80f207883801b80da06483101740b0054826c12208703081600ae020,11,0x61346cd981230a24edcc27985c23a83ce4bcc13c0⟩,
⟨6223,0x6f5b753b7cda76c842f00f407883a01cc0c405c02c015208a04001e40b0038,7,0x39a87530a1a2c2243506ee1608⟩,
⟨6225,0x1bd6dd4edf369db210e607283901780b003d01e20e807003701b40c906202c015208a04382000f206102c015c070020,14,0x66f06b1144a32786ea10881b8c409cb06984f276e6048c268f39⟩,
⟨1640,0x358f9d0118089043a1fc0e6072032018c07c03d01e40f107003701b40c906202a413008703c81a80c205802b8100040019,60,0x4360ec403f116205de3a2ca0e087b2b00437c869953a193c4ff878d0a471d56439c6cd8d981b2e3ac8c2882a107e219c470b981a2dd05c3cb2d97123056599cb3496682cca59ac3340aeb19b80c2cc0a181719d243f895080171e721590c0c8e5419c85e609e00a6f296c2becc019805⟩,
⟨1649,0xce808c043a1900b003f41e80f207003701b40c906202c015209104382000c205e02c015c080020,13,0x11b414883b98c090c9e308a1ac49508f39278029bca5b0afb⟩,
⟨6243,0x1babce808c043a1fc0e406401e80f207003701b40c906202c015209804381e40c205802b8100040019,40,0x298630fc5449036063a474430d156b18403ab06cc0eb20ce23a9cac00f4f063e3e4c279863e0bd425d034e846701dc0d9407d96ec2cf059acc1590fe25422bec79c856401b8005c9e01805⟩,
⟨1649,0xd63e74046021d0fe07203200f807a03c81e00e006e03681920c405802a413008703c81a80c205802b8100040019,34,0x7530671063e13cc2f5069d08ce03b81b296692dd459ccb87970c08dc284c70b8def1b20344cc0d0e3e3048618c66e10fe25422bec2b200dc002e39506721805⟩,
⟨1640,0x1ac7ce808c044821d0fe07303901900c603e01e80f207003701b40c906202a413008703c81a80c205802b8100040019,27,0x284c70b8def1b20606871f18242e1e60acb34966b0d3a2b3c3388668149a52d8537980519b86050c0b8ce921fc4a8457d8564⟩,
⟨1649,0x1babd4d88c043a1c80e006403180f407903c41b40c906203041600a904c021c0f205802b8100040019,29,0x13040c780c941f8869d183861708738ad8141a6018c0490fe25422bec06e13b500ce03b802d82132cd660ac2b2030b3028605c6748017⟩,
⟨6244,0x6eaf53623007a03c81d00e006e03681920c405802a412208704001e40ec06102c015c070020,7,0x39a87538a25308a5bb0b88982b⟩,
⟨6244,0x6eaf53623011207003340f407903a01c00dc06d03241880c105802a412208703c81d80c205802b8100070020,8,0x23502b8c56c0eb230c84a8457d93b5⟩,
⟨6244,0x1babce888c044821d0e003e01e80f207003701b40c906202c015209804381e40c205802b8100040019,52,0x2a620734a7d11751d4e2588570031f26084c142d583260c780fc434e9864200013d027b896e00b6119c077006701f6084cb3c166b30560c2cc0318090b4a43f89508afb00363ce42b200dc002e5ddcba697db27806048c0613b515ee6050c0b8ce9⟩,
⟨6245,0xdd56b1f5362300e406301f00f407903a01c00c9062030415209104381e40d406102c015c070020,18,0xb75170f0d62284c6348def1b2031b071f0c6230a63e4c66e0ce93032609070b981a⟩,
⟨6246,0x33a221d0e004601f00f106482c0152098048021c0f205802b8100040019,39,0x3b70add917529ee2b80982145012c424ac9828a6e200018f027b83f112dc1a7423380ee00ce03ec6741809061643f89508afb1e72159006e00172eee5f6cc0593b515ee6050c0b8ce9⟩,
⟨6247,0x6ea76f9b4ed90e74443a1fc0e607203800f807a03c41d00e006e03681920c405802a413009004381e40c205802b8100040019,25,0x141515de4398a650eab1b36366075918512dd05c3cb3396692cd6619887f12a115f61590bcc13b515ee6050c0b8ce9⟩,
⟨6244,0x358f9d1118089043a1fc0e6072038018c07c03d01e40e006e03681920c405802a413008703c81a80c205802b8100040019,36,0x204a31888440c69193c1ac427984672cd25ba8b878a131bde364071f186730ca385cc0d182430c8337079c856401b8005cc0c8e5419c84f0057b9814302e33a4c09180c⟩,
⟨1286,0x1ac707c03801b20c904c021c0f206a030815c040019,61,0xa131bde385c71f181a30485c3cc158eb22cd259ac994006723100fc42f092e0296a46f09d113a530c84ed457b86682a2a56bcad895b62b644940bc297b12f2c5d8cba017ee2f3c5cc4bb8176d2edc5dbcbb6176b0a0c3370674180906166050c0b8ce91a1400ec2d292a115f6035c00b8564⟩,
⟨1640,0x1a3ece806a02300d006483041700b0054826010e07902b8100040019,13,0xf3c15d83d408da09720d3a03ec87f12a115f6005c2b21805⟩,
⟨6244,0x1a3ece8092c3500f807003641ac0d006483041700b00548260122087,11,0x4940adb182e1e783d408da10fe25423ce4af094b6⟩,
⟨1640,0x1a807c03801b20c904c021c0f206a030815c040019,40,0x138015246c80e521c0a582023303f130c860a8b87982b2cd259ac334153c277c37fc8060f0c19c833a06850f39276e5ff8c0198050f06207401d8a44296c29bcc061812302c141857d80d7⟩,
⟨6244,0x1ac611208743901c00c806301d00e0064831015209104381e40c205802b8100040019,34,0x982863e12e403b807d96672dd01ac46360eb2193c31905700adf1dd43b907c991b42542005c79c8564276e5ff8af08783103a2910a5b0a6f30186048c0b0afb⟩,
⟨6245,0x1a6c12584401200710308080010005,8,0x8e110022e0a6f07e2600cc02980c⟩,
⟨1286,0x7c03801b20c904c021c0f206a030815c040019,76,0x282a2bbc86f94ca1d564ff86cd8d981d64614471f98652dd05c3cb2d82a108cc599cb3496682cd60fc434e919630c8385c729186327805454ad795b12b6c4940bc297b12f2c5d00bf7179e2e625e60bb8176d2edc5dbcbb6176b0cd029103c19803296c57845379805276e6030c0918160a0c15906720ce806166050c0b8ce91a14207401d90fe25422bec06b8017⟩,
⟨1640,0x34dd9d10e006a01d00ba0548280110040,7,0x2b809b3107f20e84ed49d10af7⟩,
⟨6225,0x1a6ece886a01e40da06c83241740a9050024410e040,14,0x77216002a784ef83340f4221fc4a8457d8f3920184e889da8af7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6225,0xd403e01c00d906482a4130091043815c080018,23,0x4754c17145b24a02bb0b1c15b630a2146067412a11e7214c49d10af7300a14d02980afb30126050c0b8ce9⟩,
⟨6243,0x34dd9d10d403a01740b805802a4110087,5,0x13da26b83ffc83a1078⟩,
⟨6244,0x36fbac707903a41c00c905481e40d406102c015c040011,14,0x66f0cec0d625c44b76182b2c6a11706c80e051ca63390c0c8dff⟩,
⟨2348,0xd403e01c00d9064826010e07903501840ae020,42,0x4e20a211b2024b07200aec145e58e8c321608277e4ef8c3183f130a240306850f390a64601827e12a10b4a602c9da93a215ee00ec2980afb01ae6024c0a181719d26064c0b18123018601429a0506⟩,
⟨6244,0x6a6c46022410e87203801900c603d01e40e006d03241880c105d02c015209104381e40c205802b8100040018,34,0x54d8c7419cc38f8b8f8eab30565b98b7606b118d853545578eb2193c31885700f7d15be3b90c2e0f930a306050c0b8ce925422bec79c93b51ca8605867213c0⟩,
⟨6247,0x6a6c2c00f0070033810006102c015c040011,5,0xc6c0d62318822f8ce9⟩,
⟨6248,0x24b0e405801d00e00678324188098044021c10006102c015c040018,20,0x9f2186832f0c1c0d581ac4a9b0c9e21104094c049814302e33a42d292a130246030c028534⟩,
⟨6248,0x24b0e405801d00e0064831013008804382000c205802b8080030011,10,0x358845a18d83188c340ce930246030c028534⟩,
⟨6249,0x375622110e87203800f407403801920c4054826012808703c81840b00570200080030011,28,0x26b847a09ed1447282a51a87560aef1b303ac8c3416ec012260acc0300171e724ed49d10af7300a14d02980afb30126050c0b8ce9⟩,
⟨6229,0xdeb6eab3a224b110887439017a0bc05301f00f407903801b80da06c83241880c105d02a410e08003c81a80c205701d00e0040011,45,0xc31148e0d2003f8e8f19cc3070ac00a252a7054e864f0dca16de37508440dc6204e5834c2a984f1c7c37bc5098cdc1a1443f895080171e724ed49d11814302e33a4c0c8e5419c84f00c120e1730346058c09180c⟩,
⟨6250,0x6b235361c8074032418808804381840a2011,5,0x102518c4422022d0c9e⟩,
⟨6251,0x6f5b753ac8d4d899843a1cc0e405f01e80f107403701b40d006483101700b705802a411408704001d00c203c,15,0x29e06188ea61c6a306cb0890d42ac43e9481290271f66422079c9798⟩,
⟨6252,0x7e82020fb07883681820ba,3,0x5298a7b94f6⟩,
⟨6253,0x11087e81f60f407883701b40c105f82e816e08a,6,0xa5313fe28d44394bf7186c⟩,
⟨6251,0x1bd6dd4eb204cc22110e872038017c08e03d01e20e806e03241880b7054826010e08003a018408003c0100060028011,30,0x282832025c22bbcc36986c00fe3070aa0153830d6601887f12a1002e14c4c09180c276a4e8857b98050a6814c057d98093028605cbf3979e⟩,
⟨6229,0x7c03801b20c904c021c10007903501840ae020,90,0x430916228d40e8c71d03b11d5622d40468cd8087e37bc71f986b200025b84ba097f147628c025118552cb65c04b8696c42e3259ccb8916e92dd05b9cb7316ec30d0005c52684fc25421694c0598191ca83390ad7981a30d24844c0b186a07e26190ad897852edc5d00b98976c2ee05db49d10af70a6214c057d80d71a1414c8c0318093028605c9e015b62ed6545492817b119d05e58bb7892c30246030c0285340a0c3ce401d8ce9⟩,
⟨6251,0x3753b7cd37674443a1f00e403d01e40f107403701a00c906202e816008804382040f2061,15,0x4f689ff941c2bfc3664813942c1e3450ac8441819302c6048c060eb2⟩,
⟨6254,0x6f5c4fc2210fd07002000f407883801b80cc05c02c013006102c015c0a004f0200080030011,33,0x186d2ad425b84ba0376155e2bbc1c812e109f2141430d06ae2dd859fcc0305a521fc4a84298053115f6602457b9814302e3070c09180c300a14d06748c6c⟩,
⟨1286,0x3e01c00d9064826010e07903501840ae020,74,0x7458aef21cc3a68a6214ca1d56366cc370c622b0054e8c3590e71c7c36606c80eb230aa61a8c0d186907e261909e015152b5e4844ad895b624a05f5cbc297b12f2c5d00bf717312fce5dc0bb6976e2ede5db0bb5892c1ca86064c0b13a2276a604857b980c300a14c429805320a68141879c8ce419d06018c049814302e33a4685003b21fc4a8457d80d7⟩,
⟨2348,0x1ac708c82000f206a02d0160092038,9,0xa1314125c3cb3498241c2e6068c15966b⟩,
⟨6219,0x34db9d0114888443a1a807c03d01e40e806403101740b0054821c0f206a03081600ae019,37,0xdc117aa01600660c9e07e250b4c258eab1c7c366c6cc0d901258385cc0d16b9305659a0b358e54303204641529816175260486720cdc06166050c0b8ce9002e1590c019805⟩,
⟨6219,0xce808c445222110e83e01e40e806c83201600a904381e40d406102b8100040019,47,0x9c5b78a1600fc21ec6d7970f138820f49ee8deb2cd259941f8895b26b857f834f8f381e603cd0165980d1ff0403c7860a442ffc4edcc2595152b6256786720ce81a145df0bb8056401b8005c53795e1296c2becc019805⟩,
⟨6229,0x1e60c806002e816c07903501840b00570200080032005,18,0x2a8bb7054a03ec6fe8ba912e42bcc57c0ce419b80c2cc0a181719d22becb1c145b⟩,
⟨6219,0x674046222911088741f00e806c83201600a904381e40d406102b8100040019,29,0xa091d6403308660bac268260acb3583f10d3e3cc076d13b530aa15a8b20184b19c8337068510fe2542005cbb80564296c2becc019805⟩,
⟨6229,0x1a6dce803c81d20c805481e40d406102c015c032005,20,0x30a8394871f182b176a59acc0c805502320a94c0b0ba93024339066e030b3028605c6748dff⟩,
⟨6244,0x1bd704001e40d005802b8080032014,6,0x27a0ced08ce5c44b358564⟩,
⟨6249,0x1c008003f81e40d006102c015c0a0020,5,0x16ea2e1e1ac466c0cdd⟩,
⟨6251,0x1bd6d36674046222410e83d01c00b0054825012208704001e40d006102c015c080020,26,0xa2391ec0f404dbcc108eab30d2535464f0ae015be3b9078911b41e60207495097702f0e57849db97fe148852d85378afb⟩,
⟨6251,0x69b33a023111208741e80f207483801600a904c025010e08003c81a80c205802b8100040019,28,0x1c1a61949e918202cb60a84233166807e21a74c358e5230566190672030b3028605c67490fe25422bec2b200dc002e600cc028dff⟩,
⟨6229,0xce808c444821d07903a41c00d906402c015209804381e40d406102b8100040019,30,0x70593d230561198b3583f10d3a46d056f8d901d6461ac52213b730aa4844ad8959e19d0342887f12a1002e159053795e1296c2becc019805⟩,
⟨6251,0x19d0133092c1f407903501a00c205802b8124032005,10,0x5db805502320a946720cdc06166050c0b8ce9⟩,
⟨6219,0x19d007c03801b20b004c021c0f206a030815c040019,28,0x2cd603ecc15897317582ea4c35945b0ad45900b1c18551bfe612cc0b8ce91a1400ec57d80d7002e5ec8bd697ae2f605ebc9278506⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6219,0x7c03801b20b004c021c0f206a030815c040019,47,0x437ca0a900715de385c7558e3e15b05328c0d0d981b203ac86cd982b125859ac1098e5430320a94c0b13b51752604857b980c309615906720cdc06166050c0b8ce91a1400ec87f12a115f6035cbd697702f0e5ec89278506⟩,
⟨6229,0x19d10ec83e01e20e807383181820b005782b014c09b047021c0ae03a,13,0x14581496505480f115f19d06050c0b8ce92f605ec4bed97ad⟩,
⟨6251,0xdebedfb6420f007201e40d406602c014009202d0100044010005,7,0x36b4219005804425af0b2f007e⟩,
⟨6251,0x67472ec1d907c03c81d00e406303041600af0560298136090047021c0f206a02c015c0a004901d00b4040008,28,0x2cba5aec1138057087e385c71f181a305661ac5f198551bd657f87298ce419b86050c0b8ce92f5a6064c0b1812301801f81f88017⟩,
⟨6251,0x33a39760ec83e01d00c805d02c015208703c81a80c205802b8100074020,46,0x57794151d643ab04db0a1512dc6068b1d0dfd15d828bcb20986b08a620f086f83f126b84d9879c0f301e743cb81658ff8201e618c87f12a115f65eb4bb817872f6460385268ba9276a2bdcc0a181719d26058c09180c⟩,
⟨6254,0x37ae22407003681820ba05802a412208703401840b00570248100040018,18,0x5c286b1032a3ac864f0adf1dc814607981814302e33a49508afb002e4ed4b5e16ec⟩,
⟨6255,0x1bd7ce8e5d83b20f207003681740b0054821c0d406803081600ae04902000e8040018,39,0x539c7538eb21c141ac0358843f2c6a2e141108e171838065404480540196114c15183f130dc5bb0b5e165e0616005cbd797ee2f5c2bdcc0a181719d26064c0b18123018567867417ad⟩,
⟨6256,0xd3707641fe0da06082e81600a9048821c080018,13,0x14d515c02b7c77505181e605eb4bd797412e6a5e1cbd913b5⟩,
⟨6249,0x1bd60ec83a41c00b0054826010e07903501840b00570248100040018,54,0x2fb86ac0d1c00e0b74965d2dba05a00a016b92d765adc6e0819300a8059c151850e07e261c07559869176a364071f18541c2e6068c158cdc197a0c2c87f12a1002e14c8c0305300a622becc048af73028605c67498191ca86058c09180c300a14d06720dff⟩,
⟨6219,0x3e01c00d9058026010e07903501840ae020,41,0xb7b1b72065402c045305460fc4c37986e2d7861a46ff986b302c2ea4c090af73018601427e05310a6014c829a184b06166018c049814302e33a4685003b0b4a4a8457d80d7002e5ebc9278506⟩,
⟨6249,0x35399d011883201620a904c01a80c205802000e0040005,14,0x97166717520314232878307de52d8537881d21fc4a8457d890e⟩,
⟨6249,0x4620c805882a413007903501840b00570200080032005,22,0x66021307e252d45f182a523784e885d48af7301861a42b20ce419b860241858afb15d66050c0b8ce9⟩,
⟨1286,0x1f00e006c826010e07903501840ae020,19,0x2bdc9d118050a6014d0c34984b2f64493c28318093028605c6748d0a00762bec06b8017⟩,
⟨6219,0x35379d0133092c46021d0e406403180f807a03801b80c906202e01600a9048821c0f006a03081600ae020,36,0x206c3d6889a90880c02474430d156b18403ab07538d920d5c1ac0c310c6918d83810631158030b83e4c67492a11e726014af094b62dd860ac7401819278058e8c0b0e81⟩,
⟨6219,0x33a00f807003641920c0058026010e06a030815c040019,73,0x10e71c0830702250eb20c340884358831d00fa13cc2f50233047661a81508a3007e26124c2597962e624f00bb8176f2ed85dac7fe907b20004eac4b9097401f85bb0b3c166b2cbc60aca8a95b11c2e3a00ad2183b2c743940c0c981630242bcc57c0ce419d00c2cc0a181719d2342887f12a11d02141879c803b01b8005caf094b615f6035cc019805⟩,
⟨6249,0xd4de7401f00e807003381980c105802a414008804381e00c205802b8100040019,24,0x15be5db475903cb0d6203f0b76182b1d003084636181918383188c0b1814302e33a400b8e812bc252d857d93b5⟩,
⟨6251,0x37afa6cce803801820bf04001840b00570280080032005,8,0xc7c4c1432f09730d6203e8b76166b⟩,
⟨6254,0x67401f00f207403801b20c906082c015209104381e00d406102b8100040019,61,0x4b009e818f84320a9b260a503cb3c971f289031d0b7311e818c81ac4708136f303233747410e801d5660acc3594d5155e2b807590f7d23a8327890895b115be5cc477315a32eda5db0bb5939f1e185ff8c0918691f003e047a08f4219d0342887f12a1002e3a1479c95e1296c4ed48da0afb⟩,
⟨6254,0x67401f00e807003641920b004c024410e06a030815c040019,19,0x4754c17145b24a015a8b1c15b630dc46d067412a10a0c3ce401d95e1296c2bec06b984b⟩,
⟨6254,0x33a00f807403801b20c9058026010e06a030815c040019,47,0x117070206b129ec3ac87539304014413cc31f05ea046608ecb7616782cd65e140d4182b2edc3a001e582a108cc157c1f8984930dc0c2cc0a181719d2342887f12a10a0c3ce406e0017296c2bec06b9803300a4ed4c25803b⟩,
⟨6257,0xce8092c1f00e607203801b20d606803041600a904c0244110087,9,0x15b624a05800c170ee423684a84af094b6⟩,
⟨6219,0x19d007c03801b20c9058026010e06a030815c040019,40,0xad4207c72784350864582004b046607e261c407d166b2cbc60ac7288e1627882e5ca9e13be277a61b8c258a4d300652d8537980519c833a0c0a181719d22bec06b80170a0c2f9c79c803b⟩,
⟨6226,0x19d112588c043a1c80c603e01e80e006e03681920c406082e81600a9048821c0f006a03081600ae020,26,0xc310eb21c084c7c775185223506050c0b8ce91e72385c7a10f41276a43f89508e8030326058c09180c2e9a4f00b208e13⟩,
⟨6242,0x6b235361c8074032418808804381c40c2051,5,0x102518c442206348c9e⟩,
⟨6221,0x1b4ed4d87303941c807c03a01c00dc06d032418809b048022010e08003c01a80c205802b8080036019,31,0x307030d15360b5642201f89025054231881198c6c09e6197835606b130c43810c26980906166050c0b8ce901b8005cb3596ec30563a00c0c9816⟩,
⟨6242,0xd646a6c46021d0e403e01e40e806483101740b0045022010e08103c01a80c2051,12,0x1842307063110e7204a38108440c91193c6064c0b0eb2⟩,
⟨6254,0x3757b7cd4d87202000f407883a01c00dc06803241880ba058022010e06102c015c0a0020,12,0x18d81ac06310ea7204a3c688440ce930326058b76182b⟩,
⟨6257,0x3757b7cd4d89984421fa0e407002000f407883a01c00dc06d03241880c105d02e016e0b0044021c0c205802b8140080020,16,0x1d4e53283580aef18d861b463115402a7461b867490fe25422becb76182b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨6221,0xce883e01e80e006e03681920c405d02c015208703c01a80c205802b8100040019,50,0x577946a29943ab07538d921b223810c3898621d646134c2905a51e723d0887f12a115f64ed457b89742ee05e60bf393c02ed65904b98979e2ed85e58bb78ffd200025b807d166b30563a0000b9814302e33a470b8e1330326058c09180c⟩,
⟨6219,0x7c03801b20c9058026010e06a030815c040019,58,0x8440fb323aa46204af92ba0bc24ad895c131b25c06134a8a95b12b644940bd897962ec64f00bb7976b1ffa41f0800096e12e803e8b35982b1d0060ecc0c8f42302c385cb2093b53024384c57b980c309633a0c0a181719d234282d290fe25422bec06b80171d02141879c803b⟩,
⟨6221,0xce803e01620a903c01a80c20570200080032005,20,0x12c59acb2f182b1c083a0023303f1159e2934c0194b614de601457d890e15d66050c0b8ce9⟩,
⟨6219,0x3e01c00d9064826010e06a030815c040019,35,0x17a403e823b044e59acb2f045c3056381074002a130320fc4a5a981623784e88c090af730186134575890e30960370c04830b3028605c674803b15f6035c00b8506⟩,
⟨6225,0x3e01c00d9064826012208703501840ae020,34,0xc2917962e625dc0bb7976c2ed6614468513a215ee00ec298183b254256c4a8a95a4302c6048c0618050a6833a074085060a62612c57d80d730126050c0b8ce9⟩,
⟨6226,0x6eaf6f9a9b110887439010007e83ec1e80f107403801b80da06c83241880c105f82e81600a904f0260114087030815c0a0020,17,0x117d039a437c869922f2a424ff8c36986e19d0342800d80171e725d08bf397ee⟩,
⟨6225,0x3e01d00e006c832413008703501840ae020,71,0x50544308eac015436482870e0430a4531075386b00cbc18f09820aef1d6461a0c3517962fdc5dbcbb6176b30c6342879c8a4d09f81694c058f422c82384c87f13a20a604ed401d983b254256c4a8a95a419d03a042988afb2cbc5bb0c15809107e261442990017300c60247401819302c6048c06050615ee601429a184b3028605c67480d7⟩,
⟨6219,0x1f00e006c832413008703501840ae020,14,0xb0413be277a6144c0c98163024384cc0618050a68612c01d8506⟩,
⟨6225,0x1a6dce806a01f00e8070032015208703c01a80c205802b8100040019,36,0x538114c6e303f1201e3cc051f04f10796084c11980fc2d7859acc158e171d003940c0c82a5302c2ea4c090ce406166050c0b8ce91d0252d857d9803300a0370c268017⟩,
⟨6225,0x19d00db06a01f00e8070032015209804381e00d406102c015c080020,21,0x55f3092256c9ae0f381e603cd07fc0f0c14884edcc2890fe254229bca5b0afb309a14d0c028017⟩,
⟨6226,0xd3683e01d20c805481e00d406102c015c032005,21,0x57176a5af0702182b30a8385c7400e5030320a94c0b0ba93024339066e030b3028605c6748dff⟩,
⟨6242,0x1a6cce8088443a1c00d406403180f807003641600a9048821c0f006102b8100040019,29,0x11e8288e4844ad887a02b4c4dbc740182b30d632787590ee6263e2b8077511b41e6033a0685081d2542005caf093b7148852d85378afb⟩,
⟨6221,0x33a00f8070036413008703501840ae020,45,0xe0430a86194727965e15d860ac4b90e800abe0a84233184907e26188bff185230a2613429a1803300a33901859814302e33a4685003b21fc4a8457d80d7002e1418bd697ae2e825df0bb817352f0e5ec8927984b⟩,
⟨6225,0x4421b606082dc1520a60528258114036,5,0x10e512be4d709b193b5⟩,
⟨6226,0x19d1125888436c1a807c03201820a904381e00d406102c015c040019,32,0x12564ad895c0a6c27443fe0c28900009ee25b811980fa054a614806e030b302843f8950801730162ea4c0b8ce9276a59acc158e8030326058c09180c⟩,
⟨1286,0xf8070036413008703501840ae020,53,0x10df30aa4d70b040f381e743cb87020ff8201e618c5eb0dff30de4e8827e05310a6014c8c29182b1d006064c0b1641276a2ea4c090e1315ee6030c2697702ef85eb8bd697b2249e612c2830ce4300c6024c0a181719d2342801d85a521fc4a8457d80d7⟩,
⟨6219,0x1a6ece8870035019a07403681920c105d02a4122040,5,0x668235042809508afb⟩,
⟨6221,0x1b4ed90e7444602180e006a02f013607903a01820ba05482200f206102c015c080019,15,0x132826d0eb212dc2bbc9b3107d20fe41d09da93a23028605c6748564⟩,
⟨6226,0x1ac8d4d892c46011907a03c81e20e806d03241880c105d02c015206102c0144070011,19,0x307c4ba186c12f45084b0190de18c4319460e045a08b043f895097da2fd84ed4c0c9816⟩,
⟨6229,0xdeb6ea76f9b4ed9085e02c00f407883a01c00c405c02c015208a04001e40c205802b8140070020,7,0x37506e30a252c1a3378c2786b1⟩,
⟨6226,0x6d3b53623008c83e01e80f207883a01c00dc06d03401920c406082e81600a903c81840b005702000e0040011,29,0x14db30585310a650eab2858366c6cc0eb230aa614867490fe25422becbed17f2276a606472a0ce42e1e59a4b741667303460acb359816⟩,
⟨6221,0x35379d111807003500f807a03c81d00e006e03681b20c906203041740a903c81a80c20570200080032011,29,0xa131bde364071f98522164613470b981a30485c3cb4c982b2cd459a4b32966b0426159066e0d0a303260589d102a106166050c0b8ce9⟩,
⟨1286,0x7c03801b209803501840ae020,74,0x22e0e040d6253d875913041d4e0c98051007d000007e027985ab0c7808cc11d84a204265bb0b3c166b30563a00c2682a107e0612c9e093a2300a5454ad795b12b6c6064a5a980324a0493c9da981630045d40bc1176b2f642be0c090ebc1d7c3b5875d8eb81d7a049476b8ed80a0c33a01859804300c6024c0a181719d2342801d85a521fc4a8457d80d7⟩,
⟨6221,0x3757ac707f03c81e008003c81a80c205802b813c07c038,12,0x1b8237507050a25151c2a3467317252e223ab0c159819⟩,
⟨3946,0x3e01d00e006c832413007903501840ae038,69,0xa911d563704b8881a0142606786f78e171c166068c12184d18d8535455795b618c430708ea0c9e1d642b809280f811ed43b9056f97852f625d00ba6976d2edc5dbcbb5870c30c633706740d0a0e2e1c5038413b527441c1838380181e603af8c01070921fc4a843800afb01ae6024c0a181719d200ecc0c9816302460303850506⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨6221,0x3e01d20e006d03641ac0c905d02c01520a004d8260122087,9,0x15b624a05800c170ee42a784ef89de8f30⟩,
⟨3946,0xf8070036419209803c81a80c2057,46,0x89a11200a5e4c1452584fc12dc15904bf8f6a0b4a5d50bb60ae02f0a5db838615af24a05ec4bb79863309a1c2038b93a20e0c3cc0380070a276a1c1c75f18020e121418c0490fe25422bec06b803b3028605c6748ce8⟩,
⟨3946,0x7c03801b20c904c01a80c2057,72,0x28144de4a0790011bae25b86ee0dbc138a33887380a8c2e4a3ab0c158e171d00394070215b61ed431b0a6a8aaf18c44750a908eb215c049407c08ee415be5e14bd897402fa05db4bb7176f2ed61c30c31984d19c833a038b8708276a4e8838307071e603af8c01070921fc4a843800afb01ae6024c0a181719d200ecc0c9816302460303850506⟩,
⟨6226,0x2210d4030417e0b70548244114087,2,0x8728f88⟩,
⟨6229,0x6ea758e0fe078033010007903501a00c205802b814009a04902200f806e00c,20,0x186c0d186e08e17151c2a4466e8e0b30345c7c755982b2e185c2cb8889c0136c271066e1819⟩,
⟨215,0x3e01c00d904c01a80c2057,83,0x316c5c58e3a151c06544e2898b2e4a5af0756182b1c083a00c2a818c2a643070aaf036d208a40d07a9096e30a44b00a6a8aaf1d6437fc5701599193c2b7cbd50eda1dd45ee4bd197982f0e5cd4bb817812e8260b8bd797b02f5c5eb4bd90ba9249e3da8c0c8f30302c006075f1812274460089da980c0e101c0038307090e0e1c2838a07170a0c43f89508afb01ae33a0c049814302e33a4685003b⟩,
⟨1286,0xa905382000f206b02c015c040019,20,0x125212ec4de16992cd4599426d00fb138824ec800076d19b832f400b8e1e3028605c6748564⟩,
⟨3946,0x375623007a03a01c00dc06483101800b005482440f206b03081600ae020,17,0x18452dd82cc4c158e281c3c604871615e129ca38a85958af81c566050c0b8ce9⟩,
⟨6213,0x1c00ce04001b80c205802b814009e04a01c0080032014,9,0x4f108ce2dd4b3396ca2dd05b983588c6c⟩,
⟨3946,0xf407403801b80c906203001600a904881e40d606102c015c040019,46,0xb1410e73098305860e0e3f184231a464f184530343da8ab10c621f2638685f90e2830326058c090e2c01b8005c2b212a12bc252d8a728e2a2f2e5e70bd110d11c405dac83c0f391c3c14185958af81c566050c0b8ce9⟩,
⟨3946,0x7403801b20c906002c015209803c81ac0c2057,48,0x19bc33b4358878f08c85ba0b8796f02e0261a8b3396692cd00fc458f0f6a2a2a56bcad895a32f2e4344674081d1b9e37907140e20302438b0c018be71e723878af094e50a0c2cac57c0e2b0a6860143850e2a3028605c6748d0a⟩,
⟨6220,0x6b1c1d20c905482000f205802b8080032014,8,0x303460acb041864277c4ef46ff9819⟩,
⟨3946,0x1c00d9064830015209803c81ac0c2057,47,0x2a18510067f0f1e1190b8796a92de05c04b34966807e22c78415090e1ed461305268b2b296c2be0a728d0a103a2988715885110f2373c6f20e200e146058c090e2c3006037000b8e1e17ce159029a18051c546050c0b8ce9⟩,
⟨6229,0x1f00e8070036419209803c81840ae041,50,0xc2d03cf07e2113c3c7899d2dd05c3cb7817013056599cb349668308803ec4ba15f70a0c2d485958cdc3022342840e885110f238a038500171c3c60946e18de41b9e6058c090e2c30062f9c2b20534300a38a8c0a181719d23da806b803b⟩,
⟨6213,0x1a9bce807003200e006483041600a9048821c0f406e03081600ae04a02000e0040019,20,0x1d642b0c800184528b630847478c1c18c456007c00f81236833a406e00171e725784a5b0afb⟩,
⟨6234,0x92c2c011008703a01c00c906202c015208003c81ac0c205802b8080032011,25,0x21b00fa06d42f50c6c0cbc1ac4c35179721a2141843c8e201c546048716001b002e3ce470f02a106166050c0b8ce9⟩,
⟨3946,0xf807403801b20c904c01e40c2057,69,0x18381d5638fc6cd8d981b203ac8c2d15152b625690c1d981a30485ba0b4b165b2d885948b65182b0542599cb3416662cca59ac1f8869d308a3d047a1079c296c57849508afb30aa33a01858d0a103a386870e0bf21c50388070f070a304a370c6f20dcf30066064c0b18121c58159029a18051c546050c0b8ce9276a3da806b803b⟩,
⟨3946,0x7c03801b20c904c01e40c2057,28,0x1c8636406de984c277e4ef89de8f6a1a1400ec6e78de41c5c1c28c0c9816302438b006e0534300a38a800b8e1e01ae6050c0b8ce9⟩,
⟨6213,0xd20674049611c08c03a01920c4054829813008a04381e80c205802b810405c02c,16,0x1f265600bcb8bff21a2048041505ea163c04884ba00fa0a68601400b870a⟩,
⟨6229,0x1a9bce807203200f807403801920c406082c015209104381e00c205802b8100040019,14,0xc348f801f2646d079c95f712e803e8b35982b1d006064c0b0017⟩,
⟨6213,0x7c03a01c00c906202a413007803581840b0057,57,0xeb226081ac431f04f3047608ccc3502a103500fc4c2a979721a23d047a1079c15f06114185881d1c56214443c8e1c1c503880c0180dc1e7259e0b7613ab200024ec52694b62bee25d007d166b30563a00c0c9816302438b029a1805002e38783850e2a14c46050c0b8ce9⟩,
⟨3946,0x3e01c00d906482600c2057,34,0xb0413be277a6114a8a95a42bc257dc4ba00fa2cd660ac7400e501d023da86720ce81a1400ec38500171c3c14d0c028e2a3028605c6749819302c604871600d7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1286,0x11888743f80f807403801b20c005481e40d606102b8124040019,69,0x63e260619788b306b11c48114c9ff163407e23cb87530eab1f0c41e0ad8812a024c14189d195a430762caca5b15e125422be0a728ce81a1438ac70c8e1a1c3838a0c130e2d304a370c6f20dcf30066014bb8171f2cca5c64b3316e82cce609071f8bd12e0259a0c0c981a305659ac08c80171c3c38a8c0a181719d26058c090e2c⟩,
⟨6213,0xdeb6ea436c17e07383801820b204b021c0f407903701840ae041,7,0x3ea8a2d8eab2bee04985a90b2b⟩,
⟨1286,0x23111608a444221d07c03a01c00d905481e40d606102b8124040019,54,0xa2c141521ca4078c2f0e24296c2becc228f3a1e6841e0800935c26c657f87fc100f274a4ed42830e3f17a26068b80971f305659a0b32966b023233a070d0e1c1c50388071500171c3c6050c0b8ce9304a370c6f20dcf30326058c090e2c2ef85dc0bed97ee⟩,
⟨1286,0x3e01d00e006c82600c2057,50,0x7fc079c30a24000a5b04f7147c24ec57c0afb0466012407d006f2cd660ac74005061a14207401d8e2b1c401c28c0c98163024037000b8e1e2f5a5eb8bd817b1054a2ea4716030b0a68601471500d73028605c674977c2ee05ec89278f6a⟩,
⟨6213,0x19d007482a40f206b0308124032005,13,0xe3f30a82f44c0d1701305659a0b35811930326058c090e2c⟩,
⟨59,0x1f00e006c82600c2057,37,0x4f1032a08cc5da96bc2cd63908c1598541d003940c228dff0a0c0a945d48f6a01b8606429a1816002e1c28c0298121c3c38a87168e2c01ae00ec672030b3028605c6748d0a⟩,
⟨215,0x1ac8d4d88c429c0fe07c03b01d00dc06d03401920c405f02dc1600ac053027012c091047022010e06e02f017408c036,13,0xb7517d8309863101c7204a450481b01d22e6a5d0400d8017⟩,
⟨215,0xd91eb1f4800f807903a01b40d906a83241800b0054027012208e044021c10007903501740ae04101e00e8040019,77,0x103622825cfcb988c3a2ef45de0a5e0962182c4d98add95621f264d44bf917e02f445e70bcb80d7161c58d0b08982f200421506f08deb1b8e475043087701bb037507050aaf0ce42894510869a30c833a0c1115b12b5e545470c0e5319c85aacb6817110f7c1dfc27b84f409e213cc23385641d4e11ac06e00fb002e60483df82d82cd660acc12030b3028605c6748d0a⟩,
⟨215,0x1ac7ce803e01d00e006c83241800b0054026010e079035015c082020,59,0x3b70bea982d285c47507560e0a16782cd475900d705a818583130ea71e9e18f82f504f705961dfc235869d01dc119c02480fb05b059acc1595af2b62394cc1218221974360c6c30ce4197a0c2c68505641e88037000b8534300a3430af08cdc00762934a5b0a6f29ca6050c0b8ce9⟩,
⟨1286,0xd36668815009804381e40d405802b8104074020,17,0x168f050e59a009402a4025660c43df8ce406166050c0b8ce90ac814d07a20017⟩,
⟨215,0x67401f00e807003641920c0054026010e079035015c082020,30,0x72007b1166a1a7416c00f52cd660ac487182401ae3618c0b18120a0c0c2c685003b0ac814d0c028f44002e2934a5b0a6f29ca6050c0b8ce9⟩,
⟨215,0x33a00f807403801b20c906002a013008703c81a80ae020,23,0x60acc12166b1b0c04acc0b07be302460345798af801ae52d8a729814302e33a4685003b0ac814d0c028017⟩,
⟨1717,0xf8070030415007903501800b00570208080032005,16,0x11d41ad409d01130f7e6048c0b0d86304860acb3580fb12e857dc5a90d8a⟩,
⟨3130,0x1bab07883a01920c105c02c0140091047022010e07902c015c080038,4,0x157c47505068afb⟩,
⟨3946,0xd63e7401d00e006c83241820a804c021c0f206a030015c080020,61,0x14c31b8a5fb8a65103c2f062858753878a1bec39107590a211c1c30e87a7862628ba46d031f05ea09e80f58165877f0d3a03b82338067009203ec16c17112cd63860c1595af2b62394cc1218221974360c6c30ce4197a0c2cc0a181719d234282b20f4401b8005c29a18051a18578457d8cdc⟩,
⟨6229,0x34d80f803881a80b00570148080032005,2,0x3ef00f1⟩,
⟨215,0x19d007c03a01c00d906482a013008703c81a80ae020,62,0x55f090e1d6433b4a2e8ce11ea225c80e1886423a846d0925006a00940fb81f883d9089a382c33598551c2e39486c218242e1e5a58b479686305659a4b3416652cd604e8152012b2ffc1efcc0918161ed429bc57d86b501ae33901859814302e33a46850d8a0076600c2b20534300a3d1000d8017⟩,
⟨3946,0x1b2304001e40d405802b80a4032005,6,0x40387fb02163390c159824⟩,
⟨6234,0xda86c8c2000f106c83541920b7058028012c091047021c0f207603901a8070029,18,0x7350a1f1d4e201cc168ddd1db85cf082391d41c98342879895b12b5e5c44c159824⟩,
⟨6242,0x6dfb647a6e07c03c018006a01c00a4048008,4,0xfb809cc7071822⟩,
⟨6234,0x19d007c03801b20c906002a013008703c81a80ae021,49,0x185a239e61887590f6a1e9e25c827a04f70c7c142011a02482cd63860c15813a0548394cc1207be1974360c6c3180d302c2be068618120dd257842aa94e519c8337065e830b3028605c6748d0a0076159006e00170a68601438b8712⟩,
⟨6248,0x33a00e0064830415009804381e40d406002c015c082021,33,0x111135227306c3181630241ae83df850801a41368a2d897426124b846be95f70db21b9436306c80dc81b605a90ce40ac8037000b8534300a1c5c7988712⟩,
⟨6249,0x6eaf3a00f207883a01920c406082c01500a0048821c0f205802b8100070028,23,0x4ffc3db9603282c409ca16142b21105f68bcb8ae51dda60cc8ea0a0d3028605c6748f3125425784a5b0afb⟩,
⟨6250,0x6c8f3a00f207403241880c1054028012208704001e40d405802b8100032010,17,0xce1142e2884707186907ac3da8c0a181719d2159000b8afb304460907298ce4⟩,
⟨6251,0x6c8f3a010006082d81600a8048822010e07903501a00b005702000a0042019,31,0x40f042a0f4f0c4c1dc031f05ea15ca1d6c2de8aaf0976130c6ec0929143e13684e2077f3028605c67485640e2e16945378afb2d3e5c44c159824⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨6249,0x6b1f3a00f807403801b20c905802a013008703c81a80ae028,70,0x3db8dc51ea228580e689c413d827cc4ba11e81c8c4d6cac014ef23a45484bf70f5c30665e0cbc1078a28ba61aca650ea71bec391070718693028605c67485640036005c79892a1296c6088ad892112b5e38607298ce42e2260acc120eb230d4545465d0cbd1a18578457d8cdc1b063618c34003b30b41004389071701ae14d0c028d0a⟩,
⟨6254,0x19d008003c41d00c906203041600a004f824410e040,19,0x409ca04942c21103e4c98113082fb45f50bcb8ae51dda60cc8ea0f3125425784a5b0afb⟩,
⟨6249,0x358f9d007c03a01c00d906482c015009804381e40d4057,69,0x1521039e60cc56f882828ba532840f8ea70eda1f18507006a009409cc707080e30dc3d3c31f04f7049001a4284013a054861a418585640036037000b8f3125422934a5b0a6f3028605c67498221ca63390b3596922e2260acc120eb230d4545465d0cbd1a18578457d8cdc1b063618c34003b30b41004389071701ae14d0c028d0a⟩,
⟨6249,0x1ac7ce803e01d00e006c832415009804381e40d4057,26,0x407006b23960f5848718692d2460acc120d8619c80c2cc0a181719d2005c38904010a68601457d986830b4035c01d8d0a⟩,
⟨6250,0x1babce803c41d00c906203041600a004c024410e07902c015c080008,11,0x18f8124186e2cd62834c15856401b8005c29a1805⟩,
⟨6254,0x69b33a01f60e006d833c19a0bc83e01e20e606082c0140098047021c0f206702c010005200a,27,0x57bca7b84e61e9a2b74982863e12e60920034804a04f259a4b47970f2e1c159006e15e1296c2bec1520534300a04e800b8807⟩,
⟨6254,0x34d99d007c03c41d00e006c83241820a004c024410e079035015c080029,49,0x13db282c4fb8a160ae51d6433b4c37080719c234f8c35174d2eee5d64b9e0dd72092580c7ad102721105454adb12502fc05f68bcb982e1dda60cc8ea0ce419d0342801d8f31254257848e494b615f60a901859814302e33a429a1805⟩,
⟨6255,0x6dfb6420f003c81a80d2029,5,0xdc11c1c20144038814⟩,
⟨6257,0xd3603c01c008003c81a80c005802b80a4032005,23,0x13d067680692e1c59a4b47969000d61f78705982b021661bc7298d841ed433901859814302e33a46c50564⟩,
⟨6258,0x1bd7d3667402000f807403801b20c9060826010e05702000e0052021,53,0x134e2b6240fcb01925012cc4110ba017311db85ebcbbc903c2f0e5e18bc1978215be1c607a78626260a51745ba063e0bd413dc4b98025049001a428403652cd633a068500dc0e2e3cc4af091c9296c2bec38902a406166050c0b8ce90a68601409d0017⟩,
⟨215,0xce803e01d00e006c832415009804381e40d4057,76,0x269c4110ba0140020785e186e30adf0e303d3c3130a16260a517431f05ea09e825cc12400690a105c38b34968f2d2001ac75315152b621f787220e171978382c7290d0b1b0861bcc12182a305661c8759187130dc0a908e487bf30246058c3494b62bc22becc34185a1e621c4838b80d701b8005c6720cdc197a0c2cc0a181719d23428c108d8a0076159029a1805⟩,
⟨215,0x67401f00e807003641920a804c01e40d4057,21,0x166b3056084c386982405483af86a5079e01ae1590c010534300660141859814302e33a4685003b⟩,
⟨6249,0x1b2303c81c80d40300148064010005,6,0x6da8108050e5a48c159824⟩,
⟨3932,0xd9189983820f807003681b20c905d02c0140098048821c102079,14,0x7200e4623a856007730f811eb83cc4c1212a12bee5e08ba01786⟩,
⟨6254,0x364607903901a80d2029,3,0x36d44028807⟩,
⟨6259,0xce883e01c00d9064826010e079035015c052019,56,0x1c801f6c5738f5c2b5e56c892817af2f083a9c094945d1cd4371c57c0a1f142c57dc36086bf121c3ac827a096e12e81c5c0358f6a00d2142016c0ce806166050c0b8ce91a146034c0587eb1c30394c6c1966b2d245c44c15982430dc3618c0b1812301800ec6720017⟩,
⟨6189,0xdbf6c8f3a20fd07403641aa0c905d024410e08103c81a80ae041,22,0x8441794204e5f5cc16942e23a847287560e4016782cd47590ce43028605c67498241e6256c4ad79515⟩,
⟨6260,0x6c8c10007903501600ae029,8,0x19c233b43fd971130566090c370ce4⟩,
⟨6261,0x33a20e807003641920c004c021c0f206a030015c052018,37,0x182d197460d87538d0c09f8280429885302542169457b94e519b832f43f58e531b065a48b88982b304861b867218741b0c6058c09180c1a14005c299180630126050c0b8ce9⟩,
⟨6262,0x6c8c1c00c104081e40e406a02c0104052024,15,0x36d450b071e0ed825d038d95f711d42d483f596922e2260acc12186e⟩,
⟨6263,0x36479d108003c41b20d5064830413009104381e40d406802b8100070018,31,0x60bc7538a1f13b42710264896e15ca60e4c1991d41c98339068517113056609029884fc2542169428c0f31239014c057d98093028605c67495af⟩,
⟨6194,0xce883e01d00e006c832413008703c81a80ae029,51,0x1c783eb0db5142c2710c190eac1d4e39147220e4030ee472028c0cba306c343027e05310a604a842d28afb30ec61d429918730274005c66e0cbd300c6024c0a181719d21facb49171130566090c370ce41d6461d06c318163024603001d8d0a⟩,
⟨6261,0xd3767472ee1180600160032008,10,0x2d5825004224a842d28af729ca60241859112⟩,
⟨215,0x1f00e807003641920a804c01e40d4057,49,0x9290986287c26d09c4155e25b85729839239829b89508afb0db061d438b97840e22600816c02a41d743af809298321d6461d0c3717112d3e59acc1598241b0c60583f598120f7a4448c0600d719c860241859814302e33a4685003b⟩,
⟨6194,0xce8092c2020f107403801ac0c9062030416e0b0050027c122087,15,0x55f87a68f932eb25ef4bcb973c1dda53dc82491d41e623d3c98295e1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨215,0xf807403801b20c905402600d4057,50,0x3587de10123810c190b74004a61c88e483650dd252d8afb897312e818f828405550e241c5c124055801b80b601520534027460143df980c30245a48b359816002e60ac6c30d4a1d003a0406b8ce419d00c2cc0a181719d234286c5003b⟩,
⟨6194,0x1d20e0064830015007903501800b00570140080032014,18,0xc320b3530563804c120d831b0c2be0c0b180d30241ef83df8ce43028605c6748dff⟩,
⟨6194,0xce803e01c00d9064830015009804381e40d4057,30,0xaab0e171c1639483ee0d8400d66090b47982b2cd059ac095983230b433901859814302e33a46850d8a007637fc06b856401b8005c29a1805⟩,
⟨6234,0x33a00f807003241820a804c021c0f206a03001600ae041,5,0x18680d6a14d0c028017⟩,
⟨6248,0xdd587001820b005402800f207103401600ae0400140080032005,14,0xa350eac15ca1dfc7228eb201f66190c0a181719d20370b35982b⟩,
⟨6258,0x3647af4d6382000f207103501a00b0019,6,0x50b858c0ac85c44c159824⟩,
⟨6248,0x19d007483801a00c906082a013008804381e40d406002c015c080028,38,0xa350eac30d62b947228eb230e461a0c1991b407ac0fc4062966b30563804c120d831b0c6058c0907bf19c86050c0b8ce91bfe600c2b20534300a005c95094b61a18578457d8cdc⟩,
⟨6263,0x1b23ce8034018c098044021c0f206a03401600ae029,29,0x1cc1e9e1db431f04f70e241c5c025024800d20b60b49166b121c60acc34982419c8159000d80dc002e0a901859814302e33a429a1805⟩,
⟨6264,0xdebe7401a00c604c022010e06802c015c070029,25,0x1cc1e9e1db4487063e09ee1c4838b804a00d6092003482d82d2459ac00d80dc002e0a901859814302e33a429a1805⟩,
⟨6194,0x67401f00e006c832415009804381e40d4057,53,0x97328d41420572966930665a408e48eab00d61c4838b8e450fbc61547590e3f30e2555870b8e52305661e0c0918161b083618c3b9868296c57849508afb30b460c800b8ce406166050c0b8ce91a1460846c5003b1bfe5490859953c01ae159029a1805⟩,
⟨6194,0x33a00f807003641920a804c01e40d4057,21,0x166b042660ac386982405483af86a5079e30641590c010534300660141859814302e33a4685003b⟩,
⟨6234,0x1f00e006c832415009803c81a80ae019,48,0x12dc2b748e614b504285e10ba7871130041c5c76b08fd1d743af816c02a430e660241858dff22241fac759166b2d2460acc120afb15f02cd4c3a07bd1a1438046c180d71b0c6058c09180c00763390c06980b30646050c0b8ce9⟩,
⟨1225,0xf807003641920a804c01e40d4057,53,0xae530661324ad791c80a3032e8c1b0d0c002e13f02988530024a14c8c2d12a10b4a3ab057c0afb2d24391459a8eb230563804c3a18241b063618c0b07eb302460343de980c301660c86720cdc197a6018c049814302e33a4685003b1bfe42cca9e00d7⟩,
⟨215,0x7c03801b20c905402600d4057,22,0x2ac053430f060143df980c30246058c158d861a943a0074084c92a7842cca920dff01ae34286c5003b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<98 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x8000fc01f003d007800e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a30ca0124024183f008e0118022804400860108c348041 else 0x17802ec05d00b9017002dc05b00b5016802cc059183d016202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a021004180820102020003f807e)) else (if page<4 then 0x1f803ec07d00f901f003dc07b00f501e803ccc2a80f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1018002fc05f00bd else (if page<5 then 0x27204e009b8136026a04d071e8133026404c4098012f025c04b4096183c025604a00938124024604880908120023e047808e811c0236046808c98450230045c08b01150228044c08918580220043c087010d02183da8085810a021214200840107020c041408201030204040408000ff30ba1ad407f00fd else 0x2ee05d80ba817402e605c80b8817002de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae60d80ab015502a8054c0a9015102a0053c0a71843029a05300a5814a029205200a38146028a05100a181420282050009f813e027a04f009d813a))) else (if page<9 then (if page<7 then 0x36e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c48188030e06180c28184030606080c0818002fe05f80be817c02f605e80bc8178 else (if page<8 then 0x3ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8 else 0x46e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f8)) else (if page<10 then 0x4ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131983804c40984130025f04bc097412e025b04b4096412c187504ae095812a825404a609481288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238 else (if page<11 then 0x5600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029130d40a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e077609f413e186204f609e813c82783080492813b8276 else 0x5e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b1)))) else (if page<18 then (if page<15 then (if page<13 then 0x65e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd834902f505e80bcc17902f1 else (if page<14 then 0x6de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330 else 0x75e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b88370)) else (if page<16 then 0x7e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780ee81dc83b8076e0ed81da83b407660ec81d883b0 else (if page<17 then 0x86010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830619c20b8416082a1050209841208221040207840e081a1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f2 else 0x8dc6130c32046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431))) else (if page<21 then (if page<19 then 0x95c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f else (if page<20 then 0x9de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826804cf099c133426604cb0994132026384c6098a131026193770984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af else 0xa5814ac29505290a50149c29301250a4a149029185220a42148028f851e0a3a147028d851a0a321460c3805170a2c145428a05130a241444288050f0a1c1434286050b0a141424c27185717cc141c28285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f0)) else (if page<22 then 0xacc15942b205630ac415842b0055f0abc15742ae055b19be15682ac85580aae15582aa85540aa615482a885500a9e15382a6854c30d6152c33898660a9461102a4984a0a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d else (if page<23 then 0xb4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af661c82bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7185930c015b42b6056b0ad415a42b40567 else 0xbc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a4))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xc46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e4 else (if page<26 then 0xcc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e18983128624 else 0xd461a8835085060d401a7c34f069d30921a7034d98560d341a6434c06970d2c1a5434a06930d221a40347868e0d1a1a30345868a0d121a2034386860d0a614034206830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c0337866e0cda19b033598610cce19983328664)) else (if page<28 then 0xdc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036581290d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a6118c2d86a4 else (if page<29 then 0xe4061d838f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e2 else 0xebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a2874430681d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e481c8c3910721))) else (if page<33 then (if page<31 then 0xf3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b08760 else (if page<32 then 0xfb81f6c3ed07d90fb01f5c3eb07d50fa860c43e987d209a21f443e807cf0cd21f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a0 else 0x102e205840a881410262048408986f1020203c407186e101a2030405880a101220204038806100a20104018802100220003ff87fd0ff81fec7c9187430ee1fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0cd41fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd)) else (if page<34 then 0x10ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818 else (if page<35 then 0x112e225844a8894112622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c8858 else 0x11aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c2308460dc46088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898)))) else (if page<42 then (if page<39 then (if page<37 then 0x122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d6 else (if page<38 then 0x12a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d308e24f049d893a127224e049b8936126a24d04998932126224c0497892e079624b4495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916 else 0x132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac985112b0255c4ab0955)) else (if page<40 then 0x13a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994 else (if page<41 then 0x142228405078a0e141a28305058a0a141228205038a06140a28104960a031404280461d0a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d4 else 0x149e29385268a4c149629285248a48148e29185228a4414862908c1c8a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c513184f144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12))) else (if page<45 then (if page<43 then 0x151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50 else (if page<44 then 0x159c2b345660acb15942b245640ac7158c19a05628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90 else 0x16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e060b05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b40c258acf)) else (if page<47 then (if page<46 then 0x16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3302542cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c48588982d16202c3c5870b0d else 0x17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b) else (if page<48 then 0x17922f205e38bc6178a2f105e18bc217822f00c2f8bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b else 0x181230206038c06180a30106018c02307430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca)))))) else (if page<73 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then 0x189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a else (if page<51 then 0x191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b else 0x199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b)) else (if page<53 then 0x1a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c06b8ce219c200ec670012619bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb else (if page<54 then 0x1a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d09 else 0x1b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d49))) else (if page<58 then (if page<56 then 0x1b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d89 else (if page<57 then 0x1c0e38187028e041c0638087008e00305e37fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc9 else 0x1c8e39187228e441c8639087208e401c7e38f871e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c61047128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e08)) else (if page<59 then 0x1eb83a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e48 else (if page<60 then 0x1d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e87 else 0x1e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba8c180ee91dd03b9cc1718331dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec7)))) else (if page<67 then (if page<64 then (if page<62 then 0x1e823d0079f8f3e30a43cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c3478618631e163c287848f081e0e3c187828f04 else (if page<63 then 0x1f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b5985c1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba61347ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f42 else 0x1f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f911f203e3c7c70f8d1f18614c7c58f8a1f123e207c38f861f0a3e107c18f82)) else (if page<65 then 0x20003ffc7ff0ffd1ff83fec7fd0ff930bc3fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc2 else (if page<66 then 0x208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c80510092010401c80310052008400c8011001 else 0x20fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c2096412882481112090411c82310452088410c8211041))) else (if page<70 then (if page<68 then 0x217e42f885e90bc217642e885c90b8216e42d885a90b4216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c1ff88429084210642088409080 else (if page<69 then 0x21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b4876186d21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0 else 0x227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff)) else (if page<71 then 0x22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f else (if page<72 then 0x237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f else 0x23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf))))) else (if page<85 then (if page<79 then (if page<76 then (if page<74 then 0x247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff else (if page<75 then 0x24fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649249241247248c4914922124324844904920123f else 0x257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a089409280)) else (if page<77 then 0x25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c330764b0896092c0 else (if page<78 then 0x267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff else 0x26fe4df89be937c26f64de89bc937826ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f))) else (if page<82 then (if page<80 then 0x277a4ef0c1a93bb277461209dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c09380 else (if page<81 then 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d530a84f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be else 0x287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078c1f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd)) else (if page<83 then 0x28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c else (if page<84 then 0x297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294c3614a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c else 0x29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb)))) else (if page<91 then (if page<88 then (if page<86 then 0x2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb else (if page<87 then 0x2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b else 0x2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b)) else (if page<89 then 0x2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb else (if page<90 then 0x2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb else 0x2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b))) else (if page<94 then (if page<92 then 0x2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b else (if page<93 then 0x2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb else 0x2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb)) else (if page<96 then (if page<95 then 0x2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b else 0x2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b) else (if page<97 then 0x2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb else 0x182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 49, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6257) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6188, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank42167) j)) : ∀ i<6257, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
