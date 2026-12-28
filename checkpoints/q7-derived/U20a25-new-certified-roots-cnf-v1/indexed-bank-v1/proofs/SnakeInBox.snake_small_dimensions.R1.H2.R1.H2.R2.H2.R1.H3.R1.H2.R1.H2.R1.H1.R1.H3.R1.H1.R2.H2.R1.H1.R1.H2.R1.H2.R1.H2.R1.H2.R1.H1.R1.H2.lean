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
    let pair : Nat × Nat := if page<98 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060304b332880454200c070908025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,528) else (if page<2 then (0xc010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010102e9019d329b45090324070a071f0b02318a018008391f1816070202a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070201872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e050230a102bb01801f10410603318a018040200404318a0180411f1805032d02a530e61f200801990704019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070235aa07083a0710060301c02018071103050700,552) else (0x31c61b213807180818080301c0270a0e040332c701af0f3a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d080304180602019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c106190305019d31913001901f110f0a0710010e0c0232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b06032f8502b308019f100a271007090301e118060303338d03d8380319010408080231881f1c0445572907032eda02ae41202003780704048731e3042537410807080201872d02a52d32a8045c35080303c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c0408050400,544))) else (if page<4 then (0x1b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a120503048731f0602801161110080302ff30f9310197380504018e322f030432f401870712012e060432f004b70205018707120127050504a80f0709040301e32d01f72f850494120507080201c0011f18040401c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f180c050700,596) else (if page<5 then (0x36e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f070131917926181105042d33c118686f1009010e08210b022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a022eef02b33d43412e060303d92f8602d31838100e2009090116180d03318a018040200f0503328a0e1808060c170705328a0e19071201161108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da250335040332a55940241b0918031809017d032719011f07080905160b01039538040612030315080104872eea1c03a90188050231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091706030f090a0e0828060201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f050335a3070f12040536d7071110012e06032d33fb01b73018050333ac097603020211070301c0011f010e050301c137020433cf781602100127070436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060301b501cb318a3e126e190704338c02eb26090829280706181f192f0f0a080116090402d001072d02a5318a01cf08210714050900,639) else (0x31b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f08071907023193602067040333c6280f06220811070231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022eef02b35d2308392e070232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a064017050301b728081804023485120807110503019d5b2eab02a3019008282e020f0a022e33e776060417060401ef010801bd2001b608120807120e090202a301af11030501da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401e330e002ef780709061201160a0433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420050300,563)))) else (if page<9 then (if page<7 then (0x338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b0107051c060233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080132a4200180410f0f050c33050a00,624) else (if page<8 then (0x1e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d7502806010504061210060b00,404) else (0x517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e0210070400,518))) else (if page<10 then (0x1a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c1421060234ae021c20100102090315130554050a0a17201202318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e02201906050c081000,596) else (if page<11 then (0x100808030140010320010304040220581e0206080120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060103db31df091f0503111008070a0e21011738100131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060230fe03d20f3a040301af1435030330df039b2908110503019d31a9724e2e0a060330fe03d20f32040430a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a261804035b01b532f608305632070401b1102f030435ad7e12070920060f080301af12020501c00130030401892d35a803082d33a95001af111001200e090333df01dd0206348301b9231107051c080800,507) else (0x39f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d0701083802026201032018020230010310100202300808090400,471))))) else (if page<18 then (if page<15 then (if page<13 then (0x39d01060398300c0309050202e9019d31d97b05072d0a0a070203180d0133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a2300c02220a0600,467) else (if page<14 then (0x1e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a0300c0309180c0700,402) else (0x60200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e010504080e0700,422))) else (if page<16 then (0x31e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a0500f0300,538) else (if page<17 then (0x2f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f85048a020330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b3374009050202e9019d2e31c2202009183f0a1708070d0101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189100600,499) else (0x1e32d34c7071148060333de2020290721060536d707111001370603019f22200304328f201030061d0205170903019b04210116070416070902402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09022001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c110400,445)))) else (if page<21 then (if page<19 then (0x1c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b05140b00,451) else (if page<20 then (0x2d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a080236a136072101190707020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207160a00,461) else (0x2eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd10510302319501da2519070a0718080432fd1507080c11130c0a470a0232a73831030202ea40092d2b28060102f0435d230401019d2f8603a3077005022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f20200905061730e301a20204050630b765202003183f0a07180a0130a303a3170861100601029030fc02db5818070f02100116210c0230a3028b01a8180f30060430a3028b01a827102009180802019d2f86028b01a8183f090810080a013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a828170300,548))) else (if page<22 then (0x33ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105022d01e232c906774047010b0d0a2e0c025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f0303202002022018020202d331d03f0b06081709010e0f021001171807081201348859104e210503029030eb135508300401980201171105031107111112072fb45d01a820072819071108090e210117201002318a018d330f080a060336d70721011f0117070202be2e32cb437a1606022f8503cb1f0a160a07100709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f180500,526) else (if page<23 then (0x1c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a56707014005012f2d34c707080702103f090120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f22060330a102d3071107030d2011070a460c0201ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221190900,439) else (0x202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c0301811a0600,400)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x1c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e100501047c60041b03060137040a012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af01801b0300,480) else (if page<26 then (0x35d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303904401d0a00,509) else (0x19d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0101ca31fa10110e0f120116070a0232ac01c708300302021a0801318a6f200305318a018708022f200602318a0180080633050331aa60080612210603318a0180080533011f070232ac0180470835050330a3320381180f07290508030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a0702173185018d0208290719070902018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f07020960121c12012e070230851c02d85b5718060201c10e3005050e060231d81f4111170613171007090b0130a1039a191829160910080901308501f601f1182711070504200a000180010132c51c02cc01934c05015b33c5086d02401f0700,619))) else (if page<28 then (0x2eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c2f03032020200301019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018001034008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132bb6f110f08491f0901370a010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac018047083005026f2fa001f10a4528090611180a0707220e0303976f30a901b709280611180a07072101162110010180400b34031e200700,472) else (if page<29 then (0x2d31ba5a038d07080927080334c31f40080708121718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c8487703012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c02045720210600,440) else (0x41ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504000394150318042506012d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c05240800,380)))) else (if page<33 then (if page<31 then (0x3288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c0459070230a3018b01c03f09010f1751180a0131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050233b80104329b0e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c270400,432) else (if page<32 then (0x33ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070904023008020236a13607210119070608090130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f0b035b2e01e0019d5b2eab02cb01020504031513050a22110f3e02081602349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010201b430a302f5022c050230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c015f280800,487) else (0x2d35b0020331d90187020334dd018202030808020233a75e020334d0010433f601045d34b1020533d777020401b633a54f0f040333cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09060140060110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f02070731070134af020c640707020612090235a3070708040e2f070132cf01800870070906090a090235a3070f12040302d332800a2e10010e0f0210012e0c012d35b8020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c170702348901811f0f090a161808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd4008290400,459))) else (if page<34 then (0x4532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1040290600,421) else (if page<35 then (0x2e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c90878082e0500,494) else (0x18001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a060f0101ca31820305071c0514071f490b0c02019d5b2ed90191019802011711050a110e144607040531130031f3120e78040101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf040530e101a857060a20060201ff030607110f060201f70806220811300700,554))))) else (if page<42 then (if page<39 then (if page<37 then (0x38c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac3505051748171008012eac038b18370403038b18181f310f0601018001034001030e161a020e310600,451) else (if page<38 then (0x1c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc03070215190604040109010708080509130321062e1201b9050403090c13050903011c11020151140101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722090331c601c02e0a072101470a090132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70309191d0309320800,545) else (0x1ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b51360800,513))) else (if page<40 then (0x35aa20204804032d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f080a370800,547) else (if page<41 then (0x5a34c9070f020e0220080135aa20204811050301f807050c040301fb04080911050235aa10304821050333d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050333ae0199070f10020f070233d401f8071110010e11080101ff03020c0720060201fb0411111609060135ba091f080908100f0306010e2101170810015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030482121370900,527) else (0x5b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490406019d309101c03f09010710055b0a0231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e200301329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4805032d2d2e2d33a90184030902220c08071f0a0721110201f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c07110e0220380b00,503)))) else (if page<45 then (if page<43 then (0x1fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d030701023b0200,497) else (if page<44 then (0x30f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c0202cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe01060e14193e0700,578) else (0x3880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f090405570901019d3091180e01b20e110807110a032e338f081851400600,537))) else (if page<47 then (if page<46 then (0x40c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477030333d0180605150a36100802020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e2b090135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c1707015b02d231d4150f040c0f290a06080f130e0201ff05030911050201a00f02070a050235ad0184010b100716070132f301910a0b15410600,497) else (0x1001020801020220020104a0180201200102080102021002016020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e70410400,312)) else (if page<48 then (0x33d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e7671906011006012d03ab2fce605739010707220e18090f0e0101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189200402081802021b02d1019903031b03cc021c040310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180470200,444) else (0x1e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b040001800101019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb073509570603180810490400,431))))))) else (if page<73 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then (0x3b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c030938404c0800,430) else (if page<51 then (0x2004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf1402070f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e0700,414) else (0x80102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f30180030104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d04020180040c510400,357))) else (if page<53 then (0x8021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070034f20101018001012eef02b33d43081722070106022003011c01d201f906051d06011c010135aa2020480e14060118071021102e130701080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f90204111001570700349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c04075605000180550200,391) else (if page<54 then (0x30fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f590700,387) else (0x2d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0a09021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26600400,595)))) else (if page<58 then (if page<56 then (0x34e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003011f2005040107110e0901260b012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c0010234970180600300,352) else (if page<57 then (0x358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b1097106040334a3030c15030405071937040302066a0f0001800101019d31d930203f050132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c0102080802020404020102650200,392) else (0x2020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d70180030132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b107094039066a0700,372))) else (if page<59 then (0x31bd01a501c9180601100f0a1008070a06080f0102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10710600,446) else (if page<60 then (0x2e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908790400,470) else (0x2ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d0505019d31d10102090201090c0c160a0c055a01f13f0908100f070302ca4603071001030b0803308d02d70a20040601ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f0703018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f20180b01860800,535))))) else (if page<67 then (if page<64 then (if page<62 then (0x19f29110804042d31f202b8030e2a060107071f0b0202c9100f11080710070333c907210f110117070f09027901e702080e18060307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f113008025b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a07110101870900,500) else (if page<63 then (0x1c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c110505150708110c100604018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a15070313553804019802011711050a0208070e0a1002510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e09030f090601030d0f0a07090503070d02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010131e801e10f2116020f070301cf291108071f0301870800,514) else (0x1ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c02703042e2d31f101a401980201280503180b032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f19100f0a01870a00,500))) else (if page<65 then (0xe0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5070709071201870700,475) else (if page<66 then (0x401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c30070401c0032d03042d32fb01df0305338701d0020501c31c1108040331c401b60a1f120504070402a5030801c107073a01070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e022001870400,481) else (0x19d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c19140b030601880b00,582)))) else (if page<70 then (if page<68 then (0x1e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a00080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f080719072101880900,431) else (if page<69 then (0x1001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050302b1071110080729070301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9201807050a018a0700,490) else (0x20010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e010212018b0700,412))) else (if page<71 then (0x4001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240020e018d0400,380) else (if page<72 then (0x400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c0301200838018f0400,427) else (0x2c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c01910400,409)))))) else (if page<85 then (if page<79 then (if page<76 then (if page<74 then (0x40010308101003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd38040301950500,390) else (if page<75 then (0x20010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c01001970300,431) else (0x1e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f8070305283001990700,385))) else (if page<77 then (0x21e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e0105041724019b0800,446) else (if page<78 then (0x2023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d0501202002019f0400,416) else (0x2ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a0505040118020720090102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e01a10400,390)))) else (if page<82 then (if page<80 then (0x41c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b060102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a70600,424) else (if page<81 then (0x100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010333e0010310010302ba010402ab09020308200202021e2001a90400,397) else (0x818200301018731ca0203103010030140020e03014004020202020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa020b0109050301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f08200701030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f0702030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f0306182301ad0700,443))) else (if page<83 then (0x2d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c2001b10400,435) else (if page<84 then (0x1401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11110801328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d01b70800,497) else (0x2023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b052006012501fc030b010c040b1a090101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021801bc0a00,441))))) else (if page<91 then (if page<88 then (if page<86 then (0x20010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c40700,327) else (if page<87 then (0x101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d11903031010020210010308080801c90400,329) else (0x33cc1c04070401040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c0420030110010304081801cd0400,315))) else (if page<89 then (0x20e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600,373) else (if page<90 then (0x5b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c03010206020204041801e10400,307) else (0x1e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018933d401f30300,293)))) else (if page<94 then (if page<92 then (0x1cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed029f0200,278) else (if page<93 then (0x1990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf02c90200,280) else (0x19e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a5010101a20101019d02ef0200,278))) else (if page<96 then (if page<95 then (0x7101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a2038f0200,261) else (0x4101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017503b70200,218)) else (if page<97 then (0x2301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014503df0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012704810200,230)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6257 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6257, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6257,0x674038019e0cd03801900a804c021c0f206a03001600ae028,40,0x1cf0293c51d8eeb161e1f40595870729f658f0329879f13401cc039a850409d4094012900e32d6061c0c348dbd0568616cc290bde30ae1f783ef831b30b26170690057d01bc005c2a3984a⟩,
⟨6258,0x19d0125838015009804381e40d406002c015c082008,17,0x18691b7a61c0c2d96b030ae086c35e056806366164c2e0d200afa151cc250a9f⟩,
⟨4519,0xce808c44521f607c03801900c0054026010e07903501800b0057,60,0x2c0025bc8d011a726843e34791088c0f1a267832d073500d80130087025005ce0598b8096d72d600a20728093830e03a2c02098691b7436f440e985b17bc615c5930afb165661c8a7d962625c254a868d8d1f2f8215f406f0140002e0accc3897cc2f2e5e8c18d985930b834802a3984a⟩,
⟨258,0xf8070030415007903501800b005702080a4032005,14,0x6a810e09d4527c4d0163c0dec1b8c3728102170e346c2be80de⟩,
⟨6258,0x1b23ce807003340c104c01e40d405802b8100052005,34,0x4409343161e2c5c32d073500d8043812802e72dae5ac049c0eeb30e00104410083430d2346c2be80de05660c6c2a3984a2c4c29f454f94fb165c6164c2e0d20⟩,
⟨6259,0x3643a9ace808843800f8079036418209804381e40d40570248100052020,42,0x58b9125133e3bac43e0282051847d44278e4f07fe01b0745043c12705d50b6a18700d0a5ab8b5696b001ea086c68d8d41309015f47c10140002e0acc18d985930b834802a3984a153e2cb8c2b881d⟩,
⟨6260,0xdebe9b04620da06082e81600a003c81a00b005702000a4032005,9,0xb0f133e3bac08701112d605e5cbe6057d⟩,
⟨6261,0x34d99d011884601820b0050026010e05802b8100070029,24,0x2082262ca25149416244d18a50899f0a0e1968087023c04a05f04be600de002e0acc18d985930b834802a3984a⟩,
⟨258,0x33a00f8070036415009804381e40d4057,55,0x2c3c775899f05180a08baa16d42d5c5ab4c3a8e4f1d1461c0c3a120a0e601cd4c39881d17c0615cc2d8dbb1b7a61c8a7d9626165c04088d382b3028061c400b8d1b06366164c2e0d201a82370468b17f32fea5e8cbcb97cc2fee6080bf9128f1a3215f42a3984a⟩,
⟨258,0x19d007c03801b20a804c01e40d4057,21,0x16b0043661c0395986905663bdc6c087be020415f4c2385473090612818d985930b834806a08d16⟩,
⟨4519,0x674438011804081600ae03801880a4032005,15,0x1ba0595899a0dbc1b7008702e706366164c2e0d2030a461407758938⟩,
⟨6257,0x69bb3a20c00540260062018,7,0x143047b92e10b822ca8a95184e⟩,
⟨258,0x7c03801b20a804c01e40d4057,50,0x6f60a440ee827c04cd0b0f0a4815102a18b2e0e7c61c48d3893804f80130bab16d72d603bacc38082030d205006de8017056c616c4070ef617bc615c71a87dd22a661440810d1b309c0c6cc2c985c1a40350468b17972f985fdc9478d19⟩,
⟨258,0x3e01c00d905402600d4057,39,0x61d449c06dd0e6a01b408f02e70ae0151cc25081e0fbe61447278be030ae5b5cb580e8730b6005cc380dbb1b7a360475c0eb902045fdc9478d191a360c6cc2c985c1a4035046e08d16⟩,
⟨671,0x364624b06482600f206b03481600ae029,30,0x14f8e5e108238d873387350e602cac38382e71cc82ea401283752d6015c0c38186905660c6c06f05473094398c0a000171cac6164c2e0d20⟩,
⟨1854,0x3e01c00d906482a0130057,49,0x7361d7e3bac49c011104f80a7c0a00eb92dae1cd4398135629f652849a30b2b0e0e58f04d002e71cc8196812802b3063603784b2810e2d6061c0c348dbd30b6615c7328d16002e39582b807bb0a8e61287318d4102046164c2e0d20⟩,
⟨258,0x1f00e006c82a0130057,48,0x1dd62c5c49c01112f98056840e97f717bc4a3c39f134616561c1cb1e065a12ca268039a8250021c0b9cb6b96b030e03ae4c3480de056615c06de854730b6005cc2518571cac398c3dd8e651cc8040818d985930b834806a08d16⟩,
⟨1854,0x1b50d91e9032ec0fd07a03241880c005802a411408003c81d80d405802080d803a019,13,0x165611d637f873c0e0b149e294c2a8057d2de05d58c381869⟩,
⟨2283,0xd91ebd358fa40cbb03f41d00e006c83241800b0054824411407903b01a80c005702080d803a019,18,0xa391118242a3b9473c0b7116d41cf8728155a2bec3a2c6778dba1a3633c86a09869⟩,
⟨3353,0xd91e9b01f00e006c83581920c0054826012208703c8104040019,7,0x39e02c386c32a545bc0c381869⟩,
⟨3775,0x3647a4006002c412207902080f0050020,7,0x39e035207d112705bc0c381869⟩,
⟨1854,0x1b23ce803e01c00d9064830013008703c81a80ae041,51,0x38e45b508eb0e7c3afc728155a2bec3a2c6778dba30b6615c68c8ee00c6411e8282060601fc11d85a9012b2d6061c0c348d1b19e4347c6a0884502043e08c2400de002e15f46a196261a22345853e94fb153e6164c2e0d200ad0151cc25152a⟩,
⟨2283,0x19d008c03e01c00d9064830013008703c81a80ae041,68,0x2304510c886907527244e7cab316482eec075478a97b12f603b809ef8fcc1c8638f4361903f1efe5bb098b0f8d133e11e828385870fa4195032d00fe08ec2d480958d1f1a8237044228f8200363dd806f00170afa2a7c2b4054730943a2c6dd8d1b2bec55686788d421a22589867913f70204610cc2b985b1b7a1cf868b152a⟩,
⟨1415,0xce803e01c00d9064830013008703c81a80ae041,55,0x3d5c5bb0eeb19a61a8411b844a05600ffc9f405871c8638f43618e8a2ddc5a80c3816ae2d5a5ac047598432ab457d0afb185719e23a2cc2d8d421b7636f439f05681a3634446790d1f06366164c2e0d201b8234587bb0102309015f42a3984a2c4c53ec54f952a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1854,0xd91e8fb3a00f407903681920c405d02c015209b048821c0f206a02c015c040019,44,0x1dc0443473e0e7e149e39e09cf95c51f5059200ef97db2eec3c54a0117b52f685ec4bd8104d217640fc9f58f8d133c268032d05040a0e03f807804761f04006c7bb00de002e15f47280e8b1a365ac0c381869⟩,
⟨1430,0x1b23d7a6b1c10007903881a80b0019,4,0xb2c3864522857d⟩,
⟨2283,0x7403681a00c906202e81600a9050026c122087,5,0x10502fb25ec878e8f76⟩,
⟨1415,0x67401f00e006c832418009804381e40d4057,82,0x2e8060606b019d873704e427244e7c5da80681bfc383c888823c1488293481f84ea13e0527c4d00e7e1c5a165864b95c518a439e09099212242a334c4758f9a0e6a1cf858003ff06ea0320bab170e2d603940c38155a2bec3a2cc348cef1b7436f4c2d9857164c2cac2c38a7d1a862a7ca7d962625c21704a950d1b1a2233c868f985930b834806a08d1602043e08c2400de002e15f42a3984a⟩,
⟨1854,0x36479d007c03801920c1054826010e07903501600ae041,32,0x211028ec4fc86f601fc4d287c68fb7293e26808fe865a05c458f05a9012b170e0c6cc2c985c1a403e087bb00de002e15f42a3984a27ea5ac0c381869⟩,
⟨2605,0xd91e7401d00c906082c015209104381e40d405802b8100040019,28,0x149e3bac73c0b11145a5ec87c689570cb4141007f00f008ec6164c2e0d201eec037800b857d27ea5ac0c3818692c4c53ec8fa8b2e⟩,
⟨3353,0x6c8f5e9ac712583a01c00c906082c015209104381e40d406002c015c042019,12,0x1cf0165851d8eeb0e523e006dd0f821eec15f49fa9869⟩,
⟨1854,0x6c8f3a00f8070036419209804381e40d4057,61,0xee514a0546873c0eeb16243ea0aad15f62bf62c44be517852eec4a40bd917b32f685ec4bd817f72fb83d249ef984330ae616c68c872a145a3e688fa83e407fe350c06414fb2c4c4b84597073e2d6061c0c348d111a3e6164c2e0d201a82345842280171eec61202be854730944fd42c38102⟩,
⟨2605,0xce804641f00e006c832413008703c81a80ae041,64,0x4002041580199028c0ffc6fe8fca2a0c3150aad15f42bec54b09481776306e5fdcbd891112a7641589f28e431c7a543c4ec0edf1c9e2d3c745175430e05ab8b5596b01a3e0c6cc2c985c1a403504c330dc11f04612006f05473094005c6de8e8b1b761cf868b0d1b13e0268081f949f2c782e1c2c38102⟩,
⟨2605,0x67401f00e006c832413008703c81a80ae041,38,0xbda01d91f985598ac08f791fda1bdc0bd00fe05c42d48516903f293e2680b1e0b8706366164c2e0d201a823e0800d8f76020403782a3984a002e161c6dd985730b636f439f0d16⟩,
⟨4042,0x1a6cce807002300c1054826010e07902c015c080020,22,0x5890fb7268c47d432d099f00e603c007f031b30b2617069000170afa151cc2513f50fc453ec5970845⟩,
⟨6259,0xce804641f00e006c832413009104381e40d4057,59,0x34347010ee41bf054685238b121dd63c9858a97761c865ec8bd897b0242a3f304758f9a23ea347c6a098661b823dd82be854730944b847c00f7f0fc453ec422985730b636f49fa85871f040408aad0cf11a8458985970a2d1a2233c8baa16ae1c9e3a28c3816b01a3636ec39f0d16⟩,
⟨6262,0xdeb6df369db21d63082439017807a03c41d00c906202e01600a904382000f205801c0050022008,17,0x2001022e9062a0a4e2afa382c8648dfd20cc594852a18661f043dd80a28017⟩,
⟨6262,0xdeb6df3643af2d6367404962090bc04401e80f207403241880b805802a412008704001e40d405801c0080028008,21,0x10c920cc334c7098047148e116872198762fb84f7c00b8f763086615cc2d98701c9e0ffcc24184a⟩,
⟨6263,0x1b4ed9083a41920a9,3,0x5930a0013ff⟩,
⟨6264,0x6f5b6f9b21118088436c0f407903c41d00dc06803241880c105d02dc1600a904382040f2036,19,0x4480a1893861dc859204c20ebe20cc3fc476f90c91eae61987c10f762fb8607c775903f⟩,
⟨6264,0x1bd6dbe6c8758d9d011804401e80f207883a01b80d906483101820ba054821c10207901b0080022008,30,0x93e065a03aa0e801e08c99044655fcab30cd330f040fc4cf801b2f625ef00408c54224e3bacbd80f491eec4fd47c107e2108a615cc2d8017⟩,
⟨6265,0x37adb7cd90e9b046017808003d01e40f107403701a00c906202e816008804381e40b0037,14,0xa0f145f28623b90b2409fc20cc3b7ca3810c91eae6198bee181f⟩,
⟨6264,0x6f5b6f9b21d6368fb3a017808803d01e40f107403701b20c906203041740a9050826c10e08103c8080022008,31,0x49dc0ea865a0f380e801d103c11932088cabf956619a661e4c3c008118a8449c6a08f820036005c9ef97b01e923dd83f1084530ae616c9fa8eeb⟩,
⟨4042,0x67401f00e006c832413008703c81a80ae020,70,0x8320c99219211a8669804708b4390cc3c0b151dd65f70bd9187627be3d24c3b82b007fe61cc7278e8a2ea85a80c3816ae2d5a5aacb580fca1a360c6cc2c985c1a4035046e08f763090037800b857d0a8e612897098431f001f88a7d884530ae616c6de8f821b764fd42c381022bec57d0aad0cf11a8458985970a2d1a2c344439f0cf2⟩,
⟨6259,0x1babdbf6c841fc0f004001e40d405802b813c07c038,12,0x1bf039187058ac21578294c6510d1d2ed45d587729870⟩,
⟨6262,0x6f5f69db21d7902000f207102c0134070005,7,0x4fc7010e0b1bf005145239756⟩,
⟨1415,0x33a00f8070036419209804381e40d4057,64,0x35038086fc0ac119443b90c3b01a61c9e390c74518732a342b7c5890eeb242a334c64c8c540e541ca44758fbf1f7c3e6839807351f9455687bf8f8019e21f886a114fb2c4c4b845970a2d30ae3a2cc2d8dbb1b7a1cf89fa85870afa151cc250d1b1a2233c868f8d4130cc370468b08451f04005c7bb0102⟩,
⟨1854,0x23010e87f039018c07e83e01e80f207883701b40c906202dc1600a904d824410e036,9,0x9671f503dfc9f58f8221783dd8c101402⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1854,0x1f00e006c83241800b004c024410e079035015c040019,53,0x59616d439e039f0d432ab457d0afb15f725205fd8bed98332eec5ed4bda17b12f6041346888d1f1ca03a2c6dd0d1b25c254a89f5899a01fc04087700b4f0a0811d853096b001bc005c595185930b83480bab18701a8261a46de985b30ae61442c38d16⟩,
⟨1854,0xf807003641920c004c024410e079035015c040019,29,0xb6a0aa039e030291ff23f824e039f184e02045bc0a9500f01a82005cb58187030d236f4c2d985730a234585308b2a30b261706900587⟩,
⟨2407,0x1b50d91ebd358e23007e83d01d00c405482000f20760350160070019,11,0x4e48b2b139f1bfc382c73c0a530b2c5d58c381869⟩,
⟨2605,0x1b7ed91ebd358e26612583d01e40c906202e81700b0054821c0f20760350160082019,25,0x15c52afe56c0a3911271dca39e05b88b6a1dd6259cc0e14022f6a5ec8bd8104d1f0439405308ee0169e5d58c381869⟩,
⟨1854,0x7c03801b20c9060026010e079035015c040019,52,0x1cf01a902020938145a5568afb063219de171c6a183ff0312347839f13eb0a0826684d0006901e011d807f0d1119e4613818d8d4102043a2c6dd0d1b2d605bc0c3818691b7a616cc2b98511a2c1704970952a14c22ca8c2c985c1a40161c06f0017⟩,
⟨1382,0x3e01c00d9064830013008703c81a80ae019,33,0x59616d439e090a88eb2ab433bc7cd0d4323f81c1838205660e6a1cf86888cf21a3e61386a081021b7a616cc2b98511a2c2ca8c2c985c1a40161c970952a⟩,
⟨1729,0x37579d107a03c81e20c90620300152098048821c10007902c015c040018,42,0x9c916561dc059209d309ed20cc3ea047510c92f0a5dd8bee17b42f625ec036106c10a2c3dd8b7216f02eac61c05308b2a0a8a612c2a20a7d0a184b842e091fc0a8654a8c27185930b83480a009215⟩,
⟨1729,0x1b23ce883c81e20d906a83241800a904c024410e079035015c040018,18,0x7700b7016881b04a008d4130d23a2c68d8b2a0a8654a8c27185930b83480afb155a⟩,
⟨1730,0x1a6e12585001300790388104040018,3,0x14605b50a61⟩,
⟨1854,0xdebeb233fd9d10d484001fe0fd07a03c81e20e806e03241740b00438104060011,24,0x1cdc0d10a3a886e0282517c432141d01025104629181c3066449cbda97b22f625ec0c2c985c1f04005cc2b9851⟩,
⟨1729,0xd91ec873a20f206c83541920c0054826010e079035015c040018,45,0x18342a0c4fecb25104029c242e07a4073e1dca2dc477585160892117c1ff86c127c839e071e86c21eec3a2c68d96f030e061a45308b2a0a8a612cc298a7d0a184b842e085432a546138c2c985c1a4057d8afa155a⟩,
⟨1382,0x1f00e006c832418009804381e40d4057,47,0x239047a0b4e16d439e090a8cd311d63e688fe06fa0e6a1b04aad0cef1a8614302a205430acc4b842e08b2a2a5434446790d1f309c6164c2e0d201a8237040810e8b1b74346cba4975630e061a46de985b30ae61442c38d16⟩,
⟨1377,0x7c03801b20c904c024410e079035015c040019,72,0x1bfc5704a9a0ee0148839f87758e7c1c5a165873c05611a865568afa15f62bee571494801df2fec5f6cc1997762f6a5ed0bd897b0209a3dfc7c003e31a22347c4228f82003639407458dba1a365d589fa80690636141c28204761a8215f406f103f13346164c2e0d2002042e1cb1e09a001fc5ac0c3818691b7a616cc2b98510b0e345800b8566⟩,
⟨1376,0x3e01c00d9064826010e079035015c040019,60,0x1dd616589a28e78292815804aa97b0217841347c013e2268c53e854f06581a860ffc35c0d1e0ac22e1c81f963c0a0e26684d0047600d203c007f0d11309c0c6cc2c985c1a4035047c10f7630a039407458dba1a365ac0c3818691b7a616cc2b98510b0e34589fa85660204037800b857d⟩,
⟨1377,0x3e01c00d9064826012208703c81a80ae019,42,0x770096713da27c04d006f62c782cb868c8d432ab457d8afb92902fec5008bda97b42f6041348fe8d111a3e35047280e8b1b74346cbab187030d236f4c2d985730a2161c68b13f50acc04082be8560⟩,
⟨1729,0x6c8f3740f207003241820a904c024010e0790350160082021,17,0x135e1f004f944fc09d513404c889a5163c0df01be437b0b8730963e089fa8735⟩,
⟨1376,0x1f00e006c832413008703c81a80ae019,39,0x39e02cb0a3b1dd62c44bd9104d1a864f8868f072e165c1b042b087350ac015f4688984e30b261706900d411ca03a2c6dd0d1b2d6061c0c348dbd30b6615cc2885871a2c4fd42b30102⟩,
⟨1377,0x6c8c2000fd06c83541920b004882000f207603901a8070037,10,0x71b9215149e294c4fc0d412eac61c0c3495f4⟩,
⟨1377,0x1b23ce887f01e40e807003641aa0c906082c012208703c81a80ae041,23,0x3b94a7c8b7116881584a84950f1dc02d3c4ea89f0134058f05c38a611a823a2c68d975630e061a4afb15f4⟩,
⟨1377,0x1f00e006c832413009104381e40d4057,61,0xabc19443474772951a15be39e05890eeb1f503c9858a854325c214a85970561192e3f44aad15f62bee4a40bfb17db30665dd8a0117b52f645ed0bd897b0209a3dfc7c011fd1a3e6138c2c985c1a403e087bb0e501d1636e868d976a30e061a46de985b30ae61442c38d1627ea15980810560⟩,
⟨1430,0xda86c8c2000fd06c83241820a9053022810007903b01a8070037,15,0x4e20b2b139f1bfc44447058ea627ca500452989f81a825d58c381869⟩,
⟨1430,0x3e01c00d9064826010e079035015c082020,66,0x8d083c128be023c8930cd32be857d8a391290306e607cbfb97b0222252b882b13e51dca39e071e891416e22da82cb150f1dc02d3c81f89d513e0527c4d0163c170e298468f8d411b8204087c100171ca03a2c6dd0d1b2d465d58c3818691b7a616cc2b98510b0e34582b303ff0ac215142b0184b309c6164c2e0d20⟩,
⟨1854,0x11087e838010007e83d01e20dc06d03041740b805b82c0114040,5,0x112c16425424a879833⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2282,0x1b50d9187001e80f107403701b40c906082e816e0b0054821c10007902c015c080038,24,0x277e597c8330ee51c2834747540a4814a63a88770073e207e3e08bab18702f625ed4c1617b0209a4fd451d9869⟩,
⟨2282,0xda86c8f3a21c007a03c41d00dc06d03241820ba054821c10007902c015c080038,22,0xa830dfe2a1e382c7700a5313da27c04cd08ea14765d58c38186930665ec482693e230b2617069013f5⟩,
⟨2605,0x364626612587201f40f407903c41d00c90620304152087,11,0x56bc88f15c52c94419083310c92b0a3e087bb13f5⟩,
⟨2282,0xda86c8f3a20f407903c41b80da06483101820a904c021c10007902c015c080018,36,0x1fda15084aa932229282c8489614e9145a40fc4cd09a0135623a8c28050c25c217047c00f822f625ef0c1614022f605f6cbda104d27c4150c597184e30b2617069013f5⟩,
⟨2884,0xd9182000f207103501600ae038,3,0x345c5228a4f⟩,
⟨3353,0x364607903901c40d4069,3,0x37b07010e19⟩,
⟨2282,0x1b23ce883e01e80f206e03681920c406082a413008704001e40d405802b8100030011,42,0x4720cd31ce643249df90661c28345c7540d241a3240fc4cd044e13f239e04750f762e925d58c3818690a184b842e097b528045ec0bed97b4209a4f882a18b2e309c6164c2e0d201ca03a2c68d93f5⟩,
⟨3639,0x6c8f4dd9d111087e83901b608003d01e40f107403701b40c90620304152098043810006c018,22,0x7f6854212aa4c88a4a0b21225840fc516899a1340614028612e10b823e009f10543165c61387c113f5⟩,
⟨4008,0x33a221d0fe04001fa0f407903c41b80c906082e816c0a904c021c0ae040,25,0x1d520cc46f89381643222650749a2950616425104a878d1f0036005c7bb0b2e1f004f88c2c985c1a403e089fa9787⟩,
⟨4042,0x34dd9d111407002000ff07a03041780ba05902a4128040,7,0x50749ce945824562c849fa93e2⟩,
⟨2605,0x1b23ce888a043a1fc0e403d01e40f106e03681920c406082d815209804a021c102057020008003000c,32,0x65a145407113221f942adc6b60ec529d63b807d40a2d291c527cc2580172d7a61c0c348f8027c4150c597184e30b261706900f8227ea60b0a010eeb⟩,
⟨1854,0x6c8f3a2230114088443a1c807a03c81e20dc06d03241880c1054826012808704081e40b00570200080030011,40,0xc6e0cb428a80e226442ae459094ae1dca27f0770073e145a38dc0408c52224e612c00b985730a25af4bab187030d23e009f10543165c6138c2c985c1a403e089fa97bc30585008c198eeb⟩,
⟨1430,0x1f00e006c832413008703c81a80ae020,61,0x148c295c3f28590950f1dca3b8073e8e7c1cf01cf877588ea2fb65ed4bd997b42f625ec0aad15f424a457d88268f8019de4f886a185431a3c2cb82cb0d1119e435047c10e501d1636e868d96b030e061a46de985b30ae61442c38d1627ea159808103ff0ac215142b0184b309c6164c2e0d20⟩,
⟨1376,0xf8070036419209804381e40d4057,47,0x3bac4750b152ab457d0afb17b219de41347c00d4327c434783970b2e0e6a1b042cb03ff0ac215142b013f50acc5ac072818701d1661a46dd0dbd30b6615cc2885871a363444679184b309c6164c2e0d201a8234580810f82⟩,
⟨1377,0x6c8c4961d9074032015209804382000f206a02c015c082019,23,0x3f2037d099a0436270459982b417bc1620c27031b30b261706900f822f6a5fdcb58187030d239e05a20a61⟩,
⟨1377,0x364624b0ec83c81900a904c021c10007903501600ae041,41,0x9209700ffc81b0f131f904fac4cd09c117bc614cc288a7d27c8612828605430a8a151c2b094151cf02d10c25984e30b261706900f82002e5fccbda97f70b824b84530987030d239407458d1b⟩,
⟨1382,0x4961d908c03c41d00c8054826010e05802b8104070019,19,0x3f204cd06fa09d4086c0718b3305682f782c4184e06366164c2e0d201f04005cbda97f7⟩,
⟨1377,0x1b2312587641e40d906402a413008703c81a80ae041,60,0x452020022482da0df40ffc85c0fc410c8444ca208cd330a657d0afb147214fa578c9f2184a0a1815102a185450a8e1598a0a8ee01dca39e05b80b7116d43bac2b08e8b1a36347cc25984e30b261706900d411f04005cbf917b52fee60ccbf9981d2fea17049708a612d465ac0c381869⟩,
⟨1377,0x364624b0ec83801b20c8054826010e07903501800ae041,12,0x166661445f0185730b636e82b096b030e061a46a08f82⟩,
⟨1377,0x1d907003641900c0054826010e07903501800ae041,23,0x1620a0a0e430d865bb8c3816ae2d60151c5998707309461445f0185730b636ec6de85611a8237047c1152a⟩,
⟨1377,0xec83801b20c806002a413008703c81a80c0057,46,0x83d0f47262c3e344cf0f6d0cb41cd427503fd07fe094012400e301905ac0c3818691b7a616c15a057d01bc2f78c2b8547309029d0c2514fc15402ca859585612a540c6cc2c985c1a4035047c100172f0c5ed4bbd17f7⟩,
⟨1382,0x6c8c1820b703c81a80b005702080dc032005,17,0x7891c1e13284a58a531a481b9437b00fe09d429844f816b02dc85d58c381869⟩,
⟨1415,0x43a1a807f83a017c0b805b82c0152087,5,0xf711fc242e081b103f⟩,
⟨1430,0x6c8c43a1a807003201820a904c021c0f206a03001600ae041,27,0x50546dd058727ca52b873c0ee5137e2700c2d8bde30ae6144c2505470acc5d58c38186930b8348000b93f51340527cb1e0b87⟩,
⟨1430,0x88443a1a807003201820a904c021c0f206a03001600ae041,38,0x772058716e244949f2941413c841187218e4f137e3a28baa18702d5c5ac007184ea0a8e6128c288be030ae616c6dd8dbd0b2c527c4d0163c170e298468d98661b823e0800b93f5⟩,
⟨1729,0xd91840418207903501600ae038,5,0xe78168828ec7759869⟩,
⟨1854,0x19d0112070023010006082a413008a02c0100070005,11,0x47d458a83ff2236612006414fb2c4c61289fa8b2e⟩,
⟨2282,0x6c8c4481c0064030415209804501e40d405802b8100032005,24,0xdd04f889b4899a0e6a13a812400e305682f78c28873e0d8215f406f031b30b2617069013f5165c5ac0c381869⟩,
⟨2605,0x36a1b23cff67472ec2210d403a01740b805802a410e049,10,0x1ff8f6d012412e078990361f04005cc381869⟩,
⟨1321,0x1bab0ec8304152098048821c0f206802c015c080018,22,0x6868eeb1dca2c54294853f2fe85f30bfb93f52eac61c02a213e20a862cb8c27185930b83480c250547⟩,
⟨1321,0x36461d9079030415209804381e40d405802b8124080018,39,0x2ec06f6019d032c118c06603ff0a5239e0a0a8e36145a39407458d1b002e5fccbda97f727ea5c04c3818690a8a612c9f1184a0a8e614c53e850c25c217042a18b2e309c6164c2e0d20⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1321,0x1b230ec83801900c1054826010e07903501800b0057,20,0x1b7414a4c2d8bde30ae6144c25054711d461706900f82002e5fd0be605962f6a5fdcbf997f2⟩,
⟨2282,0x33a022411088743801a80c803c41b40c1054824410e040,12,0x2bbc3c4c58a8f1f1eda47d49fa92e1223653ec5970f82⟩,
⟨2282,0x3643a6c112088443a1c00db06a03200f207883681820a904c021c0f206a02c015c092040,36,0x13e0291060489871bfa3dd47b89046209c431881b0e4f28283a28baa18702d5c5ac010d873011d4346c9fa911b29f62cb87c1057d0568151cc25185106366164c2e0d20⟩,
⟨2605,0x69b044221d0e006a032018c06d03041600a9048821c0b00570248100070019,27,0x38c275025f133e38d87bd8cd31e262c487930f1f1eda47d468d8d111f04005c9fa92e129f6614459702b406366164c2e0d20⟩,
⟨1321,0x7c03801b209804381e40d4057,56,0xac118c60c0e4f1c863a28b7f18702d5a5ac010d83ff0e6028b447502b40afa446c2a3984829f66128c288be030ae589cc2d8dbf1b7636f42948b2e0b2c1584be6177a2f6a5f04bc317f42fe65fc8bfb928f0ac0005c7c10d1b06366164c2e0d201a82370468b0102⟩,
⟨1376,0x3801b20c906002a410c07903501800ae019,62,0x372047c12ce12c477004cc099c2d3c27509f00f1a266885c10bd23f80fbc15802da04c06128a7d0a9e30905568afb1403308e33bcbd80ef51dee3bd86a18f06227e3c3c9708b2b2a543444679184e06366164c2e0d201a823c402be985b30ae3c447280e8b1b00346cb5816e42eac61c0c348d81⟩,
⟨1377,0x19a208c03c813005802b80e006e004,9,0xa130d6c1cac00c184730906164c2e0d20⟩,
⟨1377,0xf8070036419209803c81a80ae041,55,0xb349f2821b1cf01bd85b509671a865568afb15f72520500cbd817f71dea3bc477b1153309415847700b4f0acc27c0a4f89a02c782e1c6888d1f063635042be985b30ae3c447280e8b1b00346cb58175630e061a46c093f50ac014e0c2c985c1a4014a468b0102⟩,
⟨1376,0x7c03801b20c904c01e40d4057,40,0x4360ac039783ef16026128a7d0a9e3090500cc2397952f8e5ec077a8ef71de83c1889f8f0f25c22cb82b08560309c0c6c6a081021b0015f429c185930b83480b58187030d236042948d16⟩,
⟨1321,0x3e01c00d904c01e40d4057,22,0x395821b1dec0ad0bfb8bde251e1580b5818700afa61a429c0d811e2214a418d985930b834806a08d16⟩,
⟨1376,0x3801b20c906002600f2057,81,0x11822886445088693ff2eee59289d2098312ea262c9a39075168240fc9f58354217842ecaad15f6262c3e34281850712ca01a04290cef0cb411d823e021b14fa350c0958b6503140dd438394fb2c4c2caca950d1119e40c6c6a08a921cc821e44508e511ca439506138e611cb0037800b857d0a8e612873196b02e1c61c0c348dbd30b6615c7328d161eec3958294985930b834800810ec1⟩,
⟨1377,0x6eac1c00c906082a413007903581600ae041,30,0xa9f935e13bc4d287c009a00cb4543c8fe82e22c7804ac5b2818a170e0c6c7308e5801bc005c72b05473094398cc2c985c1a405ac0c3813f5⟩,
⟨1376,0x1c00d906482600f2057,63,0x8f0275006813400d5076408eb2b8a3e687df155a1f7e47d46778f7f07fe350c1f48375019053ecb1312e1165c15849fa85601a2233c868f984e1a82040854908791142394472a0c271cc23960c2400de002e39582be85473094398cc2c985c1a405ac0b87187030d236f4c2d98571cca14a468b0ec1⟩,
⟨1321,0xe006c82600f2057,49,0x107a262c0ff47e3163c1f1a3db44b289a00cb4103c398073509d4094010d977a2f6a5e1807182b42fee2f7894785602d6061c0c34857d1b7a03782a3985b002e6128c2b8e561cc6396073285290204345818d985930b834806a08ec1⟩,
⟨1376,0xd9184001c20c9054026010e07903501840b0057,35,0x374c19b94a100ba03789060f6e0cb41e7c10d854716a404ac358872830945ac073c07dd30e02d10410186906366164c2e0d201f04005ca950ec01bc629845970de2⟩,
⟨1377,0x67402300e106f03241600a8050026012208703c81840b0057,22,0xbcf17811f183e247c6865a0f3e04ac17386b106366164c2e0d201f04005c597152a1bc41ca02a3984a⟩,
⟨1430,0x23110e84782000f107083041700b0050024411008702f008003e016,9,0xadf07064d781e08f26210e5f30bbd1786⟩,
⟨2282,0x1a6e10e87f03e010007e83c81e20ef07403701920bc05d02a0122028,5,0x145d0fac590c9011506⟩,
⟨2282,0xdeb6ea7591a9bcd108c043a17c08e04001e40f107783a01b80c906082e81600a8048821c1000790360184082028,16,0x16b8319c7510edf11d44c8830e812818a4449cc2c985c1f04005cc0f9837⟩,
⟨2282,0xdeb6a6f3a021d0be047823810007903c41d00e106e036c1a00c905802a014009104381e40c205701b00a0040019,33,0x98b1f2a3e488441491294a53c04750e6e28e051bcc0f859609ce19e832997bc2f3c2cb87600de330943db8746185b1a3652843cf985930b83480a950de2⟩,
⟨2407,0x10e04001e20e807083501a00c90580280122087,13,0x1552231a55788648f9828de3e1c843981a2fae5f34bc08f6e⟩,
⟨1377,0x67402000e106f03701a80d006482c01500a004c024410e07903501840b0057,42,0x26d8a2809d423a84b38e4f1cec617c713167f2bd26178c2d98571c6c5d50baf16b82d7c5b78c38011a1684203cb5796ae2d565aa8b5805611a3e3b0400b8ec01bc629845970de20ac01ca02a3984a⟩,
⟨2282,0x1bd6dd4ed3b64217808003c41d00dc068030416008003c81d80b0041,8,0x1bfa5180a878e0b1dbe294c5a78a61⟩,
⟨1377,0x33a010007083781b80d406803241600a8050026010e07903501840b0057,48,0x20864ee83cf981a13e051c0b2f90661dc8384c68e8d171d5023a87278e7630be3898c2d98571c6c5d50c38011a1684203cb5716b008ea2d481ff91d70ac26164c2e0d201d823e0800b8b2e2a543b006f18de20ac061202a3984a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2605,0xd9167402300e106f03501620a8050026012208703c81840b0057,42,0x9e7898b2c006088bdf102d2f4057a44b80f8c30b63e34a4898570a0e19683e807df0f3e11d809582e70d62347c18d985930b834807608f8214c21ca006f05473094005c5c00b7f16fc54a85970de2⟩,
⟨2605,0xd9167401c20de06a02c41500a004c024410e07903501840b0057,19,0x39d8713185b30ae61c008d0b422d6028b49060ec1002e2cb8a950ec01bc637882a3984a⟩,
⟨2619,0xda76c873a021d10283781b60be05d82e016e0a004382000f206903081600ae04101b0080032008,17,0xdf8177a382c26f824b09ce19e8754065a130040bcbde179e1d82037800b9491⟩,
⟨3639,0x6f5b753b210fe05e02000dc06d82f017608003c81d80b00410100064028008,7,0x5424a7b0ea61dbe092c5a78ec1⟩,
⟨2619,0xdeb6ea769db21ce808142f010007883781b80db06482f81780bb05c02a014008704001e40d206102c015c0820360140080032008,21,0x105f2cbe4198bdf8ee41c26260068e8d171d5038dcc190a3b29221e7cc2c985c1a40037800b8e36⟩,
⟨1377,0x19d008003841bc0dc06a03401920a8050026010e07903501840b0057,53,0x4db145013a851d87d6286851407278e7630be3898af4985b30ae5d50b6f187002342d0840796af2d5c5aa8b5802b008ea2d481ff91d7145a2df85bf8b800ac2151cc2407283094347c18d985930b834807608f82002e54a87600de314c22cb86f10560⟩,
⟨2605,0x4600c205802b8104052019,6,0x173856506366164c2e0d20⟩,
⟨2619,0x37579d110e84001e40f106e03401920c105d02dc1600a8050024410e08003c81840b0057020808003e017,32,0xbdc0e1456688f7078219d03320f151dca590c79294602a1e3a9855b0ee014a62d3c282050730b261706900a611edc5b10b7817562ed461c0acb867a⟩,
⟨3877,0x10e87203880f207403901a80d00660324110087,4,0x21924198aa91643⟩,
⟨2619,0x37579d110e84001e40f107083701a80d006482e816e0b0054028013009104381e40c205802b808003e018,41,0xb5c1d443b8063413321e4a4c8828a81281cdc3148a379127306e607cbee17d20b2c28ecc25984e30b261706900f82002e2cb87600de330ae61447b716bd2d885d8cc3814a12a543788acb867a⟩,
⟨2619,0x1babce888742000f207883841b80db06a03401920b0054028013009104381e40c205802b80d8040018,22,0x4c58f951f244220a4894a529e028ec32c0fb62f785e78c2705471edc52844cd185930b83480a950de2⟩,
⟨3968,0x6d4364217807883a419208003c81600ae038,8,0x1be8382c68b8a4e1a485654ac98e36⟩,
⟨2035,0x6f5c16c08003c81600ae04101f00dc052020,8,0xfe61a58b780ab614a627c05309756⟩,
⟨2619,0xdd5ed433a210007903c41c20dc06d83501a00c905802a0140098048821c0f206102c015c040018,31,0x3e3484286581dca19b04dd87f31dc027b45140a3b12ce3e00c270ec01bc629845970de20fba6164c2e0d2030bc616cc2b98510a8e3db8bab1870⟩,
⟨2619,0xdd5e7442000e106e03501a00c905802a0140098048821c0f206a03081600ae020,45,0x1cb2d981df06f386960292345c7058ab60ff634905a189f2104220d451d8d111d82006c00b8ec01bc62984af48d1f1ca03a2cb3f985b30ae614468d8a2d101e15803ee985930b834805970de22dae5bc0bab1870⟩,
⟨3994,0x69bb3a20e106f03701b60c905802801300910438184042018,21,0x11752682457881597992f3c5e08bc08f8926443e3428786ee0dde1974316184b309c2cb8a950de2⟩,
⟨4008,0x6df34dd9d10db04001e20e807083401920c105f02f01740b0050024410e036,18,0xb269431303a5980a0e97ca12e23e3c9ae935e21106178c2d985730a23db8a50899a⟩,
⟨4042,0xd37674425012608e04001e20e807083401600ad054026012208703c81bc0d004101b008003e018,19,0x14547d903292f0c23dc030805d303e05340261470039c39ccc25984e0036005c53087dd⟩,
⟨4042,0x1bd6ce885f825012608e04001e20e807083401820bf05d02c0150098048821c10007903401780ae04101b008003e018,17,0xacb1a3a3f28a0e8ee428a452b856f8e8c30b6615cc288d1b13346164c2e0d20⟩,
⟨6259,0x6ea734817906082f413008003c81840700360120080030005,15,0x17a824104950c7e3a8828a80e21dbe4c88a878ab92eac5ae0baf1751⟩,
⟨4008,0x1bd6dbe674436c17e094049823810007883a01c20d006483041780ba05802a0140098048821c10007903401780ae04101b008003e018,5,0xfa81f946164c2e0d20⟩,
⟨4008,0x1b7cce886d833c17908003c41d00e106d83401920b0054028013009104381e40d006102b80d8040018,42,0x4c58f951f244220a4894a51f5061cc33d06581f6c52844cd184b309c54a87600de314c22cb86f101400fba6164c2e0d20002e3a30c2d985730a2346c2a38f6e2eac5b2cbb217502d705d44b6a1753⟩,
⟨4042,0x35919d108e04001e40f107403841bc0db06a03401920ba0580280130091043818403c018,32,0x20564d04287943102503c946291127303c5f64be717862f0a5e0cbc10f891f1a1960c27185930b83e0800b8b2e2a543788c2b98510a8e3db8bcf0967⟩,
⟨1711,0x33462150cb04d823c0d005b02c0140098048822010e07603081600ae04101c00dc04001f,18,0xea0bc00f1a138826706af24e013c0336067a0d04347cc27185930b8348000d8017⟩,
⟨1711,0x1baace884001e20e106f03501a00c905802a0140098048821c0f206a03081600ae020,48,0x205e4d207e506580d5e28a04f80fa82d705af8b6f17542ea25d40bc397bc2f3c29644b3882e2b363a10688984e2a543b006f18a6130bc57a468f967f0a8e28b440785600fba6164c2e0d20165c37887b70e4f30be616cc2b9851⟩,
⟨1711,0x2000e106f03701a80d006482c01500a004c024410e07903501840b0057,47,0x3214ad28c9718a4327862e88c1039c0524ba316d42d965d4cba8012c14b21fec41a8e760d5e393cc2f8a3b1f34346c6888ec10036005c7600de314c257a4c2d985730a2347c516880f0ac01f742b0985930b834805970de2⟩,
⟨2619,0x1babd4d84001e40f107403701a00c905e02c010e08003c81a80cc06403081600ae04101800bc04e011,27,0x4ee0ae10ea820cc325c6290a531bca11a42338ab628c0023c34b069b075e1df068d8d20002e298421496a32de05d58c38078d⟩,
⟨2619,0x37579d113304001e40dc06803241820b004c021c10007903501840b005702080a4030011,42,0xda80800cd81dbc3f9868d1450072c51d96d02d3637ac6f508351c6c09ec14a826e01725bc0b6b96a3012661c068d984b309c3b0400d8a610280005cc2d985730a210a4158831b30b26170690043a⟩,
⟨3205,0x1b4ed916b1c10007903401840b403801800a4022005,4,0x2dac5d5405e0a59⟩,
⟨1711,0x10007083781b80d406803241600a8050026010e07903501840b0057,35,0x2050415882d10783214727985f147610e81ff86af1a22307000b952a1d80378c530967f30b6615cc288545145a203c2b007dd0ac22cb86f1184b309c6164c2e0d20⟩,
⟨2619,0x375610006f03701b60be05e02ec10007903401600ae041,16,0x306660e4a84951829ec3a987728ea81dc029386868d24145c5d58c380a61⟩,
⟨3994,0x1bd6dd56ea769dac8ce885c024c11c08003e01c20de06d83401920bb050026012208704001c40d006102c00c0052027010006002800c,34,0x1978edf0a2a53d484118332f0c5fa4bf691a91f224190ad28c9718a4327862f0e6e118223a00e7012c30966138c2c985c0036005cc210b2e1bc4615cc288f6e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3994,0xd9167442000e106f03701b60d006482c4140098048821c0f206a03081600ae029,56,0x10ec0c0c6fc077d0f142370460870e1f34018402e814904f85d18b6a16b82d965d54ba997512ea05d5852c8e4f1cec617c51d8835153848309048d1106366164c2e0d201d823b006f18a610280005cc2f0e8c30b6615cc288d1b145a203c49c0b8016fe2cb8a950de2⟩,
⟨4008,0x37579d109303701b60be05e02ec14009a04c01a80c205702080e006c0300148060022005,30,0xbce115e25b00df428a94f60444023434d83af0ef852440e5899a1a36612cc27001b08525a8c137027b2dae61c0158831b30b261706900140⟩,
⟨2035,0x37579d113309281b80db058828013007903501840b00570148060022005,48,0x36a0200336076f0fe610785140fa801282a70b68169b28f037ac6f5083504f60a5413700b92de05b5cb5e96a330e0346c760801b1d8029840a0185b30ae61442a2984b309c24e05c00b7f2a5410a459702b106366164c2e0d20⟩,
⟨1376,0xd906482a013008703c81a80c2057,44,0x102820ac416883c190a393cc2f87f307fe3e6849c06af0a8a28b4af4985b101e615c3ee98510ac215805308ec0165c37546f18dde1bb837746f10d111a3e612cc27185930b834806a08c1c2b0c56002948017⟩,
⟨1377,0x6c8f3a010107082600f206a02c015c082005,18,0x770047a01fc58f854f87071cf054a85a206c11dd615f406f054730945ac0c381869⟩,
⟨1711,0x3647ac7cd108a043a1fc0f804001b80d906482c01500a004f82600f206a030015c082005,54,0x4ca079f27902b7c07f14e128982b08381150928e0383c76d8ee01c6c294c5a785a91080292868e8b71292c59f4b3d96612cb03b94ac50d4b269e57bc9ab93541ae836c8688985930b834806a095862b0014a42be85472d605d58bb5187030d25ef0c0a9806⟩,
⟨2035,0x37af9d00cf03841ba0d9047021c0c004101c007803200a,10,0xa4f8f8c1b8454a830302e32c2235b46a0865a⟩,
⟨1711,0x1b23ce803641920b0054026012208703c81a80ae041,44,0x10801f7c5250b712cc25960c2b8ee52b14616c9ab93540d5e36c83f98561300c6078c19979e2f085e14bc117811f123e3432d012b2d6061c0c34831b30b261706900d412b00005c2b011f80a5215f42a3984a⟩,
⟨2754,0x674033c0db048821c0c001e,4,0x293e37083299626⟩,
⟨2754,0x6c8b3a011806f03641920b0054026012208703c81800ae041,23,0x3e304cf856d021c04bc3ef985730b636d8561179e2f023e247c6865a0256350400b91f80a5215f42a3984a⟩,
⟨3994,0x19d008083641920b0054026012208703c81a80ae041,18,0x52896262cfe36d8c2d985702342b08b098eeb1a8214a400b85600afa151cc2506af⟩,
⟨2754,0x6c8b3a011806d83641920b0054026012208703c81800ae041,9,0x135402f42b086a08529002e26806e11626⟩,
⟨1711,0x1ac7ce803641920b0054026012208703c81a80ae041,37,0x1361295c3b905b888ea2b3639d8b0f09d81dbe393c5a7985f2ea861c0b5716b0158427c0a4f89a01b683708a9516262cfe36d8746185e1a363504ac0056023f014a43578f9a⟩,
⟨2754,0x33a011804c01800b005702080e0052005,7,0x370838389a0025e04382a3984a⟩,
⟨1711,0xce803641920b0054026012208703c81a80ae041,24,0x52a09fc3fe16d402345ab456102b302801f7cc2b985b0d5e346c18d985930b834806a080170ac015f42a3984a⟩,
⟨3994,0x1b2308082a00f206a02c015c080038,9,0x18520fbc2cac41006c11dd66164c2e0d20⟩,
⟨1962,0x34dc24b0e004001820b70540244080028,2,0xa5087aa⟩,
⟨1379,0x6f5f6479d00e003501a00c905802a014009104381e40d405802b8100050019,42,0xae28fd12b5e5548a1f07d728b251bca380e781c5a38d82b184dd01fc13a83cf949f0f542b7c58b8b2b30a41f78c2c985c1a40005cbe917dc303e5960b3e95e81e523db8b130b2e1a3e5ac07cd057d⟩,
⟨1379,0xd63e7401b20c905802a013009104381e40d4057,58,0x73c07ff2b7a56f8c390ee02f2456bc75117812b8a29341fc90640a08268040f806d00d6043841a05631f345d58b6b96b030e0617c6db0d1b06366164c2e0d201a82005c2b004740afa151cc2511e825c253ecc1b967d2d0c57a079491f81edc5600b130b2e0d5e56182948d1f⟩,
⟨2079,0x1e60f003c81a80d2029,5,0xdf71c8e20ac416883c⟩,
⟨4008,0x1ba9d1f04041e60e106081e40d405802b80a4032005,20,0xda5b5040017531c8c3434c378ee4147c044440f95392a6c3bac18d985930b834802be9685⟩,
⟨4042,0xd36674049611806082fc0b005701c00a4032005,10,0x9a3065a133e00fc08702b306366164c2e0d20⟩,
⟨6262,0x1a6cce807002000fa07082c0140088043810006c010,10,0xbc99782161e0fe44cf89a02c4c2c98a7d8b2e⟩,
⟨1379,0x67401b20c905802a013009104381e40d4057,52,0x105629106fb828513e061d8728186f2ea85b50c3816ae2d5a5ac07e50b171f500acc0a00b2630861f7cc2b985b0ac659f4c3315e82bd647a079494fb2c4c4b8459706af0afa151c8fc184a1a3e0c6cc2c985c1a403504ac315800a52005c23a0f6e⟩,
⟨1711,0x19d1125836c15009804001e40d405802b8104032005,20,0x1056043013f813111ee1c1854e8d1b309c3b040a0185b30ae6144159831b0fba6164c2e0d20⟩,
⟨1711,0x19d1080836c15009803c81a80c005802b8104032005,17,0x10e134029486e106af1d822038b3f88201dd61f74c2c985c1a40616cc2b9851⟩,
⟨1711,0x1af5ce884041c20a804c01e40d406002c015c082005,43,0x124c3c18061029209f075116d41dbe5d54ba997560ff62acc4f9080413e020d44d015362a703708a9505440d5e59fc6a508201dd63444c270ec1101c05003ee985930b83480c2f0e8c30b6615cc288d1b⟩,
⟨274,0x1b2303c81a80b005702080a4032005,14,0x17096b00db861c0020811230d2346c06f02b306366164c2e0d20⟩,
⟨4008,0x67444960db05402600f206a02b8104010005,15,0x5b5014a96ad04fe04c447b8706153a346cc2701400fba6164c2e0d20⟩,
⟨6262,0xd7ae74415009803c81a80c005802b8104032005,31,0x393c141082e30be3a10baa16d430e00a2cb5716ad2d6004384d00dc21f50352808902b31a220c6c40701400fba6164c2e0d2030bc616cc2b9851⟩,
⟨6264,0xd9183fc1fa0f206d03501a00c905801c00d4057,6,0xa388e392bcc346c68f8e78⟩,
⟨6265,0x3c20da06802e81600a004d8244110087,4,0x1e3e5e18c019808⟩,
⟨6266,0xdd5e6e84cc24b08003fc1e60f1070837c160098048821c0f8018,12,0x2f0c3ec0c1b95af1db657142a115ce26ae59f41e80474⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6266,0x1babd3767444961e008003fc1e60f107083401920b0053026012208703e018006c018,21,0x1d420c83fb47c695c50a8456bc99995be1b6461e84cd09a00036005c7b70ee02cfa0f40c270474⟩,
⟨6266,0x1babce8892c2000ff07983c41c20da06803241600a804c024410e07c03c81a80d006002c015c082018,29,0xdf014881ce84f8187a30f21e340a498710a862e1c1e812e1309c11d07b7080e02801f74c2c985c1a40005cc2d985730a25b5cbab1870⟩,
⟨6264,0x6d03641920b0054026012208703c81a80ae041,44,0x1be0291039d09f0134024506e1152a30f461e07700ee51cf05d58b6b8b7016e22da8c380834104061a46db0d1b2b0020380a007dd30b2617069006af30ec57b0c2d985730a2347cac305290ac6158000b8d41⟩,
⟨6266,0xd9184001e40d006483041700b705802800f206a02c015c082029,12,0x295c4d847700ee51c7239e05b80b7116d42080c348d1b⟩,
⟨6267,0x10e83c41dc0e807383841920c606082f01700b70580298140037,3,0x289c9dd135d⟩,
⟨6268,0x6eaf58f9a308003841b60d406803241820b805b82c012208704001e40d405802b810406e029,34,0x565867b1dca597c739987b0cd8196082190661f6c590cbcf146012ce20d471b09ec1a366138c2c985c1a403b04b1111f42ed45878a878ee0169e5d58c3809f0⟩,
⟨6268,0x6eaf58f9a308003841b60d406803241820b805b82c012208703c81a80c005802b810406e029,16,0x300e5f2c6d9135b2c403b945b8987c2a1e58787700b4f2eac61c08fa09f0⟩,
⟨6266,0x6eab3a226708003c41c20db06a03401920b805802a013009104382000f206a02c015c082018,56,0x30f6598083309051c264c883ba078d0a2a13282e601be09e019607db09482f3c240836e88f70fce259c0aa159b1d08612c760801b002e11d0407054713e061e8a4f91f42a541510c2716222dbc5af8b4b9750101626803ee985930b83480c2f0e4f30be616cc2b9851⟩,
⟨6266,0x37559d113384001c20db06a03401920b805802a013009104382000f206a02c015c082018,38,0x2478e0b0f0601846fc06e3029209f039d812c0ff6201041a987a2da85d4cba8880b1a363b0440701400fba005cc2f16222a541510c27185930b834804d00e4f30be616cc2b9851⟩,
⟨6267,0x1b4ed9085e00f2076034016007c03701800a4048016,10,0xb6f04ca2da21dd039e0df812a62910526880e⟩,
⟨6264,0x3641920b0054026012208703c81a80ae041,57,0x14ae26c23b905bb175630f613c032c0fb62f3c259cacd882e16ea2b5448a0b7116d461e8727985f30f827c0a4f89a023e836d06e1152a0a885888c3c054730ec1abcc270d411d8256002b001400fba6164c2e0d20002e61787460d1b2bd8616cc2b98510ac6347cac30529⟩,
⟨6266,0x33a212808c03841b40c9058028013609104081a00b005701c00a4032005,9,0x11e8234e1b7803682e706366164c2e0d20⟩,
⟨6268,0x33a20da06c83241600a804c02440f206a030015c080005,40,0x1006383c4a98a4d13e02b7c4cd0b1714e247a0286054330f45d58b7216d72d6061c041a08201f3461a46db0d1b309c350440707dd30b6615cc2885c125c22cb88fa0b2a30b261706900529⟩,
⟨6269,0xce884041c20c103c81a80b005701d00a4032005,16,0xff239d80860a3e106a54d87758d1b30b261706900ec1101c616cc2b9851⟩,
⟨1379,0x1b20c905802a013009104381e40d4057,39,0x45e0a0e95af293e3e3cae28a711f0e3e2479417cc2f0c60206d9187d260e4c189850a9d29f01510c3e11f425c22ca859718780fba158c7b7184e30b261706900d412b0014a400b8560⟩,
⟨6264,0x34d811905401e40e406a0208044010005,7,0xa5413f814008b81f7cb6a16ad⟩,
⟨6264,0x1ba9ce804641c20d906482c015007903501800ae04101c0044010005,43,0x60eca8c9471295c588ca61965f1dc859305b8946011d4543cb0f159b1dbe39d85a789d813e0527c4d00a521b8454a8b130e4f2cfe36d8c2f985b30ae61e068d8d411d82560023a97542d5c61a4c3816b0⟩,
⟨6264,0x33a00d906482c015009804381e40d4057,34,0x34280f50878615cc2d8db60fb45898597187830d261c0b580069056015f41ff854730901cc0c250d1f06366164c2e0d201a823b04ac30529002e15808eb8563⟩,
⟨6268,0xd9181e40e406a01800a4022005,5,0x16d7017861c041a1869⟩,
⟨6270,0xcdd04001c20db06082e016e0b004c0240082021,7,0x4b48973134626a81be037c984b⟩,
⟨6271,0x5e028008003c81d80b004101f00e0060020,3,0x2ad834b0a53⟩,
⟨6272,0xdd5eb1c2000e106d834016e0b004c01e40d405802b810406e0290100060022005,45,0x183b2a2e597ca3894ae2c40588c7728b7130fe3794a30150f012a3b8041a8e360f0a2d3c13d8295043809b8bab16f02dae5af4c38184b1d8220380a002b1063659fcc3e043a1a3654a82a2184e30b2617069009f0⟩,
⟨6273,0x1baace8899c10007903501600ae04101800a4040005,12,0x25820bc0aa0d1b1d8261784d00e4f30be616cc2b9851⟩,
⟨6272,0x19d106c83241600a804c02400f206a030015c082005,57,0xdfd28c02910a8780952ea65ae05bb16d42da40a0c05e159b105c2dd45b518811c9e617cc40187e13e0527c4d00db41b8454a82a20db630f810e815883ff0a8a1abcc3b0d1b0636612cc270d411d82560040701400fba6164c2e0d2030bc57b0c2d985730a2347cac30529⟩,
⟨6274,0x6eaf3a210007083681b20c906082e814c09b04081e40d005701880a4032005,29,0xedb25c43a889a318332b145e48526926129425f20be385040a0e26688d3806b021c347c18d985930b834806a09586101c5ac0bab1870⟩,
⟨6274,0x19d106d03641920a804c02400f206a030015c080005,35,0x578286054531041e34026027c02d05b5cb581870106820807cd18691b6c346c6a08529101c0500c2d985730a22bec2e092e100cc2cb83ee984b309c6164c2e0d20⟩,
⟨1379,0xd906482c015009804381e40d4057,38,0x40a00f3052a01b408696d430e010e4b5696b007fe1cb468f0a9d2c484cc42a2188200cc2cb8c40185b30ae1f74c2898780ac60c6cc25984e30b261706900d411d82307000b8560⟩,
⟨3775,0x6c8f4dd9d012582c413009103c810405001e,8,0x1d7e18c853e8606170e2a7c38394fb⟩,
⟨1382,0xd91e74016209804881e40d406002c015c082005,16,0xacc527c4d00dc22a543afc09596b030e00448c34985930b834802a3984a⟩,
⟨6264,0x674013007903501800b005702080c0052005,15,0x5b5014a96ad04fe2b0815981401a360c6cc2c985c1a4015f42a3984a⟩,
⟨6272,0x19d008c04001c20db06802f816e098048821c0f206002c015c082037,12,0x265e363c3810fed26a83e3407f017a002e151cc2511f8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1382,0x67401b20c9054026012208703c81a80ae041,34,0x4ea0e7616ea61c0b5818801b6c527c4d0120c170052246e1152a0fb4159868d8d1f30b261706900ec12b0c5600294985b30ae1f7cc3c09380ac6158000b8d41⟩,
⟨6272,0x1ba9ce8099c1b60be05e02ec14008702080fc032011,7,0x40b432d009d0cd8005c4d0149f⟩,
⟨1382,0x33a00d906482a013008703c81a80ae041,71,0x4bf4a80183825b26010c0198081b6458807720b7130fe6200a7b14910fac5878a1a14501dbe39d85a789d813e0527c4d00b7f17002de4a448dc22a54393cb3f8db60fb4617cc3497542ddc61c0b5716b016a40ffc39805661d186178c2d98570fbe61e068d8d1f30b261706900d412b0c56002948f82002e158049c0563309015f42a3984a⟩,
⟨6272,0x69bb3a00b10540100050010,5,0xb2b30a40f903ef0b2e⟩,
⟨6275,0x19d006c83241620a804881e40d406002b8100032005,18,0x593120a30ae616c6db00410566620023a0d1b06366164c2e0d2012705898a7d8b2e⟩,
⟨1382,0x19d006c832415009804381e40d4057,27,0x1a1407987da30d261c0b5800730e60620c59705660afa151cc250d1f06366164c2e0d201a823b04ac30529002e158049c0563⟩,
⟨6275,0x33a224b06c832416209804881e40d406002b8104052018,15,0x2da873c0820241636d82a18544309c6164c2e0d201a82616cc2b9851⟩,
⟨6276,0xd9183c00f206a02c015c082029,3,0x2da873c0820⟩,
⟨6277,0x6f5f645ac707801e40ec06a03401680b004101b80c0052024,11,0x39086fc0b6a148827c839e17562dae2038c2f167f⟩,
⟨6273,0x33a20d906482c413009103c81a80c005702080a4030005,42,0x2478e0b0f0637e003081490e780870b6a06e32ea65d44c4089ec1c9e2dd4c2f9870310a62104f80835134048306e1152a3106346c688831b30b261706900d411d8224e0407014030bc616cc2b9851⟩,
⟨6275,0x37579d108003841b60b7058826012008703c81a80b005702080dc052018,47,0x1be404a103325b260c8c1b94f51cdc5244a7b0344010021b8a3c0ee010ac20d45a78272042e5d58b6b96bd30e0346cc2b0ec11270050000b985b30ae614415883ff0a8a612c18d8b8016fe54a82a2184e30b2617069009f0⟩,
⟨340,0x1baad63899c10007903501600ae04101800a4022005,12,0x2dac5d54060082f1016055068d8ec130bc2680727985f⟩,
⟨340,0xd906482a013008703c81a80ae041,62,0x278065830f640b4ba98ee42da80a0c05e1478105c2b545ba8b7116d40550727985f310627c0a4f89a016fe2e005bc8dc22a5415106db187c05620ffcc4085450a8e1abcc3b031b309661386a08ec10ac024e02b181400fba6164c2e0d20002e61787460d1b2bd8616cc2b98510acc347cac30529⟩,
⟨65,0x1ac712583641920bb04c01e40d406002b80c0052005,11,0x1041598db60a8653e068d984e06366164c2e0d20⟩,
⟨65,0x6c832415009804381e40d4057,31,0x5ab8b6a8d1e04f80198c410835241251e00208b2a165c0550c2d8140101c615c3ee98510acc24e02b185601a36612cc27185930b834807608017⟩,
⟨340,0x358f9d006d03641920b004c024410e07903501840ae041,39,0x60cc76d9782169e46647c68fb40a08141c32d158a08ec04a84b397562d6039e0c380b4430d257a468f95862b0015f48fc0de21bba3778294847e0e5003782a3984a002e2d7c0208d41⟩,
⟨340,0x1ac7ce803641920b004c024410e07903501840ae041,40,0x15be4d781c18f262d7c5dd8b5517b12f60139c095867a217019687ca8f8d07823dfc88a8f792c44055023f0d412b003e087bb00de0a8e612800b91f81bbc1ca05af93f52a5437882948041⟩,
⟨1376,0xdebe9b33a010007082c0152098048822010e07903081600ae041,17,0xfb71ba619684cf812a0abc5ac000b857d0a8e61288fc072816be4fd4a950de2⟩,
⟨1379,0x19d008003841b40d406482dc1600a904c024410e07903501840ae041,27,0x3e487c48fe42f0a5ef0af417b42f60444485c0e36168404ac32d0dd31f6e40fc68f8f82002e3dd8c2511f81bc64fd4a950de2⟩,
⟨1376,0x34d99d008003841b40d406482c0152098048821c0f206a03081600ae041,34,0x6fb84d71d14382c4a98e4f13d0136cbaa16de16845abcb5716aa09d403f44cf85632bd6346c6888cf21a3e005c2be854730941ca05af8e5030de61c02b00f76⟩,
⟨340,0xce803641920b004c024410e07903501840ae041,35,0xe0cb5f0adf2d544d78273812b0cf4512832d0f8f1f1a0f0488a8f792c441580c2b985b02a84fd4a9507281bbc37886a095862b003e0800b80410a8e61288fc0529⟩,
⟨1376,0x1ac7ce803681b20c9058026012208703c81a80ae041,50,0xa26103e28e03f1071b05a914942dc4772934f26ae36c83f99806303c4468bd9158a302a5e78bc217852f065e047c68fb40cb404acb5818700ac261a46db0d4b1a220c6cc2c985c1a403504ac00f82002e01042be8547309447e02948154⟩,
⟨1376,0xd63e7401b20c9058026012208703c81a80ae041,36,0x70619ecb5f0ee40cd85aa8b58065a01fc4d6c7db84ea1f1a1bdc1e09115293e26807bc8db41b8454a8b1316220ac03a3068d95801f04005c0208547309447e02948154⟩,
⟨1377,0xd9183c00f206a02c015c082038,3,0x2d105b50e78⟩,
⟨1149,0x34d9a3e07982c010007903501a00b00570208080032005,7,0x273407f055d30e011f468d80de⟩,
⟨1149,0x19d012583681b20c9058026012208703c81a80ae041,55,0x36c83f9935702564b88b580edb1dca61c0c378e3d16e02dc45b50eeb08fa5e48bcf17811c6c3e247a48f8e2f6457a0c1b8f1d30f2610c794870729f64b8418d985930b834806a09580002e3dd82be8547309447e00aa13f730ae616c2b000412bd656182948d1f⟩,
⟨1379,0xdebe7401c20da06803241820b805b82c0152098048821c10007902c015c082037,17,0x12622f023de49a30fed1f681bdc0bd055e2d603e0800b857d0a8e61288fc103f⟩,
⟨1382,0x67402300e106d03401920c105c02dc1600a904c024410e07902c015c082037,15,0x4988bc08f79268c3fb47da06f702f403f87c100170a8e61288fc103f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1379,0x1ba9d3667401c20da06803241820b705802a413009104382000f206a02c015c082037,31,0x1f34be50adf2f6654e006a90b81dbe2ad871b09e913d027342b18d1b1a2233c84228f760afa037800b84ea0a8e612881f8fb723f05abc2b313f7⟩,
⟨1149,0xce803681b20c9058026012208703c81a80ae041,35,0x5ec82c397c92f8e38f4a57135b30de3b90c380b7116d45ac02b185661f6e527c4d00dc22a5411f4c3315eb1a3e3504ac3158023f014a40aa13f730ae616c2b00041⟩,
⟨340,0x67401b20c9058026012208703c81a80ae041,31,0x5af81c316aa0cd80f0464c817a0cb41c0c4d00f891e503ed06e10f7f2c4c588823e93f730ae616c2b0015423f03504ac005291f04005c7bb0041⟩,
⟨1149,0x6eab3a014007403681ac0d406483041600a9050021c10004101c00d8040019,25,0xa800d2c29f049b14a517082b7c4ca055d292c59f0bde15e82f60444485c103f133e3e087bb13f530ae616caf49869⟩,
⟨1376,0x4cc11904001e40d406902c015c06e019,14,0x6f584d71c16254c4f40a2809d4346c6888cf20afa5abcb6f16aa⟩,
⟨1379,0xdeb6ea769db210bc04001e20e806e03401920c105802a411408003c81600ae041,9,0x14703038597c88d0ee41c26347468b88ea⟩,
⟨1149,0x1ba9d90e7402320e106c83241600a904381e40d406102b8104040019,31,0x37e07010e191c86158c7278e8a2c4411f42b00e362a542d085af8dd51bc637786ee0de21a36347c6a095862b003e082be98702d605bb8baa16ae⟩,
⟨1382,0x1a6cce8092c2a014008f044012007903001600ae0480208080032005,25,0x67617820e0c040839e006601e4273884f0c0c1b0c08a023701da2e1c54f85c105600ffcc24184a06366164c2e0d20⟩,
⟨1711,0x4642000da06a03241820bc05c02dc1600a9053022811008003c81a80b005702080dc032005,23,0x4d789c117ca15be57a0bd980d5222242e055b0e3613d0273468d8d1119e4347c2be80de2d5e61c0b5804ea⟩,
⟨1711,0x67401b40d906482c013008703c81a80ae041,58,0x9ad97ca26365ecc30e90b808303b9071e891416e22da8357950f2a703b7c5a7903f13e0527c4d00dc22a5415989fb985730b636d860e1586002e3dd8b5f16aa2d405c64b5696ee2ea85ab8c37986930e05ac023e847507fe61205a90f821a821cc08eb81540a8e61280208529⟩,
⟨340,0x33a00d906482c013008703c81a80ae041,49,0xf252cac570876f946f2a6c607cbee17d2169e5ec07219111207e27c085f09d830ee527c4d00e4f1b8454a874516262c441abc23e975430e011d4b5716b007fe2d4839811d702a8346c6a095862b0014a47c10f76008261202a3984a⟩,
⟨1149,0x19d007083241620a9048821c0f206a02c015c082038,17,0x185b1b043788b130bdc30ae50802b0952a0fa447e48fd11ff23fa30704228f76⟩,
⟨1711,0xdd56c841e40f003c81c80d4069,6,0x6fc0e021c32393c7218e8a⟩,
⟨2035,0x364211907082c415207903501840ae041,15,0x37dc7010e191c8c5a1435793e52a542d086f10d1b1ca061bcc3816b0⟩,
⟨2884,0x1b22ce8092c2a014008f04401b20c904801e40c00570208080032005,7,0x616cc2b8db60acc58986a08c1c⟩,
⟨6273,0x364211907802000f20720350160082037,8,0x2d0a391835789d4139a61bcc3816b0⟩,
⟨340,0x19d006c832413008703c81a80ae041,38,0xb428e461c862da8c4089a027ca3708a950b440fe661a4c3796ee2e325a80b5f187008ea5ab8b5696aa2d600ffc5a9073008fa055068d8d410a523e0800b8041309015f42a3984a⟩,
⟨2884,0x1babd9188743e01a807083241740a9048821c10007903501600ae037,11,0x4808b1f11131dc03f10a0089ed13f03e08bab1870⟩,
⟨4610,0x10e87102000f107203681a80d006482e81600a9050026c122087,11,0x5548a1f111311d63ee87e214011f045ec878e8f76⟩,
⟨2884,0x8743fc1fc0f807101e60e106d03641920c005d02c01520a0048821c0f206a02b8100074019,48,0x2a302b7c9ab84d525c4254c76d8ee5149a39f073e8e2f1cf048087758b442eac5b90c380db630be616c27509f030ae267853a0b2b30b261706900d411d8256182be8de22f643c747bb12e1165c5600b2c167c2cfa5a182c19792⟩,
⟨6274,0x1bab0e006681f80e106d03041740b805802800f206802c015c080038,13,0x12e226924c887728b1726c03430bab0a3e1dc061c09708b2e⟩,
⟨2884,0x33a00d906482c013009104381e40d4057,66,0x93c127103ae1e3426896de2ea027b056f8eeb16242c4c7c70f4f09d427c0c21899f17b861a4c4115691c6c3c4c9ad13f516885e48bc1178107f2527c2c1967d2f645e24af4183d306e607cbe90f1d23d03ca48fc04741a3e350460e15862b0014a47c1001b002e3dd8020857d0a8e6128970962629f62a7c5970154⟩,
⟨6274,0x1a6cd1f03c81b40d606a03241600a9,4,0x28064f7caf395e8⟩,
⟨1376,0x26608c82000f206a02c015c06e019,4,0xac027b0baa16ae⟩,
⟨2884,0x19d006c832416009804381e40d4057,53,0x4708e2116871e8f492f642c447758560293e15742c1967d31044dd8593184327ee615cc2d8db630d261bcb5018702d5a5ac0158007307fe1cc05a2031b30b261706900d41002e3dd802098480afa151cc2514fb1bc457acb130b2e02a856182948d1f⟩,
⟨340,0xce8036419209804381e40d4057,29,0x187030d25ac06db007330b61cc0c2b8b000f462d1053e8a9f1bc453ecb130b2e02a815f42a3984a06366164c2e0d200a52005c4228041⟩,
⟨2884,0x67442300f207883841b40d906482c015209104381e40ae019,19,0x1cd407f0f8913343e547e411112f625e08af4158b1a3e6164c2e0d202b0c3e0800b9401⟩,
⟨6275,0x69bb3a20f307883a01c20da06802c015209b048822010e036,11,0x3c748f5179225f05ec8bd8096c1f902668b3e1496⟩,
⟨2884,0x67444960f106d03641920b0054826012208703c815c082019,35,0x259c90117cf2c7c3c7477007040e6a2d3c07f09f0310659605a2184e30b261706900d412b0c560000b8f7625c25004b58175630e061a46db185b30ae61446f10529⟩,
⟨2884,0x12583681b20c9058026012208703c81a80ae041,42,0x1fd143e283a55489d314e1207c59607a40fc42bca5f3cbd908eb1e3a0f402a18545168850042b08db61a3e612cc27185930b834806a095862b003dd8020985b30ae61440aa0a6108e84b846f10529⟩,
⟨4610,0x1a6ece8899849610007e83a01b60d006482e01600a90530258122087,24,0x20cc4324b218c782b8256bc62a95c52612077cc1b97dc2f685ec08888f481f04006c00b8f762c4453e098512e1⟩,
⟨1150,0x1b7ed6383a41920a903c81a80b00570208080032014,4,0x16d438f423f185e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨6275,0x1babce8892c1d00e106d83641920b0054824410e07902b8104040019,41,0xf8f11123e24345937d1dd648083190ee0217640fc9f585c60a0e11e84cd09a001e011d807f16f02d6061c06a095801eec614053085c125c22e1cb1100de002e29f454e984e29f06164c2e0d20⟩,
⟨4610,0x3755ba9d376744496100074036c1a00c905802a412c09104381f00f206a02080f006c020,35,0x23d035216f01c863b7c8939202170e5888a7c0a9d309c4fac8888f822f6056bcae281df207e5ed085f099a30bc393cc2f985b30ae61447bb001b002e4c2897089a0⟩,
⟨4610,0x33a224b08c03841b60d906482c015209104381e40d405702080d8040019,53,0x10c918e23e607c38f8926fa4808ad78c552b8a18c80ef85c60a0e11e807804762b00006c7460a610b822a74c27130a25c2268085d97b4217c6178727985f31063dd8bee1111207e2668c2c985c1a403e0823f00de002e3a2cb110d1b30b6615cc288d41⟩,
⟨6276,0x7c03901c40d486402000f207883a01c20d406803241740b004e0244110087,8,0x28623c48792912a1f045ec0bbb17b1⟩,
⟨6277,0x3755ac70bc03c81e007903501600ae041,11,0x29045ba86af1a363444760985e14c261a4727985f⟩,
⟨4610,0x19d112583841b60d906482c015209104381e40d405702080d8040019,44,0x1a3a2d3c7720edf2c7e58f8c4218852ea85ab8b581202303e5f70be91111217c42ec81f899a30b2617069015862b003e087bb185e1d1853e09988e4f30be620c23f00de002e3a2cb110d1b1a82616cc2b9851⟩,
⟨2884,0x92c1b20c9058026012208703c81a80ae041,52,0x2eec4608bd8907521703e3c81f14231e9c47aca34963e1dbe2d3cc4297542d5c5ac007f09f02404620c23f0a7d01bc3a2c983130a0e0c2a7499894f80a8858885a212e1309c6164c2e0d201a82560029480171eec0104746185b30ae61440aa0d1b⟩,
⟨4610,0x1a6ece886d81e60f107083241820b0054824410e036,9,0x17851f125ed07c910561fc826684d011f4⟩,
⟨6275,0x1b2313309283fc0fa07b03841b2079035015c082037,20,0xf121d8c70789532a30294c4e389ee1bba3b006e106c12a5429846a096e42eac61c0c3489f0⟩,
⟨2407,0x33a224a07083681b20c905802a412208703c81a80ae041,43,0x4d78be511252f665ec482b149f31065118a878ee0169e27c0901167d2cf85628c1c17bc2eac259c7dd140130e01b042b098692bd2347cc2c985c1a403504ac315801f04616cc2b985114c24fd48fa152a⟩,
⟨4610,0xd3767444940e106d83641920b0054824410e036,50,0xa840ec71da8557c96f90c91e4a568897197db30665f38a01182c2fba5e48bda17b12f6045d48bc11891f8c5074a52935e1bbc37706ee935b1f6e37084cd09a02b0c44547da0f281eec3e1c7bf93f51f303e3c7bc962223e854a87c11580⟩,
⟨6275,0xd6384041e40e106081e40d405802b813c082037,18,0x55e1764194426ecba80b49310a1abc72189ff2a7254d8a9c0eeb30bc3a3068d89f0⟩,
⟨6276,0x6f5c4420c105f8278130091046821c0f205802b810406e019,15,0x44948ba84dd0e001bd807f04ea309c6164c2e0d201f04005c56f96b0⟩,
⟨6276,0xdeb88841820bf04f026012208d04381e40b0057027810406e00e,17,0x112522ea137438006f6070c13c032c054731085b10c27185930b834807c10adf⟩,
⟨6278,0x133092813c09803c81a80b005702080dc032005,9,0xfe0ac01bbc7600dc2309c6164c2e0d20⟩,
⟨6279,0xdeb6ea764224a11087002000e106482f01600a904f026012208d04381e40d405802b810406e019,23,0x3f8c4087001f742dc48ba91891dc844949ad949f310c346cc27185930b834807c1001726bc4fd48fa152a⟩,
⟨6280,0x6d3b64224a05b027813007902c015c09e04101f00dc03e00e,16,0x9b65b80ba916c32d800e183778ec01b84527cc27185930b8348053084f0⟩,
⟨6279,0xd6389281e40e807083501a00c905802a413009104381e40d405802b813c082037,49,0x12292abe4900792917522f04e748928a23311019602a398871c9e617cc38188415be4d7879310c92eec5f70be917b12f60444485c184e30b261706900f7630bc3a3068d91151f683e1c7bf93f507823e607ca8f7923e83e08c41952a⟩,
⟨2407,0x1b20c9058026012208703c81a80ae041,36,0x13e62da8b250e3d28004ffcc439202192e3ca07bf8e8b2c44259c8fa13f52a542d1068d8d1130b261706900d411d825618ac005291f043dd8020985e30b6615cc288154⟩,
⟨2884,0x33a20f207883841b40d906482e81600a904381e40ae041,25,0xb4628623838a0e964a207c4100888981b2bd0562c68d985930b834806a095801f0457a468f958630b6615cc289401⟩,
⟨2886,0x67444960fa07b03c41cc0e407083681a80d006482c81600a904c024010e07902c015c082036,49,0x15bd2c7c117c1ff8545265203c0aa912e20cb043247f68ff11fc65e48c1b97dc2fa45ec088890bf207e4fac4b6099a1340612c7bb0a6125c22e1c37d140116a43e080c496b030e061a4af48d1f30b6615cc288017309c6164c2e0d20⟩,
⟨4610,0x2000ff07d03d81e20ee07403781a00b0,4,0x30706068b191470⟩,
⟨6279,0x1ac8d4de9033fa11007f83c41de04d0180080022005,7,0x23c23303a2192e2224ae8945f⟩,
⟨2884,0x92c1b40d906482c013008703c81a80ae041,64,0x2aa45f3c88c181c28e0621c7728b7118a41a44a3484492c7c025453e83ff1dc014302a28b4f01fc27c05a314962cfa59f0b30965816880624bab16f02d7a5ac0b51940130e01584c3495e91a3e612c6a095862b0014a47c1001700826140c2d985730a2055053085c125c22e1c37d0967309c6164c2e0d20⟩,
⟨1150,0x4960d906482c013008703c81a80ae041,65,0x11c81b645e9cc0314711dc82dd85b88eeb0cb662142e180432ea85bb8b5016b12d2e61c022482b008fc5ab8b5696aa2d600ffc06f0e8b260e4c1868f0a9d2c484cc49ab05442c442d1037d0b871bc44b842e08d11309c0c6cc2c985c1a40350476095800a52005c020985e1d18616cc2b985102a8346c5308967⟩,
⟨2884,0xda86b1c1e40e106d03641ac0c905c02c0152087,5,0x17b1209a562caf49586⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2886,0x4041e40d906482c013008703c81a80ae041,58,0x22903ff0d2c04d837c902e2f3c26ecbd80b4915662da472790b8192e1abc721985f207e27ccc4189ff13e0527c4d00dc214a22e18a9c95362a701b049be96131bbc3bac688984e30b261706900d411d8214a400b8f7600826178746185b30ae61440aa0d1b14c2259ca95047e⟩,
⟨6279,0x1babcd187002000c105c02dc1600a004801840b005701c0080032005,18,0x9af0336268c0ffc02e865800d2086c07800de0636612cc27185930b83480b581870⟩,
⟨147,0xdd589984941fc0e004001c20dc05c02dc1600a004c024010e07902c015c082020,33,0x15091dc03b507530b4f159a347068e8d1215be3b949af135b01260ffc2a2988716a45da8bab16b030e0612cc27185930b834807c1001714c254a86e10ec0⟩,
⟨3356,0xe006d823010006082e016e0b0053028013009004381600ae04101c00d8040019,16,0x29284d784c593460a0e196023b00f016a46138c2c985c1a403e0806f0017⟩,
⟨6279,0x3755ba9da76c8423210007903a01b80d006483041600a904502000f206a03081600ae041,7,0x158c357975416845ab8b580d1b⟩,
⟨6280,0x3591a9b0d484702000f207883a01c20c105e82c013008a0308104030005,10,0x629012822541454a78132230966138c2c985c⟩,
⟨6281,0x3e01c80e206a42000f207883a01c20d406803241820bf05b82c0110087,8,0x1e4a50c48951125294a3e08bd817b1⟩,
⟨6282,0x1b4ed4d84001e40f107403841b80d406803241820b705802a414009804382000f206102c015c082018,23,0x5d482b196b92d7a62209af18891a40005cc2f0e8c30b6346c88a93f521703dd8be917dc303e444481f8f82⟩,
⟨3356,0x7903a01b20c9058026010e079035015c082036,72,0x20c8324864b83a81f180f04739808f11825a80ba3175308a411acc4286af1c8662281ff85451a38621c727985f01265e78c1b97ed2f60444485c0ddc1bba61f885e103f1d804df86e1099a1340612cc27185930b834806a095862b00005c7bb185e1d1829844b391151f042d107280e8b1a364fd4a95047e30b6615cc288154008214a468f8b46⟩,
⟨5380,0x1ac711088743f81f00e4071023210007903a01c20d406803241780b0044021c0f207603501600ae041,14,0x79295c22a083b7ca378b4f310a5d50c3816ae2d60347c7460d1b⟩,
⟨6282,0x1babd37674734623008003c81c20de06e036c1820a104c01e40ec05802080dc030011,17,0x16602c905460a8b95332c463b947700b71169e101cbab18700e6a2df0c1b983d⟩,
⟨1308,0x1b4ece8e68c2000f107403841b80d006483041600a9050826011408003c81600ae04101b8060022005,25,0x4490a38028cb7796b82eaa5d442b1840730bc3a30c2d985730a2346c39a86582680145498d984b309c6164c2e0d20⟩,
⟨1379,0x6f5f69d9d10f804001e20c905801b80d805701f00dc06002000f8074022005,20,0x28ca384c64b877b070c0e3c1cf084e00f80b74b62031b30b26170690185e30b6615cc28807f⟩,
⟨1308,0xda767473462210f804001e40f107403841b80d406803241820b0054828413008a03c81600ae04101b8060022005,32,0x2cbe54007720b760ac624505b8851c1ce639b8a38146f1a3e3b04c2f0e8c30b6615cc288d1b0e6a2dec28a931b309619b032c184e30b261706901340⟩,
⟨1308,0x7903a01b20c9058028413008703c81a80ae041,67,0x5bbcbaa841a310a390c5ba851c1c9e617cc45066c07fe145432c013601fc2d48a821837303e5f70be917b12f60444485c103f293e4dec9be131b16f64df89a0073530966138c2c985c1a40350476095862b003e0800b8f7630bc29844b38b441ca03a2c68d93f52a5411f8c2d985730a2055002085291a3e2d184f80d1c⟩,
⟨1379,0xdeb84001c20db06082e016009804801e40b005702080dc032005,11,0x1374c3f06f60dca03f8b58184e30b2617069004ea⟩,
⟨5380,0xdeb6b1c4941c00bc04001e40e8070836c1a00b805802800f207603501600ae041,19,0x52b8a4f8ee41d802dc4475135e2c3c543c76f8b4f310a61787460d1b2a54393cc2f9870⟩,
⟨1379,0x358e24a0e004001e40e8070836c1a00b8058028013009003c81a80b005702080dc032005,15,0x527c6e1187e0aca03f8b5717542a08158cc27185930b83480a9509f0⟩,
⟨6282,0x37579d112504001d00e106d83401600a9050022010e08003c81d80b005702080f8040011,32,0x159a34487728db22c46588476a1509300e60ccbda17b11e902a70753044914a661fcc2c985c1a4029849fa96f02ed4543ca95161e1dc02d3cbab1870⟩,
⟨6283,0x375624a05f82040f2041,6,0xa57149f1dca3b005b8952a⟩,
⟨6284,0xcdd09282000e106d82e01600980480104042011,5,0x149f1b8461f8214952a⟩,
⟨6282,0x1babce8892838010007403841b60d005802a414008804381e40ec05802b8104040011,11,0x6228c458adf26bc543c7700b4f2eac61c09fa952a⟩,
⟨6285,0xdebeeab53610007903a01c20c906082d81600a9050026010e08003c81a80c205802b810406e018,27,0x4d78c440adf209626886fe8df81c16294c4e498852eac5b90b5e8d111a403b0400b985e14c244549fa8f8213e0393cc2f985b⟩,
⟨6286,0x1ac8d4d84702000f207883a01c20c105e82c01520980438184082018,6,0x81b1888274e3e0800b93f5⟩,
⟨6287,0x36f9b4ed9086a01d00c905c02c0152087,4,0x2c9a4100827103c⟩,
⟨6288,0x1bd6dbe67443e017e08e04001e40f107403841a00c906082c01520a004c021c10006102b810406e018,25,0x14312c9a5074b2f94f11dc826dc56f94591ce64d78a38188e30b26170690185e1d18616cc2b98511a3644549fa8f82⟩,
⟨6285,0x19d112504001e40e8070836c1a00c905b02c01520a004c021c10007903501600ae04101b8080030011,52,0x1bf0329c43b01bd109c0ecc34680aa011e230446e045208d61abc72198902dde5a80ba316b82d2e5d90baa97532ea25d40a82188d1b84527c68d985930b8348000d801730385ec8c478e4f30be62284f811151f043dd89fa952a30bc616cc2b9851⟩,
⟨6281,0x19d10e006a42000f807903c41d00e106a03401920c105c02dc1600a6050022010e057,33,0xff124c04324b00155e28ba517ca15141d225453c0a1d150f29284d78a38146f3112347cc2c985c1a403e08bde18202f605f38c0817b12fb65ed0c0e17b2⟩,
⟨6288,0x37adba9d37674441214006082f416e09804001e40820370180080030005,15,0x12244a501410a2a038876f869610bc4c88a878ab930966138530868d⟩,
⟨6285,0x19d112504001e40e8070836c1a80d006482c01520a004c021c10007903501600ae04101b8080030011,50,0x2d785ca0cf6196020d0ee4268c2b7c9ad935e31201a34b7796b12d7c5d54ba897502eac1148c428e43311240fcc468d11309c6164c2e0d201d82005c7460d1b14c2151cc478e4f30be62284f811151f043dd89fa952a30bc616cc2b9851⟩,
⟨1308,0x3c81d00d906482c013008703c81a80ae041,47,0x622481f949f1d802dd4c46988f1c9e617cc45188c07fe15142b1851c13e03470c25984e30b261706900d411d825618ac000171eec61784b391151f042d107280e8b1a364fd4a95047e30b6615cc288154008214a468f8b46⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1308,0x1e40d906482c013008703c81a80ae041,44,0x1bb8024cc3f137e1b8426684d009f32cf42da8c19164a2c9a38f4a01140027fe14705a30b441ca044547458d1b1a22347cc27185930b834806a08ec10a523e08c2f185b30ae61440aa096727ea54a823f0041⟩,
⟨1379,0xdd589282000fa07a03a01c20d906482c01520a104381e40ae041,17,0x1509306e3b808888b4f207e27c0a4f89a026f62dec9bf0d411f0454a8bab1870⟩,
⟨147,0x6eaf3a224a08003d81e20d906482c81600a9050026012008703c815c082036,25,0x930df25f28c1b93462f6644446ee096c20ac40fc6e1099a13406138c2c985c1a4035042948f821eec4fd4a951401⟩,
⟨2886,0x2000fd07d03d01e20e406e03501a00c905e02c0152087,10,0x82815522fb25f3cbda9834306e51a4a849401⟩,
⟨147,0xd906482c013008703c81a80ae041,48,0x7fe02542a280fe0df04ccc5a3150f1dc02d3c4f800930ac65d58b5e96b0280261c0360856130be59fcb4314962cfa59f0b3d96580a3854a823f096714c2612cc27185930b834806a095862b0014a400b804130b6615cc288154⟩,
⟨1150,0x69bb3a226612583e81e40e106803241820b00548280122087,14,0x8bc15af283a57147c78f871e503de47bb0f7f26b844547c113f5⟩,
⟨1308,0x358e11907f03c81e008003c81a80b0057,10,0x68686af2ea83b90c3816ae2d6061787460d1b⟩,
⟨1379,0xd3767441fc0f207803a01a80d0067032416e0b00548280138098048821c080037,31,0x557c91493b91446289c8648b12289a3c98bed92402eec6054bda17b12f603d207bb0f7f1f303e549ce941d1f1e3de49ae11151f042cb89fa8b2a⟩,
⟨1150,0x2020f206c832416009804381e40d4057,45,0x9f30ac6527c4d0047e1e50347828e06c10afa4c289988544168839407bf8e8b1a36344468f984e1a823b04ac315801f043dd8c2d985730a24b8459713f500823bac9be95362a722ca8049985930b834800aa0529⟩,
⟨1150,0x10106c832416009804381e40d4057,19,0x27e04cd167f163c11f8a9b0eeb1a8214a4020985b30ae6144595009330b261706900154⟩,
⟨1379,0x1a6ece889984961f00e4071035210007d03c81e20e807083501a00c905d02c0110087,10,0xa0e945b2862571479295af28e044a87c117b0⟩,
⟨1379,0x33a210007903841b60d406803241600a904c021c0f206a02c015c080036,66,0x64d0c561dc80d7c0408e7d1dbe08bc0478a41147811c449606af1c86158cc0f97dc2fa44444c4798771c9e617cc3497542d4061c015816ae2d5a5ac01ff8d1e23e81ba0538103f13342680688831b002e3dd8c2f0e8c30b6615cc288d1b161444547c113f51654589054e930a25c215f42a20b2e309c6164c2e0d20⟩,
⟨2407,0xdeb6ea74dd9d10d485e02000fa07903c41d00e106e03501a00c906082e816008804381e40b0037,19,0x3b90a2f89fc283a3b7ca1895331e4a51c08950f822f605f38c1997b12fb65ed0c0e17b2⟩,
⟨2407,0x67442000fa07903a01c20de06e03501a00c906082e81600a904381e40d406002c015c06e019,36,0x2a6637f476f8a4414781abc72189671c9e617cbaa18702d5c5ac007f07351b64601cc1997b42f623d20c2c985c1a40005c7bb185e1d18616cc2b98511a364fd42be89f0⟩,
⟨1379,0xf206c832416009804381e40d4057,47,0x3f8b58073530e036c8b3d18072c9a500ca0013ff12ce158c9839306261415105a20b0a1ca044547458d1b1a3e61386a095862b003e0800b985e30b6615cc2892e11bc42cb829493f51654024cc2c985c1a400550020847e⟩,
⟨2407,0x496118070830414209803c815c06e005,9,0x54201fc4c6c9a00735309c6164c2e0d20⟩,
⟨2556,0xd3767442000e806d02e81600a9050022010e040,5,0x17b21e902c449fa8b2a⟩,
⟨2884,0x674423010007403681600a9050026011008703c815c080037,10,0x37300fe0a8627f0c27185930b8348000b8b2e⟩,
⟨147,0x6c832416009804381e40d4057,51,0x4b88a1c934b1db6509cc1c1792161a5f20be3950f26b43b947700e7d1cf8391c4f614011c6c2d104b397562d6061c04cd185f2d002c78b43167d2cf858882b1847e25c22ca8597009330b261706900d410a52005c7bb004130b6615cc288154⟩,
⟨1150,0x6c8f3a20c005882a413007903501600ae005,16,0x3125ac09f211ff30e01584c34984e2a542984595985230a06164c2e0d20⟩,
⟨1308,0x358e11908083c81e00e106001e40d405802b8104060020,7,0x590828e069e1dd63a3068d8a61⟩,
⟨1150,0x6c832418009804381e40d4057,30,0xc42975430e05ab8b5813e41a3c53e08ff167f1b6c11f86f10b2b2a546138c2c985c1a403504294801700826148c28185b30ae61440aa0093⟩,
⟨1379,0x334611806f036c17c0bb05c02dc14c0a004501600ae03801b0080032005,13,0x17c02216262c32c050701e011d806f184e30b261706901491⟩,
⟨2886,0xdd589984940fb06d82ec0f205802b8104060020,14,0x56c8b4f1dca345434d8ee029ee53d876a0a611b843b00bab1870⟩,
⟨2886,0xdd5892823010007403781b80db05f02f01760b805b82a414c0a004c024011408803c81600ae04101b00c0040005,29,0xee02a122d3c9d78ea821662650c1917b12f7a4b5096a8b4601280ffc2a2856330966138c2c985c1a4029844d0149116a45af4bab1870⟩,
⟨3356,0x33480980480184082021,4,0x7fe15142148565⟩,
⟨1379,0x33a211807403781b80db06082c4152098044021c0f206a02c015c082036,68,0x1ea637f4bd8087625a61e5077203b3060e025004788c111b85a80ba316b808d65d4cba897502eac393c3578e43310a617c5a31856063661787460d1b12702a70a780b812cfe15849f2985b30ae6144760149107fe15142b18d1c1b8426805c38b52207e26685c00b7914c21f8442293f5002e3e08c25984e30b2617069011fd⟩,
⟨1379,0xd9064826010e079035015c082036,39,0x617cb268a3b28004ffc71b05630fe637706ee8ec01b8426807bb185e29e01f84c2c985c1a4021145c38b81170057a42b093e508fc024c0208a611a82347cac3052930b6615cc288154⟩,
⟨2619,0xdd5e6eb34626612504001c20db06c82f81780bb05002280f207602080dc060020,20,0x221660d832c15090cd83a98c3f8a531bba3b006e10a612de05878a7b0ee0169e5d58c380d41⟩,
⟨2619,0x6eac49411808003a01b60d905f02f01760b80548280130090044021c0f205702080dc060020,33,0x13af21665424bd8983725aa4b64a48903f293e28ec04a03ff0a8a03f8c25984e30b26170690001716a43e08b5e961e0a5253d87700b4f2eac61c04f80d41⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2619,0x6eac49411808003a01b60d906802f81780bb05c02a4140098048022010e07902b810406e030,20,0x300636c881993541a381be451d961e1dc02d3cbab187030966138c2c985c1a40350429489f0⟩,
⟨170,0x6d3b4dd9d10b8050022010e06082c410007103401840820370140080022005,18,0x6fc0876194e1e500de83b30154023c46088dc08d6615800d985e30b6615cc288938⟩,
⟨2886,0x2000fd07403701b60be05e02ec1700b20548298134088,8,0x275e42cca8497b1306e4b5496c94f6⟩,
⟨6270,0x37adba9cdd668c49414007e036c17c0bc05d82dc14008704001e40ec06802080dc060020,9,0x658205a19b077206960d202acc76f8a61⟩,
⟨148,0x6f5b69d9d1cd185c028011c08c044021c0e8070836c1820b1054826011008704001e40e206802b810406e020,34,0x5a3161e30fc524481f949f1b8402a804a03ff0a8a03f8c25984e002e3a30c2d985730a2346c49c13f523fa53c03f0985930b834804228b8716f22e045c009f0⟩,
⟨170,0x19ba08003841b60d005f02ec140098048021c082021,10,0xc01979e1b644cbc81793541a381be037c984b⟩,
⟨2886,0xdbf6c8b58e0e906482a40f206a02d0160082037,5,0xb6a13e638f4760985e⟩,
⟨148,0x19d108c03a01b60d906803041620a904c022010e079035015c082037,47,0x250b7796a02e8c5ae0b4b97552ea65d44ba817561c9e2dd43578e43310a617c51d8b521a363b047c1185e12704fd4a780b872cfe15849f28a611a82616cc2b985101542e005c08b790fc221148fe8529309c6164c2e0d20⟩,
⟨148,0x6c832413008703c81a80ae041,30,0x5ba987031025ac004a0b460ac63a2cb3f95e90ac2298468d8d111a3e350476095862b0014a47bb185e30b6615cc28815427ca11f80498041⟩,
⟨65,0x36419209804381e40d4057,35,0x61c0b58186900d215f4af483ff0a8653e0a10872e165c02503f093d827b447f423f009330b6615cc288154108a010400b8d1f309c0c6cc2c985c1a403504ac30529⟩,
⟨147,0xd406002a010c07903501600ae019,32,0x3cc5b5cb309658000061c0af40834022461a477b15e9227e245478792e1165654a868d8d1f309c3c402be985b30ae3c4415987be06366164c2e0d20⟩,
⟨148,0x1b2306081e40d405802b8104052019,10,0x17396b00dec61c0410186906366164c2e0d20⟩,
⟨274,0xdeb83040f205802b8104052019,19,0x12dc11e0a5309d427c04d006f61b840b9c51697562d6015f4159831b30b261706900b87⟩,
⟨340,0x11806081e40d005802b8104052019,17,0x16d62eaa08704f609a00dec1b746e102e7145a15f4159831b30b261706900b87⟩,
⟨148,0xc104c02180f206a02c015c082029,30,0x10e0914134029046e117542da8203cb5716ad02a8393cc2f884330e0044804a0b871a223b042be985b30ae3c44159831b0a706164c2e0d20⟩,
⟨147,0x1c20d406482a013008603c81a80b0057,49,0x4d113e0082c100099a15be00005388b1730f4483439782e730945b90b6b96b0153c4dd4c241870308e20d04100f9a30d25f1c77b95e91e0c44fc78792e1165c025004987be1a36347cc27031b0afa14e0c2c985c1a40616cc2b8f11⟩,
⟨340,0x7083501a00c906002a410c07903501600ae019,54,0x85a13eb273a3c2078511bb210c47a81ff10b805600b68130111c30945ac0a7d18482cc25004c3818472f2a5eacaf4056130d25ec0bc08ef51dee3bd07790ef62bd23c1889f8f0f25c22caca950d1f06366124c25984e30b261706900f100afa616cc2b8f11⟩,
⟨1150,0x19d00a003a01c20de06d03501920c105802a4140098044021810005702080e006c010,38,0x56f88b2126c26488af93a71e0442d08a417b22f325e48bc397bc2f3c59f0bc197822f022654af41133225c452c8a6914c1dfe3bdc1ff98473090612868f985930b834809fa8b87⟩,
⟨1150,0x37ae0da06c8324130079035015c082036,59,0x52949af1123274e462485a107728de0ff8be397b02f02607c8588ef51dee3bc477b099a22a611f815802da043615946ee8ec026fc37084d0031b3092612cc2713f5170e5ac0b7806c128024f942b095e91a3e616cc2b8f110afa055029c185930b83480ac00093008256182948d41⟩,
⟨1379,0x19a208c032413008602c015c070037,9,0xa150d6c1cac77b984730906164c2e0d20⟩,
⟨1150,0x1bab06d036419209803c81a80ae041,39,0x12f0380861b1db6611caf418371dee3bd88a9984a0ac62d3c27509f008fc1b04af48d1f309661382be985b30ae3c440aa00930a706164c2e0d2000825600ac305291a825ac0bab1870⟩,
⟨1718,0xd3765d81e40e106483041520a0044021806c010,10,0x4ca90bb229645348a6113323fa3bdc1ff9847⟩,
⟨1718,0x11807903841b20c906082a410c05702080e006c019,29,0x11fd059a0ff8bd80ef71de23bd84cd11533094612035b02b005b4086c2b2937e1b84268018d984930966138c2c985c1a4035049fa8b87⟩,
⟨1374,0x1bd706081e40b005702080dc040019,18,0x26501ee15aa12c4000055e08f803f810d831b30b26170690057d2d605b904f804ea⟩,
⟨1150,0xdd5836419209803c81a80ae041,36,0x217a47f487084dd0e5e1bd8372855e28065ec077a8ef71de23bd88a9984a0ac613a835b162208fc5ac0c38184e0afa0550049853830b2617069000412b0056182948d41⟩,
⟨1245,0x194911806a033811807903a01c20db06a03401920c105482180f205802b80dc040019,32,0x27984324b2410b82aa43bf88fe917622b44c881ff061b07ae12e815802da097811f010d831b3092612cc27185930b834802be93f509d45f48bee1847⟩,
⟨1245,0x8c036419209803c81a80ae041,43,0x42f8a4f91fd21c23708397856509ba5ec0bcc0ef71de23bd88a9984a0ac61ad8c27057d170e055029c185930b83480ac015e91a3e59fcc3498771c9e617c23f00932b0c14a46a0985e30b6615c7888041⟩,
⟨1374,0x3755ba9da76c8423210007903c41c20d90648304152079035015c082036,33,0x183830345458a3814ae2cbe26547720e13229645348a60d1d1a2e3aa0c4388ea1bb837747600dc213406164c2e0d201a8256005c398772d605d50b5713e5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1150,0x36419209803c81a80ae041,53,0x12022cbe530cb119620293e3b907600b712c9823a8a30161e2a1e3b7c5a789f00abc4f94c42975414a45ab8b5804dd30ee393cb3f95e930be61a423f0b871a3e3b042be985e1d18616cc2b8f111a360550049853830b2617069000412b0056182948d41⟩,
⟨65,0x1b20c904c01e40d4057,36,0x27c42c54c2514fa26ea6120c2386c12f8e3bcc77b95e91e0c44fc78792e1165c11f89fa81540126616c2be98570a703c440208d1f309c6164c2e0d201a825618ac00529⟩,
⟨147,0x4960e106a034013007903581600ae041,33,0xf1d1d7e47e07b687bb01e01ae017396b030e061a4af295e90e0e53ecb1312e11a3e0c6c7308e58002e3958c2d98571cca15f42a3984a1cc66164c2e0d20⟩,
⟨340,0x19d008c02600b005702080e0052005,4,0x158428b42a3984a⟩,
⟨1150,0x1bd612505f82f817808003c41b20d006482c00f206b02b8104070036,36,0x26c252b876f8ee416ce3e0068a14a11d804df86e1096513406164c2e0d201a823b047288e521ca83984c358e6630d437e870d8e0630bc54a8c36185f30e0616cc2b8e65⟩,
⟨1245,0xdeb6ea73a00fd07903c41d00d00580280122088043810407e037,6,0x7c690850cb43b9033609bb⟩,
⟨1374,0x10c05e028013606082000f205802b810407c03801b80a4040016,8,0x9a8254cc3f89ec13d0344467909f0⟩,
⟨1374,0x6f5b7539d012508602f014009b04001e40f107403401600a0048822010e07902c015c08203801b80a4040016,14,0x9b094ae293e3b906da0ec016e22d7c2af04dd2a543b7c5a789f0⟩,
⟨1379,0x1b7cd9083c41d20c9,3,0x5934aca9593⟩,
⟨1374,0x37adba9ce809284301780a004d81e40f107403841a00c9058024410e07902c015c08203801b80a4040016,5,0x55e23f03db8a9b152a⟩,
⟨1718,0x6f5b7522180bc05002000f207883a01b80db06802f016008003c81600ae04101c00dc060020,14,0xc1a950928e2588c77209bb1d4c61fc4f40d1119e43b7c5a789f0⟩,
⟨1374,0x37539d012503c81e20e8070836c1a00c905802a013008703c81600ae04101d00dc052020,41,0x4920f0638c47600ab20d6c052810e08f50abc612cc2700de05660c6cc2c985c1a400500b5796de2d545b50b5696ee2a6c13a8a87961e1dbe2d3c4f817542d5c05502be8017022454a82a3984a⟩,
⟨1150,0x6c83241600a804c01e40ae041,65,0x108507f80be837b8730081a1bd837287350abc3b7c5a789f008fc3b0454908791142398472c186a1bf4386c70318482bd261a468f97642d545d78b5597542d5c54d82b1828b02a815f4159831b0280005c72b185f30e004483dd952a01265600ac305290a8e6128731985930b834806a0985e30b6615c7328041⟩,
⟨1374,0x37adba9d90e7402f014008003701b60bc05d821c10007903b01600820370180080032008,11,0x40cc32d18320cd838dcc3f80de002e15f476f8b4f⟩,
⟨274,0x3641920a804c01e40ae041,68,0x9241e0c7188ec015641578b0f0edf169e27c00e68e5a0e60052813e143428a048305bf893808fc54d8baa16ee2da85b2c14596ae2d5a5aa80aa15e930d261c0089014005661eec68f831b30966138c350dfa1c36381800d80de002e3958c2f185b30ae39942be85473094398cc2c985c1a4054a804980412b0056182948d41⟩,
⟨1150,0x33a024a08c03c81a00c9054826011408703c81600ae041,15,0x3e347bc865a05c40628095831b30b2617069000de002e151cc25152a⟩,
⟨1718,0x1bd612507002fc17c0708364160079035815c082036,27,0x543c9ad8edf1dc82d9c68a0ec026fc37084b289a030b261706900ec11ca2394872a0e6130d63998c350dfa1c363818a951870⟩,
⟨2619,0x67404942050bc05a01c20d905081e40cc06402b812008203801b80b8050006,17,0x7af16d429344a58953038c19b0a4f865a26fc4d0068d8d1119e43504a9509f0⟩,
⟨2619,0xdeb092840a17c0bc05a01c20d906482c0152079035815c082019,41,0xb711dc8252c9ad84ca09a22b7c9af0a3b2a1e54e076f8b4f09d427c035b11151a8230707308e581cc661a86fd0e060afa4fd4a9517642dbc0720b658e1b1142006c00b8e5630b261706900845⟩,
⟨170,0x1b20c904c01e40ae041,73,0x55e13e058784d00edf1b842d9c22f02b016ea39d805503dd16fe2e005c08b7923fa4f943de0938147657a4c3497542ddc5cd4ba3175e30e05ab8b5696ab2d545ac023f0845022454a80498d1f30ac613818d8d411d825618ac0052910f222847288e541cc2396072b186b1ccc61a86fd0e1b1c0c151cc250e6330b26170690185e30b6615c7328041⟩,
⟨65,0xd906482600f2057,47,0x24e00368f29053e0ffc1fe07bb01901cf8b6b96b01a3461c0be418692bd05794ac595e926ec58985958b2e015415f42a3984830b6005cc2518571cac398c72c0e611cca399002095802b0c347c18d985930b834806a08529⟩,
⟨170,0xce8092c2300c8054026010e07903501600ae041,9,0xbde0d7806143838a9f309461706900017⟩,
⟨274,0x1bd7ce884601800a804c01e40d005802b8124082005,11,0x1b7008882e730e20548b6b831b0fba6164c2e0d20⟩,
⟨671,0x1bd6ce8892c1e40e106e03401600a804001e40ec06a03401780b005702481180820360108078032005,70,0xc0e980628e636c8ae895ce072a5708b1f8edf07ea30786290ee41d442e440e70acd091e0a9002c804c0372390c2f705e62e325bf8b6a17022d2e5c3cbb216cb0db61b683fd88f70fce5d4cba89750021829046888ec114c217046f1001b02800ad83ee831b30b26170690185e1d18346cc348e4f30be61c0c2d985730a2037839a840d⟩,
⟨671,0x1bd6ce8892c1e40e106e03401600a803c81d80d406802f01600ae049023010406c02100f0070032005,53,0x181d300c51cc6d915d12b9c5714ae00c3418a437f45c885ee14880a9002c85c32ea65bfcb5896d42daa5b441768ee40db82dd45b88eeb053e34447608a610b8237880a002b60fba0c6cc2c985c1a4061787460d1b1c9e617cc38185b30ae614439a89a0⟩,
⟨671,0x6f5b3a224b08c03c81c20dc05802a013007903501a00b00570248104032005,29,0x17542dfe62140ce921f19a60a7c28185010a081be812c024100d6043817380de309c2984c2d985730a20ad83ee831b30b261706901870⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1150,0x6d3b5361780ae05202380fd07883701aa0b0050026012208703e01e40ec06803001600ae04901c0080030008,25,0x13231f5a14541968c2e18a4065004502a4176037e055b04b7148829346888cf230966138c2c985c1a40005cc2f185b⟩,
⟨1374,0x6d3b64214803c81dc0d005802b8124010005,5,0x1961bf00a9068b8bbb⟩,
⟨671,0x33a211807a03c81c20dc06002c015009803c81a80d005802b8124082005,64,0x28e6607473998350ed451043b90864109c0cfc618819401140a90b2b0bb01bfa37e055b0a44149a1578742163e19a662145a68a2e00b25d4cb7f973930a65b58b6a16d52da429f4176850c30e2150c14f8d11309c29842e092e12a54050015b07dd06366164c2e0d2030bc393cc2f98700224616cc2b9851⟩,
⟨2619,0xd3767444960f10588260082021,4,0x24161c1037d184e⟩,
⟨274,0x4601e80f207083701900c0054026010e07903501600ae041,65,0x5090cc2213819686970bc00b8451d833f186230b80ca008a05482ec06fc0ab6096e3a105220a4d310a28b82af17532dd85bfcb9c96b82e445b50b6996d52da40bb449c029f1c9e617cc38011230bc0ad8c2d814017bc615c71a87dd30a202a800b8d1119e4613818d985930b834807608a610b824b846f1152a⟩,
⟨274,0x2300f407903841b80c806002a013007903501600ae041,17,0x2601666611c1598bde0f7c3bdc29c0f1102240c6cc2c985c1a4044fc970952a⟩,
⟨671,0x7e83c81e20e105d02c01520a00488238110087,4,0x1e9c58f8843921f⟩,
⟨2642,0x6d3b643a6c06d03401740a905302801360960488238110087,12,0x2c9855cc3e30f492f64075078e801b002e4fdc3e90845⟩,
⟨2754,0x35362660bd053828010e070834418009103e01e40bc057023010407803a0100078020006,17,0x39815b406e4359868b16e229dc7640c972b8a486490d8cd31a223480530952a⟩,
⟨1146,0x67402300f207083681900c0054826010e07903501600ae041,52,0x28263d2472117b214a43c747948ac20d86140c280985e207e49f07c697592d325c44b76047630b61f489fb847a133e268032d06540c9203785f00bde080603f85a8818a0256151c0c280c80e0e53ec54f984a30b8348053092e12a54211400d8017⟩,
⟨2642,0x7903c41c20da05d02c01520a6050026c122087,8,0x2c8a5044a0790b82f643c7490f8f6d⟩,
⟨2754,0x69b84960f206d03401740b705802a4140096048821c03c01c,16,0x2ae659140ea139f0c043f0c7a390b82f643c74970801b002e4fac81f8f6d⟩,
⟨2754,0xce8892c2300f2070836815209804381e40d405802b8124082019,36,0x310a5d50c3816ff2e0206746698ac2183229488fe103f0e081be839a899a04b0086c28084ea0a0e090415a00e301bc613818d985930b8348053092e1002e616cc2b9851⟩,
⟨2886,0x6f5f58e24b07f03c81e009803c81a80d005802b8104040018,5,0xee516e2621428c9756⟩,
⟨3639,0x674449622507903c01600a904c024410e07903501a00b005702080d8040018,41,0x17550d682dd4c428e4330e02d18a2989802cbc5914437139f27482190a0e8fc31e8e42e0bd917be1d822984c2f185b30ae6144c298a7d0a184b842e08543309c4fac81f899a30b261706900f6d⟩,
⟨3639,0x67444960f207083681600a904c024410e07903501600ae04902080d8040018,30,0xc42975430e05bfcb80819d1758325c6698f281e3a5e0c71b8c1914a40f407b6847425c2005cc2d985730a2150cc27103f13346164c2e0d20⟩,
⟨3775,0x1bd702c015c09e0490180080022005,12,0x1140a881140bac08c20ac818d985930b83480b519701⟩,
⟨3968,0x6eac4fc26612581f80f804c,3,0x31587728ee0⟩,
⟨4403,0x1bd7ce8892c2000f207883841600a904c024010e07903501600ae04902080d8040018,56,0x920382c4370dfd10c812e03af904e208c4e0c85c112a282e393cc2f8f80128e5d64bae0a771868326875f8b7016e2314828b06a82de05a8c6888a61227e005cc2f185b30ae6144c298a7d0a8626809f5903f133411241ff85453096143097085c1309c6164c2e0d20⟩,
⟨6266,0x6eab3a224b0bc026010007903501600ae04902080c0040018,18,0x6f316ea1812302c28b0a411a363444c2c985c1a402984c348e4f30be616cc2b9851⟩,
⟨6270,0x6f5b753a6ece884001e80f207883a01bc0dc06803101740b705802040f2041,21,0x1453283a5458a20965f298660ecc1a964d28e2518c7720b7616e23b04c2f185f30e0616cc2b9851⟩,
⟨6273,0x19d112583d01e40f106e03641880b0054828413009004381e40d405702080d8040018,36,0x2ea45bb0c3d051630fc505cc2f987022664df09bb937d1a8214a45308bde00826178746185b30ae614468d8543133411241ff85453096143097085c1309c6164c2e0d20⟩,
⟨4403,0xdebe7444960f207883841600a904c024010e07903501600ae04902080d8040018,16,0x1dd6145889996f014c211241ff85453096143097085c1309c6164c2e0d20⟩,
⟨6266,0x37559d1125826010007903501600ae04902080c0040018,8,0x2ea45bb0c3d051630b261706900a61⟩,
⟨6279,0x1bd6dd4e9bb3a224b07a03c41d00e106e03541a00c4058028013008103c810406c018,28,0x2a1031d08b093232b603158bcd98350a845714a3893572b9c61f8afd8543309c26804cd0eeb16ec3b04c2f185b30ae61447720b71⟩,
⟨4403,0xce8892c1e20d906a82c015209804381e40d405702080d8040018,43,0x56c0ae295b62b90621c7720b7616e261e8a0b985f30e044ccc408ec12bec57d0aad185e1d18616cc2b8d1b134011241ff8e3717bc614402095fb2bee14a46a085453096143097085c1309c6164c2e0d20⟩,
⟨6273,0x6f5f58e26612583c81e009804801e40d406802c015c0920410180080030005,20,0x1f0032685b88a2e310a1aa075f85192eac5a8c530913f25c20ffc2a2984b309c6164c2e0d20⟩,
⟨3639,0x67444960d906a82c015209804381e40d405702080d8040018,30,0xc3d0b7530e0620460c913308920ffc71b89a01a823b0429495f72bf6005c5ef004130b6615cc2885453096143097085c1309c6164c2e0d20⟩,
⟨4403,0x69bb3a20f407903c41c20da06202e81600a9050026c122087,15,0x4e44a21140f273e5e14a0e9645210e40f88200f951e3a294890f8f6d⟩,
⟨1305,0x6f5f58e24b07903c01c20dc06d02c0130091044021c0f206a03401600ae04902080dc040018,34,0x278065809c84d5c6ba0db230f2334c0ce8bb01bf03bac5220b461c84146436117562e025bc053092e11bc4005cc2f05470a8627c01e80474309c6164c2e0d20⟩,
⟨1305,0x33a224b07a03c81c20dc06d03101600a904c024410e07903501600ae04902080dc040018,24,0x30f423d05ba8e4330e0146460c913307a03db423a0ec130bc616cc2b98510a86143097085c1309c6164c2e0d20⟩,
⟨2886,0x1bab12584001e80f107083701b40d006783341880b004801f80f804c,22,0x8be916f1b645104620980730665f8cbee977a303c606cc0d181f28e65744ae715c21dca3b809708de2⟩,
⟨6279,0x1b4ed9081e40d2049,3,0x37e06048c0b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2886,0x6f5f3a224b07a03c41c20dc06d03101600a904c02400f207603501600ae0490208080030005,41,0x181b271c519cae0139f1bfa2910c4394171c9e617c5a30b711dd631486168c97169e14583540ebf2eac5bc0b518a61227e6178c2d985730a211241ff85453096143097085c1309c6164c2e0d20⟩,
⟨6270,0x1bd6da767444960f107403841b20d506402e81600a104081e40ec05702080e8022005,36,0x1a429dcb7f17572ea65d40522149f1bfa61f8a31937c26ee3444c2c8d4114c257ecafb15f42ab43a3068d8eeb16e22dc05bb0ec1310e6178c2d985717bc6144c2e0d20⟩,
⟨6281,0x67fb3a39a308003fc1fa0f407903c41d00e106e03401600a0030015c0820370180044010005,18,0x11300800cb0325c43213572b9c51046d91835300c51c4c27185930b83480c2b9851⟩,
⟨2886,0x19d112583c41b20d505802a413009003c81a80ae04101b8080030005,56,0x2d441aa0b800c5200ac56d8669988930fc3b90c438b7616e23baca0b8e4f30f4617cc380b461a823b046f10529227e57dcafd95f62be85568c2f0e8c30b6615c68d854730a629f42a189f005640c6c5ef1851008211241ff85453096143097085c1309c6164c2e0d20⟩,
⟨6270,0xdebe9bb3a20c004c02400f2076034016009204101b8080030005,34,0xb9c9698186206d41a200800cd8216c44a06970ebc2ad85220a4d169e1b0835417562de05a8c530913f00360ac818d844907fe1514c25850c25c21704a95184e⟩,
⟨1305,0x33a20d906a83001600a904c021c0f206a02b8104040018,35,0x61e85ba987030fc30645a3044907fe14644f80e371a823b0429495f72bf657d8afa155a002e2f78020985b30ae61442a2984b0a184b842e0952a309c6164c2e0d20⟩,
⟨2886,0x6eaf645ac7133092c2f014807e83c81e008003c81a80d005802b8124070005,12,0x193431585f3819c033a3b945dd8e421a1a34905208d11⟩,
⟨3639,0x69bb3a224b08003fc1fa0e106e03681a00b00548280130094048821c06c018,25,0x11762b6041c47c785422b8a4e9ca0e93572b9c3f0c7e30db22f6461e478e92e11bc4150cc270f6d13404fac81f899a⟩,
⟨3639,0x6f5f3a224b07903c01c20dc06d02c01520a004c025012208703c81a80b0057024810406c018,25,0x15b02b8a486490d8e371dca2dc47758b461dc028b8c4297562e026164c2e0d20002e616cc2b98511832158453089a0⟩,
⟨6281,0x369d9fece888243500b705802a412208703c81c40d0049,17,0x74510ec06587058dfd273e1d7c4320fc31f8c005cc2f185b30ae61449f5903f⟩,
⟨3639,0x33a224b07903c01c20dc06d02c01520a004c025012208703c81a80b0057024810406c018,37,0xbac033a325c6698f281e3a5e14bd917b431125bf8ba997511c9e6214721985f30e038dc4cd001730bc616cc2b985130a629f428612e10b82150cc27185930b834807b68c19⟩,
⟨6282,0x6eaf58f9a312583c81e00e106e03681740b0050024411008703c81a80d005802b8124082037,31,0x13c032c04e426ae35d06d9187919a606745d80ee51bf02dc47758e42148827b04df97562e0261c0c27185930b8348053092e11bc4005cc2f09f0⟩,
⟨6284,0x28013606002d813008003b015c08203e01c00dc060018,13,0x4f00a1213543190951115e6138c2c985c1a401704970952a⟩,
⟨6285,0x37adb4ece8886441213607083701b40d006203001600a904c021c10007903881a00ae04902080dc042018,57,0xc4d18a4517043a0e6e23425e081a1907c1f680da83210f8f0cb014240a0879b11123b9053705d90dc2216c44a09bb15be6230c4497b21e3a2984422801730a03a30c2d985730a2346c2a3985314fa150c39a8f6d0df427c047a050c25c21704a95184e30b2617069016ef⟩,
⟨1305,0x19d106c83541800b0054826010e079035015c082018,50,0x5d60c97033a486c669988d2dfc5b78baa97532ea25d40bab0e4f16ea6214721985f311438dc60c8f6d22661be839a85191a823b0429492e12bee57ecafb12522be8556800b8bde00826178c2d985730a2151c2a1952a309c6164c2e0d20⟩,
⟨3639,0x37559d112583c013007903501600ae04902080c0040018,6,0xc3d0b751d82616cc2b9851⟩,
⟨274,0x2300d906a830013008703c81a80ae041,33,0x187e13e02680c4098701c6e1be860c91fc27c824e028c85431584616c5ef185730a211e800b984e30b26170690152a2bee0448afa15f62bf601042948d41⟩,
⟨1146,0xd4e04601900c004c02180b0041,13,0x2601666611c15a0bde1dee14e0788831b30b244fc970952a⟩,
⟨170,0xce8092c46222410e84601c20d4064026010e07903501600ae041,22,0x91009a02cfa3c741fe840301fc578c5a8818a0a8e02a8064070729f65898c250d1f14c244fc9708017⟩,
⟨2754,0xce8892c43a1b608c035013008703c81a80c005802b8124082019,23,0x3f90af1899a13401c1827505070436038c15a1876309c0c6cc2c985c1a40298400b95ec30b6615cc288d1f⟩,
⟨3639,0x6c8c0fe07903501a00b0041,3,0x29285b88a61⟩,
⟨170,0x8c036418009803c81a80ae041,50,0xa2f963226ae3b9471b941d0a843b7076d963e1dc62cc82b098691c6859f4b3e15e92bc6150c2a20ac230b62f78c2b9851015460ccc1c17c12fe85fccbf917f7251a044823d0d1b1a3e6138c2c985c1a403504760804114c23788a950529⟩,
⟨274,0x1baadbe67402a014008f04401c20c806002600f206a02c015c090041,33,0x17b21e923c74a0b985e243e47fc8fc0e7627ee616c2b306c30b581af05f00bde30b834806f10a9f2c4c53ec38385471dee0060c239848309444fc970952a⟩,
⟨2754,0x1b4ece804641800a804c01e40d406002c015c092041,61,0x45b0ab00fd42ee867609be139c303032d185c065004502a4176037e055b0a44149a15785b80b6a00ac621c518985e30b6615c35e0d1119e429842e096aa2e445ae0b5596fe2e325ab4b7717542d5c1c1c53e8a9f29f63bdc06f0018308e612089f92e12a540ad018d985930b834802a3984a⟩,
⟨4403,0x1b7cd6384641e80f106e03101600a903c81a80b00570248104010005,21,0xdfd1488518c669855e16ec3baca0b8056310e28c4c2f0d111d822984b5816fe2d5a5d50b570e4f⟩,
⟨6262,0x34d99d012583c81e20e105802a4122088,16,0x1e92504cbd90f291e3a487c8fc162629f63bdcc239848309444fc97093f7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨6266,0x67402320f407903c41c20dc06203001600a903c81a80b00570248104040019,46,0x8950eeb208c3150350941710ca118011b844a08ea04501ff987630a44fdc2d6184330ae616c8998a612d405ab4b7716ae153e53ec77b8018308e6120c25113f25c254a87278e8a1a3661c0b5802b406366164c2e0d20⟩,
⟨6282,0xda601e40d2049,3,0x37e86048c0b⟩,
⟨6266,0x33a011907a03c81c20dc06203001600a903c81a80b00570248104040019,66,0x1c203ac0aea267c64c865a21641f00ae713571ae85ec87720db21e3a61e45b88eeb19a628e812f988a07fe100cc368475276039207228e7727ee1b0c2d6185730b66214c3d0d1114c23788b5f16aa2da85ab4b7717542d5c5898a7d8ef7308e6120c25113f25c254a87450d1b30e05ac015a031b30b261706900845⟩,
⟨6285,0x1bd6da767404961780a403d01e20c405882a40f205802b8124082008,23,0x37f452213fb0abc2d34c43912108ea4f649ed93e608086164c2e0d2014c253ec00c18473090612889f92e1⟩,
⟨274,0x19d006c835418009803c81a80ae041,46,0x23a83ff1cee1f48361985730b66214c46987a108a2b0815a01121c9e3a28aad15f42bec57ec68d831b30b261706900d410082378829498702d605af8b5516fe2d405c64b5696ee2ea85ab805507072a5461202a3984a⟩,
⟨274,0xce8036418009803c81a80ae041,74,0x34b85dd0c0c112827180ed07fe2ec07908df7156c334c5220a4d04be13a84f80e360aba16209f18e4605681b0c2d618430d784e08b428be030ae578cc2d97f22bd24a3408900181dee611c2a398480e0e53ecb130a9f3094346c6888d1f06366164c2e0d201a823b040208a610b8244fc970952a2d5e5a80b5696ee2ea85ab8c348e5030de61c0b5800aa⟩,
⟨1724,0x369d9d112585e029012809304001fe0fd07883841b80b005401e40b00570248104032005,44,0x303a6018a358db22ba25738ae28c5603280a9054b8bb007fe2a784d00dfd039610e847b828219a62910036004c02b4050002c855e00363444c270a611bc4621cc2f185b30ae614415a031b0fba6164c2e0d20⟩,
⟨2754,0xda76c874dc24b09402a00f204902080a4010004,8,0x1bf00a5410889150000005c18d9887⟩,
⟨1724,0xda767444961780a404a024c10007f83f41e20e106e02a00f205802b8124082019,15,0x24e035e015a15841f74c43985e30b6615cc2882b406366164c2e0d20⟩,
⟨2754,0x1ac712584641b20d505802a40f206a02b8124082008,48,0x28be51c07850cd328820ab0c19181a04263c18000001722665568afb184e06366164c2e0d202dfc5ab498192e11a3e3bac5bb0ec11dc82dc45188a611a223a3068d98871c9e505cc2f985e310a5d50b57167f30d261c0b580d41⟩,
⟨2754,0xd906002c0130079035015c082019,56,0xb2334c00b94711e1e5fd4af4928d15846138c4382b406366164a0b86bc1dc82dc47460d1b1c9e2dd87608eeb14622984688930325c2347c5ef004130b83480b7f16d42d5a5b2cb55152a0a52617cc2f18852ea85ab8b3f985b30ae6144089186930e05ac00550d41⟩,
⟨1724,0x6c8300130079035015c082019,67,0x5744ae9181d189e5708adb18352ab43148a8195e90d504be8a7c14fa25ee47fc51d93e412702b08a0b86bc309c6164294913f2d965aa8b6a16fe2d405ab498192e12a54347cc4297542d5c59fcc348eeb16ec3b04c2f0e4f30be61c07720b7114622f78020985c1a4029846a08d112d6002a8746185b30ae61440890d1b⟩,
⟨2754,0x34dd9d1094030015009803c81a0092018,6,0xad18710fba54a800b8538⟩,
⟨170,0x36418009803c81a80ae041,35,0x14649f20ac22bd2150c2a205380d78621c72798852cfe617cc2f185b17bc615cc28811230d25d50b6a18702d5c5ab4b5800aa2a54347cc27185930b834806a08041⟩,
⟨274,0x34d99d005402600f206a02c015c082019,8,0xff80468c3c015410241f7c530801a⟩,
⟨282,0x34d80f807883841b20d606403041520a004f8260122088,17,0x7cd269053c07a715fb251a5f2cbfa17852f06421c90f9536108a47f47c68f11⟩,
⟨1305,0x69b04940e106c83041520a004f8244110036,9,0xdd31bbc3edc6e1099f13403c449fa91fd⟩,
⟨1724,0x10107083641820b7054827c122087,8,0x2f085e847da0f8c2baa584c8fe8f8d⟩,
⟨1305,0x69b33a011806c830415209803c815c082019,42,0x9a615751f180754bcf17d62f8e42c03e68f450d784d1893e103f293e4c886e107020e5003f828c8f8d23fa19685a8818a02560b8818d985930b834806a0852900822e1cc250f110036037800d0845⟩,
⟨2754,0x6f5b753b7cda76c874d817808003d01e20e807083701880c1054828013c09804881e40d406102c015c082019,21,0x135b2f943b90bd98fb71a3a3f1c4cf88ea14a862185af8de314c22e1c00d0f821e224fd49f2921f⟩,
⟨2754,0x1bd6dd4edf369db21d3605e02000f107403641aa0a90500260122079035015c082019,28,0x26b63b90be50b712f6623a87e40fb713e0527c4d00dc215845568afa15f61a822e1c9f2921f02343db478880aa008214a47608d1f⟩,
⟨282,0x33a00d904c02440f206a02b8120082019,50,0x68995040b2c5f30bf917f72bd24a3456104e70cb41c0c08d121f23f03db468f8ec10a523c447460d1b27ea5af8b550be130be29445c38a6127ca5050c4297542d5c59fcc3498702d60146405501121a826178c2d8be017bc0104c2e0d20⟩,
⟨1376,0xdd4edf369db21d3604642000f107403841b20d506082a40f206a030815c082019,29,0x183830345458a38165f295c3b9068e8ea8133e23a852a056016be378c6ec0ddd1a8229847c10f1127ea5ac0baa16ae27ca57d8afa155a⟩,
⟨1430,0x6d3b591a9b10884001fa0f407883a01b80d506803101820b000a0044010005,10,0x110146033202046fe8c5228c65184c2f185b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1376,0x1b4ed4de9b32ec11907083641aa0c105482400f206a02b8104040019,49,0xd5120423fc48a022f01023148adb0cd30b2c3b7c5a784ea13e0527c4d00dc20ac05568afa15f601bc00687460d1b2d405ab4c2f8a51170e29849f29414310a5d50b570d412cfe61a4c3816b030bc616c15803ff06366164c2e0d20⟩,
⟨282,0x19d006c82600f206a02b8120082019,66,0xb1195092c3c3b905bb0b7113d0261c7b890b81c1641009d393af1bfa59348231036209c60ccbda97c12fe65fdcaf4928d0ac01cc008d141427ca6214528967f30be2f84c34975430e05abcb5716b00a324fd40890e8c30bc616c7888be017bc346c6888cf21a3e61706900d411d8214a40208a61170e02a8c24184a⟩,
⟨1305,0x19d0125046013005802b8124070019,16,0x9d426800718dc200301ca0395821b308e6120c2502b406366164c2e0d20⟩,
⟨274,0xce803841820a804c01e40d405802b8124082019,87,0x5f309af183726361e4c999061d068256f81968c3118a430b80ca008a05481dec00c0bb009941f286fe8df80ebc254c25b82ef14882934c4384ea13e052b8727950f293e26807720db430be2dd87600ab215aa1bd85ba891416e02dc45b50b5f1dd628c4746185e30b6615c0890d1b1a2233c8c2b0ec1308e6120c2502b406366164c2e0d2030e05ac0b6f16aa2e445ae0b9c96ab2da85bf8b5697542d5c14645c38a61⟩,
⟨1376,0xd6384641820b005481e40d405802b8124082019,43,0x4e103c682af2cac4e7c2650dfd1bf03a984a98a44149a13a84f818871340505c7278b761d802b545ba8eeb30be28c4c2f0d111d8229845c382b406366164c2e0d2030e05ac0b6f16aa2dfc5ab4baa16ae⟩,
⟨1430,0x1bd6da785e01b20b705802600f206a02b8124082037,30,0x9ad8ee42f982dc4bfb89e3251a543c9c116832cc25960afd8edf1d1461b4727986b1a36347c7608529008202a8728186f30e02d3c4f80d41⟩,
⟨2282,0x5e00f20760328160092038,2,0x5220c09⟩,
⟨280,0x19a208c83841820b005481e40d405802b8124082019,72,0x4440eac1ff85c51f62180099105b20c3a0d30196877b186230b862a04ca0328022856a86f612282dc43af0953156c0a9026f89ec0af42ec06058de611d42d3c81f89bf09d427c0a4f89a01b84046006f0f110034615cc2d85601a3634446790a61170e612015a031b30b2617069016de2d625aa8b9116b82e725aacb7f16a02d5a5d50b5713f5⟩,
⟨274,0xce80364130079035015c082019,27,0x5a147218e46137e26806e107f308ea0ffc8fe93e502300448c37975430e05ab8b58051902346120c250d410a5229845c380aa⟩,
⟨148,0xce884601c20c104c01e40d405802b8124082019,67,0x1d3c6f30c5218323b7c10791d92a6c54e026513220e6c5d4cba817562dc647f438087dd2f8e5e6052989e8268c1cbcc2380941de212e825b84b00962003c00c0000002e08f007184ea13e0527c4d00db41b84159437b06e50e6a086410d8d1119e4612cc270a61170e454c15a031b30b261706900e8c30b6615cc288d1b⟩,
⟨148,0x364130079035015c082019,35,0x4f942b007dd05de621c72789a030be3b005ba89142da861c051896ad2d600250c2f185b17bc615cc2881121a220c6cc2c985c1a4035047608529008229845c380aa⟩,
⟨274,0xd6385e01820b705002000f206a03401840b00570248104052005,20,0x120a0548a8796d11dc03798b3d0ea81c16393c6920bf4149c28b85208d1b1a222984b3f8820⟩,
⟨274,0xd905802a0130079035015c082036,81,0xfb01cec5e1428a81602f960ca49ad808a01c0070477202a409be31483c38bb019862f90c3983ff0396157802b09020dba10e847b87e71c9e0548026185f2dfc5b50b5c16a42ec85b2cc3817532ea25d40bab01121d804df86e1099a134035042948a61170e02a82a2984b309c006cc2f0e8c30b6615c68d8e351d820ad85ef185100820c6c0a007dd3094151c00b853801286164c2e0d20⟩,
⟨280,0x17806c82c015009803c81a80ae041,67,0x5f30c0f935b28d64d0073986580ed413c06698774176061ec02b150f2c985bfc6f30ee40b2c2d346fd96d62daa5b44b6b949f02aa05487600ad512282dc477588ea1a4826fcc270d410a5229845c380aa30bc3a30c2d98571a3638d476082b617bc6144020831b02801f74c250547002e14e004a185930b834804f80112⟩,
⟨274,0x6c82c015009803c81a80ae041,72,0x120a4c88a6189a101c43b90152049323e806d00cb0e0b12900ffc6f30e13120423fc48a08f71c9e09c810b828502a40580c2f98692dfc5b50b9f16f52dbc5d90c3817552ea65d40bab011813e004486a0852914c202a82a2984b309c006cc2f0e8c30b6615c68d8e351d820ad85ef185100820c6c0a007dd3094151c00b853801286164c2e0d20⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨274,0x36415009803c81a80ae041,67,0x36107ca0658192e13c0230809530f6527c4d003ff15aa334c6e1120c0abc290402b0b34310a393cb3f8b4d30be61a4ba996ff2d7061c0b6a16d52da45b5c0a90b8116f224e00890140056c38d43ee8d1106363504760852914c22e1c05505453096613800b853830b22f78020985c1a406178c2d985730a261282a38094⟩,
⟨280,0x1a908003f41e80f106e03041780b805b82c014008a,7,0x44949af14412f9460ccbd997b1⟩,
⟨282,0xd9169bb3a210007883a01ce0d006082f016e0b0056029814008e02c0104062011,9,0x181a23425148a38141d2cc02a704828449⟩,
⟨1376,0x6eac2f010007883841b80d0064030416e0b0054828013008003c81d80d406102c015c082018,54,0x621946128d057081be8c9718a408bc75f86a8023411887b582da07fe347085c0fc8276204606f29460311c3a987700dec1c6838d85298b4f11d4349068d8a610a8a612cc270f82002e615c9fa903f0a7061645fa0bde30a261282a3985c1a405a8cb5e9870⟩,
⟨1458,0x359011c08003fc1e20e1064030416e0b005482801300790348184082018,17,0x17b20b0e5f24be3935b311c38d071b053830b26170c2b98513094151c9fa94ae⟩,
⟨1376,0x375617808003c41c20dc06803201820b705802a414009804001e40d406102c015c082018,28,0x28265f309b0935b1be0543c7058ee0149c28b82d914ae1dca34742b00a6130b6615c9fa8bf417bc6144c25054730b83480b5e9870⟩,
⟨1376,0x1b4f0bc04001c20dc06803201820b705802a414009804001e40d406102c015c082018,25,0xbea033a39085dd967f1a48158460c85602e0261c0c2f8e4f14c2005c29c185917bc6170690185b30ae6144c250547⟩,
⟨1376,0xbc04001c20dc06803201820b705802a414009804001e40d406102c015c082018,15,0x2904c4398670ac034445308bde30b83480c2f185b30ae6144c250547⟩,
⟨1458,0x6f5b69c17e0a404702000f107083401820b705802a414009804001e40c205802b8124082018,38,0x5658d1d1a2439cc7720adf28e04d6c9af181c2f946220bd917b3282e2fd42a2984b309c3e0800b853830b26170690185e1d18346c9fa985f2cfe61a4c38185b30ae6144c250547⟩,
⟨1376,0x6c82c0130079035015c082036,64,0x26bc3decbe597b22f0a5e0cbc10f281f6e325c1ff8bac05640b680ce805617d439d82d918871c9e617cb7f16b82ec861c0ba997512ea05d582b00dde1bb83760760137e1b8426684d0031b1a8214a45c38545309661387c100170a7061645ef004130b83480c2f185b30ae6144c25054701284fd408900aa⟩,
⟨1458,0x1bd7d4d84001e20e807083401820bc05802a414c0a004c024410e07902c015c082037,17,0x18840782325c9af0fb420ee421879417ca2f0a5eccbda17b11f883db469013f5⟩,
⟨1871,0x1780a004d824c0b604001e40ec06602c010407c0370140080022006,7,0x720221876230fe254c5298a61⟩,
⟨1871,0x2660bc036416009803c81a80ae041,68,0x1dca4d844dd8adf0e9e0ffc68e05b22080278ca300ee030e03940b6f96cc2dd459e8745988e1bce37987278e34183238d85190bf413cc27b86ef0ddc1bb028a0760137e1b84346c2948b870a8a612cc27001b002e14e0c2c985e30b6615c42293f5022402a84750bde30a261282a38094008261706900a61169e27c02b00d41⟩,
⟨1031,0x37afa6e0708304142098040010406e018,9,0x3ff080e47d039a854530966138c250547⟩,
⟨1458,0x6f5f5360f107403841820bc05802a414c0a004c024410e07902c015c082037,3,0x16c890f9536⟩,
⟨2035,0x4001e20e807383401820be05e02dc1640b0054828012c087,9,0x166028e03f88c0e97bc2f945f1c9af13f5⟩,
⟨282,0x1b22d3767442f014008003c41d00e706803041780b705902c01580a9050026012c090047021c10007903b0160082011,9,0x6f930fe4d1856f87f302346138530903f⟩,
⟨280,0x37ae17807883841900c105b82c015209804001e40d405802b810406e018,63,0xa880ca0bac18a4325cadb15c819a604689d209e31ed63dc49d91384209c42e008c009505640ffc2d904072a1e3b80728167a1d163a987278e341c6c294c4f209c113d8346c18d8a610a8a612cc270f82002e2f78c2f185b30ae6144c25054727ea2d3c4f8103f0a706164c2e0d202a6c5af4b781701⟩,
⟨282,0x37ae0e1060828413007c03b01a80c806002c015c09203c01b80c0040018,36,0x1bcc2ec0b9084e4185c0eac196832504440ac803f84f00d500ffc07105150cb047d098d93401a363444679031b0a8e1514c25984e1f04005c29c185930b83480b5196bd⟩,
⟨1031,0x6b1c1c20c105b82c01520a004382040f807903501a4092041,17,0x17b20b0e5f24be3935b2a1e3b94770188b30be393cc438e36170e61789fa8b71⟩,
⟨1458,0x1bab07883841b20d6064030416e0b0054828013008704081f00f2041,18,0xafd9413251a161cbfa17b22f985f24be3935b2a1e3b94770188b1d822e1c9fa8b71⟩,
⟨280,0x37ae178078836416009803c81a80ae041,68,0x1f6e1aa09ad8c5216925700b2b146f19a66070be4819d27662ec07110dfd1bf0505c727967f30be61a42d9040702342ac837b091416e20460b8096a31a3e1514c25984e1f04005cc2f0e8c30b6615c68d93f511d42f78c28984a0a8e01045308b4f13e015806a08de3207e527c3a781120a700250c2c985c1a4054d80550529⟩,
⟨280,0x178078836416009803c81a80ae041,39,0x5ed49c6104e273e505ca878dfd30be3b7c2cb1870023014a429c185930bc3a30c2d98571a364fd408900aa11d42f78c28984a0a8e0250020985c1a4029845a789f00ac03504a4f874f⟩,
⟨280,0xbc036416009803c81a80ae041,62,0xafa15342ca64a34c1993b32fe85f20be48e2226bc37f46fc011a2a1e39087530ab20dec2450770188b13fe61c0b3f8a4d1a4839d82b08c19023040fc6f1949f0e9e2d3c47509bf1a3e3504760852914c22e1c29c185917bc0104c2e0d2030bc616cc2b98513094151c04a13f5022402a84f80560⟩,
⟨282,0xda76c8441210007e83c41d00dc06803041780b0054821c0f2049,19,0x4ebca9a138430665ed4c0d981f28d839b83a29040028c0658705964c1bfa518000b9887⟩,
⟨1031,0x1b4ed9088142f814808003c41d00e106802e01600a904382000fa07403501a00c806102c015c092041,13,0xe6e28de2d70c0e0cc02f6406748270bb01bfa379868d8017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1031,0x1e20d9058026010007903501840ae041,63,0x118802c83ff05b43f1085c17b5303e382482007452c9805180cb0e0e080e3a8876f811a311c37706ec0d111a821514c25984e002e14e0c2c8e8c1a364fd4ba816b82ebc5d44b7f17532cfe61a4c438e4f17bc0104c2e0d202a6c02a8294941730be61c0bab011830bc616cc2b98513094151c04a0112⟩,
⟨1430,0x69b828011c0708304142098040010406e018,16,0x14611241ff85150cb014748fa131b26801514c25984e3094151c00b8538⟩,
⟨1458,0x6c8b58e0fd07083741b20d6,3,0x57a4b0f15f4⟩,
⟨1871,0xda76c872ec14807883841a206802c015c092005,9,0x2b207fe015890f8cd306366164c2e0d20⟩,
⟨2035,0x369db22d6388241fa0f107403841b20d606803041780b0054821c0f2049,4,0x23416c8c2f1536⟩,
⟨2465,0x8003c41d00d006082f016e0b00548280122087,15,0x44948c4946f26bc3e1cc0e17ca2f0a5ec8bd997b42f623f207c113f5⟩,
⟨2641,0xda76c8440a10007903c41d00cf06682e01600a905301c80d4064,6,0xc0e13b328ce38886fe8de6⟩,
⟨2035,0x1bd6d4de5d84122050a403c41c20d906082f016e0b0054828010e079035015c092037,48,0x26bc5f30513981f2770382473710680e8a59300a301961c1c294464b846118a4016406702b207fe26847510edf0fe6344468f831b30b261706900e8c1a364fd4b3f98692a6c505c3a798871c9e617cc38185e30b6005c6a0903f⟩,
⟨1031,0xf106c82c013008003c81a80ae041,58,0x62900a622540ffc28a8edf206c3edca7813222a1e4e9c3f98596293e37082038b870a8a612cc270f82002e14e0c2c8bde008261706900e8c1a364fd42b017502d705d44b7f17532dde5d54b3f98692a6c02a8294941730be61c0bab011830bc616cc2b98513094151c04a0112⟩,
⟨282,0x78836416009803c81a80ae041,41,0x11a0b64543c5bb04070e9e505ca9b0d1f1a823b0429480aa0a8a612cc2700170a70616408917512dfc5d4cc3498871c9e617cc38175602302f78020985c1a406178c2d985730a261282a38094⟩,
⟨1031,0xe8070833c1600a90530280122087,5,0x17852f683ca085c0f6d⟩,
⟨2035,0x369dac70a401c40d005802b8124022005,8,0xb2118c1590d1106366164c2e0d20⟩,
⟨2641,0x1bd6cd1882440a10107083641820b0054828012208704001e40e206a02b8124082037,45,0x13e0ebe379885909db2f6419ecbc186581e501af081f8ea2293e325c7720edf1b84620ca9c95381bbc6138c2c985c1a4035045c380171d18346c9fa97642cfe61a4c438e4f30be61c0c2f185b30ae6144c250f6d⟩,
⟨2644,0xda76a6c1d00e105802a4140091043815c092047,9,0x4072080325c7098bac17603480c2f185b⟩,
⟨2644,0xda76a6c49414807403841600a9050024410e07103401600ae049,11,0x40fc203949f192e37085f38bea033a29506900017⟩,
⟨2754,0xda76a6c2900e907083641600a0048822010e07103401840ae049,20,0x2fd05e046490f281f22597064b8e1317582ec05e0019d17d437606ee8d201a82005cc2f185b⟩,
⟨3061,0x191080030416e0b00548280122087,10,0x9af0f7b2f965ec8bc297832f043e089fa8fb7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<99 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfc01f403e007b00f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e055e00b6016802c805800ae015802a80541f50014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210040 else 0x17c02f4c3e00bc017602e805c8c85017002dc75f80b6016a02d005980b2016202c005780ae015a02b005580a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b009501240244048008f011c0234046008b011402240440087010c0214042008301040204040007f)) else (if page<4 then 0x1f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a8074987e310203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006787f3019c033406600cb0194032406400c7018c031406200c30184030406000bf else (if page<5 then 0x27404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0232045c08b01150228044c088811030e861f40878fca021c469c086810c021604280848108020e0418082810402060404080056601fe03f807e80fc else 0x2f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c061c80af815402bc05740ae015b02b405640ac015702ac0554c3c015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a0013f027c04f409e013b))) else (if page<9 then (if page<7 then 0x36806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c3a7819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c1818203022d180c0073e02fe05f80be896702f805ec0bd0179 else (if page<8 then 0x3e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9037006dc0db01b5 else 0x46808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c10302050408080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fb01f5)) else (if page<10 then 0x4e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825808fc095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235 else (if page<11 then 0x5680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a8274 else 0x5e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b5)))) else (if page<18 then (if page<15 then (if page<13 then 0x6680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f5 else (if page<14 then 0x6e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b0335 else 0x7680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb0375)) else (if page<16 then 0x7e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f88c4003e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b5 else (if page<17 then 0x86810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c205040908101018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f4 else 0x8e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435))) else (if page<21 then (if page<19 then 0x96e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f023d847908f011dc23b0475 else (if page<20 then 0x9ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb099461ec26484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8 else 0xa6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a029385260a4a165829218710a46148829085200a3e147828e851b3118146836105180a2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f8)) else (if page<22 then 0xaf415e42bc05770aec15d42ba05730ae415c451685700ade15b82b6856c0ad615a82b485680ace15942b205620abe15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c0537 else (if page<23 then 0xb7616e82dc85b80b6e16d82da85b40b6616c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c305850b0802502c185820b0216002bf857e0afa15f028c857b else 0xbf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xc7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc else (if page<26 then 0xcf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c else 0xd7a1aec35d06b90d701adc35a86b40d661ac835886b00d5c1ab435606ab0d541aa435406a70a381a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c)) else (if page<28 then 0xdfc1bf437e06fb0df41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd4347037486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0035f86be else (if page<29 then 0xe7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1051d87030e041c0438006ff else 0xefe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f))) else (if page<33 then (if page<31 then 0xf7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c08780 else (if page<32 then 0x10001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c0 else 0x107e20f841e883c107620e841c8838106e207c41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c30ea202c40508091010201c40308051008200c4010801)) else (if page<34 then 0x10fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844108621084208840 else (if page<35 then 0x117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e22184428884110622084408880 else 0x1202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0)))) else (if page<42 then (if page<39 then (if page<37 then 0x1282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a24104818902 else (if page<38 then 0x130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d025984b2896412c625884b0896012be25784ae895c0d6c15804ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a18942 else 0x14a22d104df09bd137813744dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a21340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981)) else (if page<40 then 0x13fe27f84fe89fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf else (if page<41 then 0x14781b0451d0a39147028dc51b0a35146828cc51908ea146228c05178a2e0ac211f47cd0a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a00 else 0x14fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5314a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d))) else (if page<45 then (if page<43 then 0x157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a80 else (if page<44 then 0x15fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de27f05770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5608ac0 else 0x167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b00)) else (if page<47 then (if page<46 then 0x16f02ddc5bb0b7516e82dcc5b9188b16e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a211e85a80b4f169c2d345a60b4b16942d245a40e37168e2d140550118023404485a18b421682024cc428b40 else 0x17702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b79) else (if page<48 then 0x17ee2fd85610bf417e62fc852a0bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb9 else 0x186830cc6190c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d188a310e306460c0c17182c305460a0c13182430446080c0f181c30346061889181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf8)))))) else (if page<74 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then 0x18e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8f80 else (if page<51 then 0x196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c74 else 0x19e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5)) else (if page<53 then 0x1a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e040829480411a3c347468d8d1a1a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf5 else (if page<54 then 0x1ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d34 else 0x1b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d74))) else (if page<58 then (if page<56 then 0x1be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba837486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db4 else (if page<57 then 0x1c6438c47180e2f1c5c38b47160e2b1c5438a47140e270d5e389868c8e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df5 else 0x1ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6c38d471a0e33)) else (if page<59 then 0x1d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e74 else (if page<60 then 0x1de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803af875e8ebc1d763ae875c8eb81d6e3ad875a8eb4 else 0x1e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987920f231e4461e47908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f14053e3c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef5)))) else (if page<67 then (if page<64 then (if page<62 then 0x1ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1e4a3d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f34 else (if page<63 then 0x1f663ec87d88fb01f5e3eb87d68fac1f563ea87d488eb14a43e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f73 else 0x1fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb817ea3edc4d084071f6c3ed435e0fb4)) else (if page<65 then 0x206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c80510092010401c80310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff1 else (if page<66 then 0x20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826188f2096412882490480b0e411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031 else 0x215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240c3b108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f))) else (if page<70 then (if page<68 then 0x21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae else (if page<69 then 0x225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee else 0x22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1132226244c0897912e)) else (if page<72 then (if page<71 then 0x235e46b88d691ac235646a88d491a8234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f else 0x23de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0) else (if page<73 then 0x246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f0 else 0x24e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231))))) else (if page<86 then (if page<80 then (if page<77 then (if page<75 then 0x25604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc9391271 else (if page<76 then 0x25e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b1 else 0x26604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f1)) else (if page<78 then 0x26e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc9991331 else (if page<79 then 0x27604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b91371 else 0x27de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be62089ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b1))) else (if page<83 then (if page<81 then 0x285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c61dca02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f0 else (if page<82 then 0x28da51b0a35920228d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f else 0x295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e)) else (if page<84 then 0x29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae else (if page<85 then 0x2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee else 0x2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f)))) else (if page<92 then (if page<89 then (if page<87 then 0x2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a56702b1959b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f else (if page<88 then 0x2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae else 0x2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff05b22bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee)) else (if page<90 then 0x2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d else (if page<91 then 0x2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d else 0x2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad))) else (if page<95 then (if page<93 then 0x2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed else (if page<94 then 0x2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d else 0x2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d)) else (if page<97 then (if page<96 then 0x2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad else 0x305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed) else (if page<98 then 0x30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d else 0x30e061bcc37186d))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 4, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43297]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6276) : wantedMask i=outRhs i := by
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
  · by_cases hh74 : i<4736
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
          · by_cases hh72 : i<4608
            · by_cases hh71 : i<4544
              · have h := outPg4480 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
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
    · by_cases hh86 : i<5504
      · by_cases hh80 : i<5120
        · by_cases hh77 : i<4928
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
          · by_cases hh78 : i<4992
            · have h := outPg4928 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases hh79 : i<5056
              · have h := outPg4992 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := outPg5056 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
        · by_cases hh83 : i<5312
          · by_cases hh81 : i<5184
            · have h := outPg5120 ⟨i-5120,by omega⟩
              rw [show 5120+(i-5120)=i by omega] at h
              exact h
            · by_cases hh82 : i<5248
              · have h := outPg5184 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := outPg5248 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
          · by_cases hh84 : i<5376
            · have h := outPg5312 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases hh85 : i<5440
              · have h := outPg5376 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := outPg5440 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
      · by_cases hh92 : i<5888
        · by_cases hh89 : i<5696
          · by_cases hh87 : i<5568
            · have h := outPg5504 ⟨i-5504,by omega⟩
              rw [show 5504+(i-5504)=i by omega] at h
              exact h
            · by_cases hh88 : i<5632
              · have h := outPg5568 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg5632 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
          · by_cases hh90 : i<5760
            · have h := outPg5696 ⟨i-5696,by omega⟩
              rw [show 5696+(i-5696)=i by omega] at h
              exact h
            · by_cases hh91 : i<5824
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := outPg5824 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
        · by_cases hh95 : i<6080
          · by_cases hh93 : i<5952
            · have h := outPg5888 ⟨i-5888,by omega⟩
              rw [show 5888+(i-5888)=i by omega] at h
              exact h
            · by_cases hh94 : i<6016
              · have h := outPg5952 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
          · by_cases hh97 : i<6208
            · by_cases hh96 : i<6144
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases hh98 : i<6272
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6257, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank42733) j)) : ∀ i<6276, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
