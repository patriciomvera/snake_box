import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<100 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2f8502bb01c10619050532dc0201cd0205030710080402e933b40c022c300f0a07020e0b041c0f11030d0f060332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a010703bc042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a938040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,525) else (if page<2 then (0x5b019d329b7c11180603019f2138030501c0201807080705070133c618474004023c0102039d300c03240502328c08670303202002021c0102300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c030020501af30110f031e060230a102bb01801f10410603318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d03150702019f182028040301c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090204872f8503b3231d1430070303c4041c190c050230e002cb20510f07290703018732ff38019f09110e082109042f8501eb04400c307f0901030420100f0903051100,553) else (0x37241b0a0e0c0603019f1c41030401c01b21030401c0201c03040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510040331863b040801991c0c070301c01b210309050301c11f180705030c070101c020100304019f2127090f0503080425110709030c03090a0101e02f32a5570801910843080201e01008073c0502380102202002021801023001031010020208010233e5091728030185060331c604170918070f79080333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a19050633f9300186013018060410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f050201c0200f10030c05050800,526))) else (if page<4 then (0x410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0802100f11270b0232ac245b2008193f0a080331b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c35030436e605300f1c050233fb300801c7040301af08093f040301e333c620205009112e080301cf210b042005032d33f901b73018050303a201300a0e050332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060236ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c240c0c050700,601) else (if page<5 then (0x601f03060b0c21070332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f2805022e2d33af01803e061427080201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120236d7071110012e06032d33fb01b73018050333ac097603020211070301c0011f010e05032d35ae45030436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0336ef1001070729060301b501cb318a3e126e19070402d0318a01cf0821050301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001022f85028b01ff090107100b08020810050300,594) else (0x3ad30ce3017100801a0070230a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c2006021f01402830050332f003a64107142406032f8502b30180030531b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070136de1809030c2c060201bb140c240402038c0441060e07060236da250335040336e313090314210318050900,586)))) else (if page<9 then (if page<7 then (0x35a9083860040331924f10150338060333a34c030c10180602028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d33f25a1c09060333d1220278040f060236de010603941d020536e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20083d1b060231865b200838061a0702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e9404128060232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201b43293441b1205022f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050600,591) else (if page<8 then (0xa160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c07020291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f5c060102b343020402db1b3d41040201b632fc2040180f13070202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd1453245006012e2d30fc03b33806064f080133a31812025a18040849090136da150318040236e31309030805020708030603150307025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c44050700,610) else (0x180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d06010180311106080a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100806010181060800,343))) else (if page<10 then (0x2b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03d50807050407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f080201c0011f18040401c02117070403018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00,606) else (if page<11 then (0x36d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721060101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e09035b34ab0801c0040433df01dd020601a7080623040501af30081104044e2b0190030501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c142106022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a8100a0e050332d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070204872f8503cb3f1110060332f004aa0d070907060235f6562a2a180611080800,568) else (0x2a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030138082003012d31f11302ab09110f12170106080a5e0e03400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e01071208071928080a00,421))))) else (if page<18 then (if page<15 then (if page<13 then (0x4a6010104a20101049201010180010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060130a1028b5048101f070a27370a0103860d010202033030080101e3018830a1028b5f1820111f11270a2d0d0131f3120e3e3a05023289201d5407260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e33030435b1290205339f38018621040501c01f020536ef10080712050401c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0101e0130507052b060233ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a0408070a0800,483) else (if page<14 then (0x18060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050201e3018830a1028b500f05132d03081811081f1109110302fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd0b0200,526) else (0x18060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e0301400808030131c6011a03061906030f760a02043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e0701027e6010020d09380c0900,410))) else (if page<16 then (0x30a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea40018904022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230a1028b01992046090808080f0a0230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0e0800,425) else (if page<17 then (0x36eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af010340010320080202020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601022f31b9018003012f851a0380081f05022f8502d90a102f100f070231d3250b151b04050a7a090131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa08137605012eef02ea404604022eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060132f43865540707190701019e2f85038a100189050202be32f31807023f71070230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11100800,540) else (0x339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f09013709022f8501eb0180601f0903062f090233946d13601f03150703018060071805132907022e5b5b02a52ebb02e640290e0a1f081b06180f0201b632dc1e0a0e11120e101227300c036e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030101c00f30030533ae29018f2003061b070230df03d10408070c0c110800,483)))) else (if page<21 then (if page<19 then (0x32fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b0133ef0140410311270702038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f070310100202339d01020c09100f0d2313250d03400e0120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f020333980104329118370303019d2f8603ad022b4020110800,507) else (if page<20 then (0x180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b221070502018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37041410140600,465) else (0x2eac03a31027040303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c0509014001032001030204040301201e020238080202308502a701800679111007080201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a21160a00,426))) else (if page<23 then (if page<22 then (0x1c1010501c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106719180700,528) else (0x2f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020432f5304f1f040335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f131628060132be0e03773927060132ac01b0103f03020221080133ae06126f0402400102082002010232cf01807807110e2208022f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020130a102b33711072018500b1d0a0134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808190400,443)) else (if page<24 then (0x180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020434d43503091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d7790807090741080134af1301870302028e2f32f5306f05025a33864050040233c60e3248081840190800,413) else (0x4001032002021d04003286010231dd01022d31db018003012ef102d92018077d06012ef102d50438070503308601e0220304308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f030501806f10060338060230fa01802503183f061b051b0a00,456)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x35af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f0303202002030132bd6f110f044d1f093809020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd28077305012f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03f020501fe0105040810060134ae03100f0401039023084f2003060102f302050f08100a4c021008021e0d00018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b040304390601200103040838030120010304100202020e020208083003014001020420020136d703221d031e060131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c0902038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a0711021d0700,500) else (if page<27 then (0x2ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042d33b13801804711081f09010e090f0a460f0402ed30c0020282040203313f400a042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a131238070433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132f003e70721171109070801308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d231f080135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060230a1028b01c03f040501c11e020635ab0201801b20050408111f0a00,528) else (0x180010340100202020e0202040c020208081003011338107004023384084007090801461907210b0002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e601800f0838111f0901370a010180601f03020c060201eb01e01f060b050203d92f8502b21b021c601f0909030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06022f8501eb0180601f090907030180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac01804708300502018831d802da1017691f2108010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac01804708350503432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f0808317f0603018041023c0a0502018040013e040433b301ff212136103007040180411e20050517070135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c4738040301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c03f090810200800,606))) else (if page<29 then (0x712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e03010180010320043c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a040230a102ea18206805024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b80908460402404002022f850104432eac03ea030330a3039a08480403020437030332880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a10210300,386) else (if page<30 then (0x33ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c060202cd3e0503300a0e070201af12020501b70a300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f8503bb2f40210500,433) else (0x370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f05027032a0043803040807490403110c0230100202300e0202380802023801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120260700,398)))) else (if page<34 then (if page<32 then (0x36a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b040240010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e0301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233b209710612280600,495) else (if page<33 then (0x8043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f0701039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f182004022d33a901f807051c171808014001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d0712300707290700,471) else (0xc040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110043c290400,399))) else (if page<35 then (0x4330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c01023010042d0400,422) else (if page<36 then (0x34a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c31900180471831060132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c05025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d07012ef102a138080f0918070f0326180c0231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040234a5021b682117060201ff030607110f060202e833f60810180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f0a07300700,643) else (0x33c4010333ae01042eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac350505174817100801038b18181f310f0601018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808310400,419))))) else (if page<43 then (if page<40 then (if page<38 then (0x1b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f40310500,546) else (if page<39 then (0x2f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a210f51360800,523) else (0x34b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050230a1028b280878084f0702339640191602081f07022d33a50601f9060813070301fe010e0a091d060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d0205370900,552))) else (if page<41 then (0x1f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060233ef070f10040301885b32cf7a02047807110e110b02019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c0202101060030102b11c1c0401130407055d0a01348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070102bd48070b2629060135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab0870161221370700,512) else (if page<42 then (0x1807c03030301807e020401fc02012120050101b432ca0202201306013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f380800,496) else (0x31ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e230ff02ce030503090e0a0f1130011e0322100101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070101fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030135d52020460b062f070101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc0201413a0600,515)))) else (if page<46 then (if page<44 then (0x30f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c021f031d0a07100111070902019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b348282021070133d01107060317071a02033b0b0233c93f111003043907020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e0800,603) else (if page<45 then (0x35af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a050301ff0503190f050203d930d90180030531a831080199040301f90611110e08060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09270602019d3091180e01b20e110807110a032e338f081851400600,538) else (0x32e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff018a7503010d2b080135d80677200402021e0202041c020208180202101020030134b2101769040234b21017313805022d33c901ff090305301f08190a0201b630a1028a5127500604018901b630a1028b5f1820102007120b0201b630a102db272030060502ea30a1028b500f18060830a1028b500f0414210f20070a081f0d0101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c70030431cd01fc0f0c04441d0721090234a7040182030301fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050234b3010601e332cf018602770f12011609012d35b90f0702083007080a060819060415100103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc030903150f0c410800,561))) else (if page<48 then (if page<47 then (0x180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a937290707092749080101b534a50477040201e333cf086f0402018934a905135f050203060a0937284007015b34b60864023e060135b218020403105f04040202023c410400,367) else (0x200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a7080642570602470a00,422)) else (if page<49 then (0x180010103d931e101870302019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030134a220018018040130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100103080808490400,372) else (0x10100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011909035b33c7030c090c0606030c1124400d0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea10572e060132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b0400,528))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x4b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09015b34e60407090501200103040808030131d501e0100f410116200802600103041c044d0400,443) else (if page<52 then (0x39b01040397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b03030204570303100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f0400,334) else (0x1fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050134cc1c040756050001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f30201800301038d04030c15050104030b0103120601039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0233f403041807020b1102030a1023240e0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e180402540500,387))) else (if page<54 then (0x1c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01804808100f1003060b012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401411f02022eef02b33d43081722070106022003011c0101411f0f1304010801030210100301180741370a570600,398) else (if page<55 then (0x1f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090201a001901f090f19100f0803011e0901073007080a09021f050c010e0a170111070a0231d01f0504082709070f030a025b319702c80e1138090127090134c20103135a26030135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030101e50a0907303906021b02d82240210502319902be1811380a17070232eb0e3249040301ff0302040810060135a90f314908050333de09680602060a070135ca67070108090601045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e105c06002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104012eef02ea40103605017c040202020220030118010135af7c0f0c0a5b0600,462) else (0x20e0202040c0202080810030108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e090404300802018601ff06030f29060203110b0903050c24080201e31c0903050f06031404060b0708210702030319090305141c080206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070230a102cb1f181917060308090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a011f0302043807030e2809010711070903050711181927600c00,558)))) else (if page<59 then (if page<57 then (0x1e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012201bd2302040811142a09011f2003020408110203090306270d012d018834a5047720060102021c030135ab027b0804020206020204041803012810610300,354) else (if page<58 then (0x31e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f06012e01e033bb10291728070132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808020203940701080401100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180650200,416) else (0x34d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104012ed803914603010801010401010273020001e134d50201358d01022d358b0180030101b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104005b34df020234b301025b34b1020201e333d7018003015b34aa020301e333ce1079040135ba602003015b34ba71030232eb0e122049080601018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04006b01002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d901800e6a0500,406))) else (if page<60 then (0x35aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333ce18070161060101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c41060233e607014021050134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d080234b1180a070f0a07180a0f780b00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff730200,487) else (if page<61 then (0x1f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c251f170501038215020101c1071110380706023f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e030235a820204304025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a10667b0600,469) else (0x2c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac07180238050401c0013703042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080220010707050b050c08022d2f2d31ff01d709100f080430891b1b02b6120709040b380a032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050301b101e2020802ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122108060602028901087901c02e030707050c0e021e0208071f0a0302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e014101860600,525))))) else (if page<68 then (if page<65 then (if page<63 then (0x33c907210f110117070f09027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060502b70718030631a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f010a019907070a1005052d3388019c040711090f11300a02010e09010f08071908035b34a1030903090c0c07050a0a280d02319902be1802080720070331f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c00206018801b60a3004050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a35050507070901170101870b00,504) else (if page<64 then (0x2d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a0201b709013e0403510291100f30050301af121f030431d0281703070717070330bc02be12030832fa0a0806020f2010080302ac210137040402b7071107020f29070402d9082003051802170305018d0401cb040d10060402e120070305308a01c0200804030907080302ca201f22040402ca3f070307110604100f3803051220060106050301d70a1a030408019f102021050502ca3f0a170304060302d90804200c04060402ca460307110505019401c0042c010303070302b423020b131a060532fa1206020f0f110905020a031a1f05010805021001d010080a0706032e070a0230cf02c60e0f0e0313070303890203051703040305090201ac102908100705030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f050332fa29080a07070907080903200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0232f002070509110703130a13130c0202c9100f110807100f0301870a00,531) else (0x1b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602060204110404050304030e1f030f080107070a1f121e06030185019f07183a0504019f2237030407111335040401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050302be010a03031506040401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070330bf02b1090e19020420080332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013703042f8502d911180405081c0c1907050301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030407073103070e060401913f0a030604060707090f060201c31a020501bd0a160a18050301af1120070a050301c0200717010e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d6030709070307031902b1201f2101020c0a01870a00,536))) else (if page<66 then (0x1cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030330b8019f1917040401c0010e29040302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402c938020502b3013903061001b030030601e92002061001db0508040502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040302ca0f111f180a060301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a0721080201b718260a04040711010f1a07051c0f01870a00,425) else (if page<67 then (0x2b8081021090e060202bd100206110e0208071906032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c110304030c09030920040808032d32f901df030531c401b60a1f04050a0e020807120604070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e23060208030a100f110f07032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060101a31d020504030a10040502a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040402c9070829040432a101df19030432a101c03008040401c0310707101201870700,493) else (0x19d2eeb1b02cb0f090d1a09180a03019101ac142803050f070232fb1106110f0a0709050a0a0231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060107110709010818070202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f08024f01b0220e12050301b728080a040302b1070831090e2201870800,536)))) else (if page<71 then (if page<69 then (0x1b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a50711102805033a4e01aa07050a122608030291010f0807190603018901b530bc018801b601390704019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d070201e3028d432ec70830025e019f300a041b02d1120703021329080331d501b3019f4104042f8501a201b007182206042f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180901880900,576) else (if page<70 then (0x1e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f1807025101f9030408111f210803029107090f191006030e29080302040f090f090202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204033e01880800,433) else (0x1bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b24050401dd0a18030301be40020401e0071701060e060102bc23081601070d070101e01e01090b0501019f1041030301c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020407240c03040289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b011507010711200a0e10060202bc1d020401e107111038070f018a0800,484))) else (if page<73 then (if page<72 then (0x1c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e103111020050401c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a1814018b0600,406) else (0x2043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030102e23e020220200202201e020230010310100202300103100e020202c30a030b1c0d050208020a0101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2003050183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d0101c0031d030d0f0602141d0b05030c0602019d30b30201be021b210102030903018e0d00101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420018d0300,402)) else (if page<74 then (0x206020204010302a4301d030418060131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e3100305071910080201c03f0505080f0f070140010320020e030102c0300c0309070602400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f07021018020230a102ea182004032f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050202b81f021e1f0208070104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050102a4030c10250b03020c030d0b0101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310043c018f0400,463) else (0x2b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e0208071801910800,416)))))) else (if page<87 then (if page<81 then (if page<78 then (if page<76 then (0x20404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc180403113001940700,417) else (if page<77 then (0x2af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b50103201808030140010320040401970400,442) else (0x818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2023f0201041d070102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030120010308010333ef010401b53393020402af180110040202b00304071a0f0602020e020204010302b00721030402bc0f0904030c3001990800,370))) else (if page<79 then (0x1c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301020f0211050301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc0309182105020401020220019b0300,437) else (if page<80 then (0x8083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c10019e0700,453) else (0x2a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002ad0309030502ad080403180425070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b00c0305070c10190c090101a903090c03102809080101c0012f0107070602010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3001a10400,382)))) else (if page<84 then (if page<82 then (0x1fd07130e04030f04029d071f050431d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a0901a60800,428) else (if page<83 then (0x703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011200f01a90700,422) else (0x1ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070232b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c1507190301ad0800,422))) else (if page<85 then (0x1fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202012501f801060502013908020501050c070320060101b70a0003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e0504182001b00700,436) else (if page<86 then (0x3c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c1010601a90702055b31cf01f80106110e0703019907070a07070220080101f807050c11050202b007070a10011f070102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c10106030513200601b80a000602400301080103021030030102a4021303022501f8030411042d070132ab01f80711040332ab01f807070a10060201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a20060102130a061d050101fb04030e27050201ff05011b1d050202041805011a060232ab01ff070a0709060301e404180504050302b7070a070702170a0801083802023e020801b70400,487) else (0x38a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b0218090101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032006015101f905030216070306080f0b0101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba0900,466))))) else (if page<93 then (if page<90 then (if page<88 then (0x10100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201fc030c1c080c060101ff0819030c0801c10700,370) else (if page<89 then (0x20010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020234a7010433d001045b33ce1f030302b70718030333e8010402ab11070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e0208030110040401c70400,313) else (0x33ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030910140601101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc0700,345))) else (if page<91 then (0x102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050133ca1e020302a20d11020b050102b11805060401349c01022d33f1020234c6040201d40400,355) else (if page<92 then (0x2d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1001dc0600,328) else (0x282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa080801e90500,307)))) else (if page<96 then (if page<94 then (0x1c302c1020001d5010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb02990200,278) else (if page<95 then (0x1a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c702c10200,280) else (0x18f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a702e10200,278))) else (if page<98 then (if page<97 then (0x18201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c010101970101019303890200019303810200,273) else (0x6101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a0101018503a70200,222)) else (if page<99 then (0x2901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d10200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d03fb0200,275)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6400 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6400, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨814,0x3645a6c12583c019207903901a00c0041,68,0x2b3a3c447468e7806d835e043e0d35240055e47bc18c41f8e46047b41823312a62646a70de81b902dd85be8f1d0d041e3c313065f06ca2d9894d006f08501d5c15180d32eda2d9c99593481f6a0cb840381570fe22da01a118e931d863c45b691b626d400687a298d831b435e46c516bc31c42a08552159231c229a45b50e86⟩,
⟨869,0x34d824b078038419209904881e40e4069,21,0xd35106a3de06bc0ff3304621407d08eb1109c1f5494d16bc1b1439ac7da8f4526904cacc708e86⟩,
⟨869,0x3645a6c12583c019209903c81c80c0041,19,0x3ac4428084e0fe22da43718457093c10a01b28b6d172e6360c6d18e11dda2da81970e86⟩,
⟨2101,0x34d824b078026012007903801a408200a,17,0xb591ad85d1814118ff08ec0b5874d8428236c4da855218d80ac6636839298e1⟩,
⟨2918,0x34d80e806d03401740a004d8244110028,7,0x61107aa0f8429061f903f88f45⟩,
⟨814,0x1b22d36092c1e00c903c81c80c0041,33,0x1481ad81b00420080716cc4a6893e0fb0106a1b8839283651cd60cb85b5034231d263b0c788b6d172e46d89b5001a1e8a6368b5e1592154863845348e86⟩,
⟨869,0x1a6c12583c01a00a004c024411007903981a408200a,30,0x6b6017505045d1834e98ff0cca39d825f82d910ac201c0ab8b661cd64da85cb96bc2b242a905348eba1d821c9407f856331b4638400d0e86⟩,
⟨812,0xdebebd34d824b070832413009103c81a008200a,12,0xb2a0cb004417852eda5d1800d0aa40ac66368c70929a⟩,
⟨869,0xd7a69b04960f0070832413009103c81cc08200a,19,0x5f94bc08a630dc42dd873c18ff06580d9494d127c1f602e5c7a28a691d821c94c708e86⟩,
⟨1429,0xd3603000f207303881a0082020,6,0xbf2978114c61b885bb0a69⟩,
⟨2919,0x1a6c12583c01c20c904c02400f2073034018008200a,67,0x5234c4a11261ba644dcb3210d12cb633e4a138c5610f8026044290a5012015d078c14830a1e26ac4d60d710c4c18f45bf0f1d011009844f38b590220014478b02822f0a5db4ba317390d9463fc73b05950bc046d89b50f4531c42a08ac90a691d743b0439280ff003445385cb82d60ac611d821418d831b42a90c708e86⟩,
⟨869,0xd7a69b04960f00708324130079039818008200a,50,0x1030fd9214a065465f1530135831dc249849a0a5210dc02882612e6c5d086b887f12f045e0413988560dc42dd841a8e6b16ce11d816b114e08500d9407f87250ac62e5c7a28aa400360068c6c18da31c23bb45348eb31d683ad47608ebc⟩,
⟨2101,0x34d824b07903a01b00a9050026411008003c81d00c005602a0120082020,25,0x54713e25ec4bc217810d8025c84a3111a22f8520c8db136a1e8a5af06c50a8215485648c6b98d831b4638453485cb⟩,
⟨2101,0x6c874d824b07903c01b00a004c822010007903a01a40c005602a0120082020,13,0x18ff2f0a39d83600856100e1fc441a8aa431c229a47358e86⟩,
⟨2919,0xd36092c1e00e8070832413208103981c008203801b80a404000a,36,0x25343e84214117906081df8967078a0c7a21a455a0650110a12fc08091b626d45af0c6c18da1f6a3d149a4176d2ef45e14c7f8e761d743b040ab801a100e2a90c708e86⟩,
⟨2920,0xd3603fc1fa0f207403841b40c904c82280c0036,10,0x7d0917e1bda26ac4d60fb51e8a4d2099598e1⟩,
⟨1061,0x3645a6c12583c01920790348180082020,50,0xa98044b1bda2518839042522f8520c3f88b6716d05ce478898ff1e3039d85bf0b7616fa20d461f91b626d45648c6b98d831b429a46940d441d743acc7608fb51e8a4d209958365065c35e46c516bc068463a4c7618f116da63847358e86⟩,
⟨1061,0x1b22d36092c1e00c903c81a40c0041,46,0x27c068a0a525de833a89ab221e63fc3a8117e304639d87d0885625341fc4214072708ae109473591b626d46360c6d0a691d743ad04b00ec11f6a3d149a4132b06ca0cb86bc8d8a2d780d08c7498ec31e22db4c708e86⟩,
⟨2101,0x8003c81cc0d0060024010406e0300148060014005,18,0x25f032900e81e282a382a30eae5eccbb517e72fcc5f905318a691a5035100ab8e86⟩,
⟨2885,0x34d80f007083681b00d004c824410207903981a00c005a02080c0052021,16,0x54601d0bb684bf168a2dd83818f4514d23510c7d0ec2265663840ab801a⟩,
⟨1831,0x358da6c12583c01c20c904c81e40e6068030010404200a,49,0xc7b18aa23cc65f165b03f23d443ab8e7820de4114bec976a2ec263fc4d589ac2fcc5f8cbf4883514c62d14403815725341fc4214072708ae30fcb5e0aa41b14006c00d18d831b429a475d0eb51d82172c7da8f4526904cacc708e86⟩,
⟨2101,0x69b02000ff07e83c81c20c904c82280c0036,15,0x5a10b468de91bd06264c0f917e20de37b44d589ac1e8a4d2099598e1⟩,
⟨2885,0x10007f83f41e40e1068032416e0a004c822810e060,9,0x16842d1a37a46f41899303e45f88379348⟩,
⟨2919,0x33210007f83f41e40e106c0340140060,7,0x5a10b468de91bd06258c10181f⟩,
⟨2101,0xd3604d82000ff07e83c81c20d006482641140760300104070032,14,0x34504f80cea14a47b7110f16ce2d147da8f4526904cacc708835⟩,
⟨869,0xd9169b04960f006481e40c0041,54,0xa47844b22fc112823b1530085037b494d0cf9106a3c607888b7e16fa3c7453197e92ef45ce4c7f8e760b2a1c9c212932b26900d9475e0ec112c03ad075d032e14d20d08c7498ec31e22db45cb91b626d43d14c6c18da15042a90ac90d791b145af0c708e86⟩,
⟨1061,0x3645a6c12588c02200f206482dc13206002800c0040011,9,0x148f089611287a296bc15042a90ac918e1⟩,
⟨1099,0xd9169b04960e106c034419209903c01cc0c0041,37,0x15660d8258c8772978331fe5cdcb9c842522fc41bc99989b52a6026b077a8eb51d7446d89b50f452d784cac67c961224ac596cb0a049e08ae11d8214129a31b0636855218e1⟩,
⟨1061,0xd9169b04960f207803601a20c905b82640c0041,42,0x7c807f12adc036c7d60e842c643ac073c0ee52ed263fcb9a9739308a1094c5e1821303c45f88379333236c4da800d0fb51e8a4cac67c849e08ae11d8214129a31b0636855218e108960d945b68e86⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1831,0x1baad90e7404960fb07903841b00c904c821c0f0072,17,0x16d72b0a3e5c7cb1635223462fc74213381ef23ac077296bc2b243ed49958e86⟩,
⟨968,0x6c8b4d824b07903c01b00d106482640c0041,55,0x1ae83450e700cea55987a6111a1e3a0f201f38f91291e419c98d948310c01ab4053044a2f0a5ce4c7f8727136a3bd4b0c89ab2a6010949b50b9700345af054115921f6a3d149958cf92c24596cb0a049e08ae11d8214129a31b0636855218e108960d945b68e86⟩,
⟨968,0x3645a6c12583c01b00d106482640c0041,8,0x2a6058645f41714079030fc5b68365⟩,
⟨1061,0x1bd7d36092c3c00e106c034019a0a0030010406e011,12,0x1e3a37a035680eb08ec115c00d18da15486384ba99785⟩,
⟨1061,0x37afa6c133092c3c019007d03841b00d00668324132068030010406e026,13,0x77b128c499820f8428084a5db4c6c18da1f6a3d1499598e1⟩,
⟨1061,0xd36092c1e60f007083601a00c904c81e00c0041,42,0x20f945108d2512c3fb8be61cf03b94c7f84252bd239ac89d9144312c61b0c0b186030786080c10981f303c443c85510490f5226aca980be517d05c68b8a16f72dde5a3c61f8fb51e8a4cacc708e86⟩,
⟨1099,0x8901c20cd06482e814009d04c8244114087,8,0x23383f5095790f1259c3ed4c0a982c⟩,
⟨1831,0x37559d012588901e40e106c034019a0c904c821c0f0010,29,0xd3521a435e07b694511dca46707d192003046438c8290fd226d6112c6a70422304c60548db136a2d7856486c50fb5265610a0c6c18da⟩,
⟨1831,0x1baace8092c1e40e106c034019a0c904c821c0f0010,12,0x2bc244ecb3d104b1ef0443cc3598200e4e5af07da932b⟩,
⟨2101,0x6eab4d824b11283c81c20d806803241800b604c82440f0060,51,0x4f0490f18542d904668c098de723dc43d86e40f5921c05bc86a7063d2dce34d4af295f20c9244ec8810e831af04b5cabc967a0cea3f5c824904b1dce3b9488d0f781edc443c7bc986b304046d89b518da2d7856486c50fb51e8a4cacc708e86⟩,
⟨2920,0xdd567404961980c803841b00c904c824410e078,14,0x69a8d781a9c3b947e713381fae44687bc110f2d7836287da932b⟩,
⟨2101,0x3755a6c12583c81c20d806803241800b604c81e00c0010,34,0xaf495f42276434869a8d2b1af034107728d4e1f463e84c3618601eac608cc10981f303c2da0c0a88350e4e10a09b516bc2b243628c6c18da1f6a3d1499598e1⟩,
⟨2920,0x3e41e40da06c03401920ba050026c132087,4,0x1ed04ce07d18fb5⟩,
⟨2101,0x1baad36092c1e40e106c03401920c005b02640f0060,10,0x24f0ee5106a2da099595922d7863847a2936a⟩,
⟨2921,0x35e424b11883601a00a004c8244110087,5,0xd351a9c3de07f99823⟩,
⟨2922,0xd36092c4601980a003c81c20d8068032413206002080f0070030,18,0x6f40f1d2be41a0889d967d0cea412c7bc0f6e221e5af07da8f4526566384c371899⟩,
⟨2921,0x3641a6c12585002500f207083601a00c904c8180082037,42,0x10010d20ab434d46a70fce302c6084c0f0b6a1fa8221445088690f141ea43ab8e6b1f422da440381570fe249982140d78093c5af06c5001b00346360c6d0a82154856482e58fb51e8a4cacc7089b5⟩,
⟨2922,0x1bd7d90e9b04600f807903681b00d006482200f007102080e806e030,23,0x3a107570e2b09840db4442806f00e821a415181570f1a1e283f8877b291e39ac7d0801a1e8a26d4bb68e86⟩,
⟨3528,0xdebebd34d824b0c803841ac0c904f027413208e04681c40c004101f00f0070024,25,0xc7706e634cc43e0d4e23dc43c46e4071b1e3a1ad034118e215042a90ac90fb51e8a4cacbc28940172e19d4c7083a3⟩,
⟨2101,0x1af4d36092c1e00e106c03401920b604c81e00c0041,50,0x3c5086909de22144af8dc823a63c44464068a02ae4dac33a8fd70a524b5c3f88f781edc443c7b4131b305e60a4c0c182316d425007380b692f0a5de8bb698ff106a26d44d58b9700342a907da8b68084a4cacac916bc31c23d149b50e86⟩,
⟨2921,0x6f5f4d824b11803c01c20d80680324132078030010406e030,16,0x16d439c05b48aa41f6a2da0212932b2b245af0c708f4526d45db4bc28e86⟩,
⟨2922,0x1babd3667f01c20d804c824411404101e80e8052027,9,0x78f277a18f47888650156e636899598e1⟩,
⟨1099,0xdebec874d826612583e01e40f007483841b00c905b82640f0041,51,0x3c60b220b7b16f0112c341136b0cea0bd87420eae09842da87380ee52d786388541159230406090c0f17850eae01d0151882002ae596c7a8842801a85db44038aa41cd61fc4a47917e236c4da800d18d831b43ed4837932b31c241147a28e86⟩,
⟨1099,0x1bd7d36092c1e00e106c03401920b704c81e00c0041,49,0x14ad24543f5010010d21a5634d46820d78089626b05b48d4e1eac1ea4214075701a85db46c5001b31b063685b41592208a3dd47da981e304041bc735882002ae006840387f1291e41c899996bc1e8a10948bf132b236c4da855218e1⟩,
⟨968,0x1b22d36092c1e00d806482640c0041,42,0xaf495f4227643486958d351a0835387ab0727085035e024f0ee531fe112cc371864303c41c87ba917e20de4ccc41a8b68084a0f209958fb516da46d89b50f452b246360c6d0d791b145af0c708365⟩,
⟨1061,0xd9069b049623007c03c01c20d806482800f0060020808003200a,43,0x5a6c78b8de916f03c7469a8e7c0d800c1877397812e8863fcbb4976b0616201c04407f1291e39ac7d098991e8a2a902ce00ff00345c686bc0d8a2d78108c8db136a253410a024f18d831b463847750e86⟩,
⟨1099,0xdeb6df34d824b11883e01e00e106c035c1a00a004c0244110078030015408200a,54,0x8ed13bd298e53089b5919f1fa43f506f490e32d360e8c7880f1700402ddc5bc0f1d17621b0002997812e885da4bb59768010639f042a8ee731fe46d8392859c01fe3ba8c0c1829128c055c00d02d90fc83d685410aa42b245af09b50f450ac66368c708e86⟩,
⟨1061,0x3641a6c12583e01e00e106c032414009803c018008200a,55,0x37a09de98970c7a3c44c360650156e450478e86b410aa39ac14101e906165e1422590d21a6a341016c81571a9c1f904a30f5a084a3ab85cb8f4500362a0855215920e4a167007f856300343b04b8d0d781b145af021191b626d44a68214049e31b06368c708e86⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1099,0x6f5f4d824b07c83601a00c90630220082030014808003200a,29,0x15342ad626acc5d850830da61a8c34866522823c7435a0e6b04c20a080f4830b2f0a5d185cb96bc2b24638400d859c01fe055c00d02d9⟩,
⟨1666,0x7e03c010007c83a01c20d806b8340140060,3,0x5a706f496a4⟩,
⟨679,0x1bd6dd4ec834d80f907083601ae0c9060028013008803481800aa04101800a4040008,33,0xaac1a3c38d0bf88e3e156e014c15397801e201af436096d61e3a1a08c4b98bb30d861b48a08e6b0b38158c94d0428093c6360c6d18e102ae00688690f45⟩,
⟨679,0x1b20d36092c1e00e106c032414009803c018008200a,67,0x47686f413bd1e202adc2b814c729844dac33a88a1233e3f487ea10e3074600805d886c100a65e04ba217692ed65da004182a7089643486980d351a080b640ab8d4e084c1f904a30f5a305260607d184252534108c2140d78093c5c687608b97236c4da87a296bc1b1463605410aa42b241c942ce00ff0ac66368c70801a⟩,
⟨1061,0x1bd6dd4e9b049614007c83841b00d706803241400710300104070020,22,0xb6d962c2c5445047d9986b25e26258c4a0de92d425a6c78b8b780d801b044a018e1172e5a808690f45⟩,
⟨1831,0x6eab643a6c125856025011807c83c81c20d8068032418c0a004c01e00d006002b010406000a,36,0x12ea26ac284056f04c234785ed02d603401098c3498530faa42f48a08fa3226e3b587dc14830106022061f8b97236c4da87a296bc15481c942ce00ff0ac66368c70801a⟩,
⟨2101,0x34d824b0be056023011004c024010007d03c01c40d206002b012008200a,14,0x6790aa704bc2f6816b01a008500068c6c056331b41c94c708ab7⟩,
⟨2101,0x37adba9d36092c41a2050be04402020f907083601920a004c01e00e2069030015808200a,25,0xe1a098020fc15682d902ae1f5441a8ab71e205b5878e8c3f1e8a167007f856331b4638400d17692e845ec47358e86⟩,
⟨2921,0x39210007c83a01c20d806b8340140060,5,0x682312e62ecc36186d⟩,
⟨1481,0x1a6c0648300112019,3,0x3ec02e48f45⟩,
⟨1061,0x1bd6dd4e9b04961c907c83a01c20d806b83401920a805002600f0071030015808200a,18,0x41a80882e6c5da4bf897822f025e00bbf8b69084a006855207250b38158cc6d18e1⟩,
⟨2921,0xcd1083413007803001580a804801c00a4040005,4,0x17b40524bd89742⟩,
⟨2922,0x6f5b753a6c12587801f20e106c03541a00a004c01e00e206002b0120082029,17,0xf102d1a2ddc6f406c00d825e045b48d2b00341c942ce056331b42500c708b97⟩,
⟨3528,0x6f5b753a6c12583e41d00e106c03401920c60500260122078038818008200a,30,0xa28944b17ca2fa0b7b967816d410946a718971eb46104430186c30d261b83ea9141187e4da87a296bc15042a90ac905c90ac66368c708b97⟩,
⟨1061,0xdeb6ea74d824b07c83a01c20d8068032418c0a004c01e00e206002b010405200a,21,0x6a108d259e02128b6a10c030fcb5e072530d210a06e418d8312e61b08a085c90ac66368c708b97⟩,
⟨1061,0x6f5b643a6c12583e41d00e106c03401920c605002600f0071030015808200a,35,0x20d439397362f625da4bf897822f025e00bbf86bd0d825b5878e956b2270520c3f884252d781c942ce18f631fe2500c34986a317661b48a085c90ac66368c708b97⟩,
⟨1061,0x1bd6d36092c1f20f007403841b00d0064831814009803c018008200a,32,0x58c59e0a35808b1a9635386a7842505ac10a0c34986e1b90450400d16bc31b02a0855215920e4a16702e4856331b463845cb98f61cf063fc1538e86⟩,
⟨1697,0x3643a6c07802a00ae04101d008003200a,16,0x10be3a100440eb02ed463fc16317432e8c0c1816c87f101fe00686a20e86⟩,
⟨1697,0x1b21d36092c1e00e8070836019209803c015c08200a,23,0x42a88a20be530dc6190a35146b0d42352c6a70d4f187e3d14b5e0a821548564839285c90ac66368c708b97⟩,
⟨1831,0xd36092c1d00e106c032416c0a90538280130041,7,0x1dfc3ea8ad610c03d145cb87a9⟩,
⟨1831,0xd36092c1e60f007403601920a004c01e00c0041,42,0x68f0bd90ade43d81220276058c514416c944b0fe21c9cc20986e302a45048a2961921543f684d5953017ca2fa0b8a16f71d7430fc07f87251b1417245cb86a1054e16887a2856331b46384046001a⟩,
⟨1919,0xd90e9b049611107802a01300780300158090041,24,0x1c3420fc69402ad011039e05b4976931fe5cd4b9997390b381c94552015705b21fc42b198da31c2023000d0e86⟩,
⟨1061,0x6f5b643a6c12583c01d00d8068032418c0a004c01e00c0041,10,0x772842531fe023000d05a21e8a158cc6d18e1⟩,
⟨1061,0x6c874d824b07803a01b00c906302801300780300144082029,19,0x39c067a044b05040c2c21287250b922e5c4038aa405b2158cc6d18e10118006867c8e86⟩,
⟨2101,0x133092c1e40f007403681b00d0064831c1800bc05b82b412008c044021c0f006002d01640ac04c,22,0x8f0124f2bea50ac7c7913e2db861a4b3d96781a562f6475a8c552cb6434486990d2187e611cc268fa1⟩,
⟨2922,0x69b03500e805b82b4152088,5,0x1126284e4294a418f45⟩,
⟨1099,0x37afb21d36092c1e00e806c03241300780300144082011,54,0x7380cf4089602203f88b6a106a21f055f18470130025c1d186b41f42024001a8be80c4c26ac4d602820220279c073847605ac127461f859c0bc01c94b5e0d8a0b922e5cc710a821548564835085a21e8a158cc6d18e101180068b9c97462eda5e1467c8e86⟩,
⟨1061,0x1bd7d90e9b04960f0074036019209803c01800a2041,39,0x21f0900088521c61ad07ad18181fba07a47d08425100e055c39387d5085810a02258cf9003663602ce00ff00344da839296bc0b922e5cc710a82154856482d10f450ac66368c709785⟩,
⟨1099,0x69b018009101f00f0052019,21,0x2760cde5d084d59781025c1ad0c6d05cb01fe16242ce080715482ca4ac915bf31c20b64046001a⟩,
⟨1697,0x69b041a0c004880fc032008,14,0x28782610cde5d082e580ff003416242f0059c16525648adf98e1⟩,
⟨1831,0x2080fc06002f0148080032005,17,0x1f004c20c18ba2173a2ed65d9c14a8796115219f400d80ff0b38055c16c808c⟩,
⟨2101,0x69b018009001f80f007002d0148080028008,19,0x77001a972f2e6a5e041a380970850006c00d18d831b417804038aa416525648adf98e1⟩,
⟨2535,0x69b02300c001f80a403c019,43,0x80bb40bae052a313c28a8d1e096209840a498da0b963628bdb86642efa2b506cb03542e9e1ad4bc08368013a18980ab86a1106a167007f82d90118221443487270b1200684038aa416525648adf98e1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1697,0x34d80c001f80a403c019,32,0x1063970bb5004b2e86279c6cb036806a8027431301572e9e1ad4bc086a1106a03fc16c808c110a21a4393801a100e2a902c4859c16525648adf98e1⟩,
⟨1697,0x1a6c06000fc052019,30,0x71b02a601063accbb504bc2e865d04130868a0a1e1a8444288690e4e03fc2c485e00b38055c4038aa416525648adf98e105b2023000d0e86⟩,
⟨2101,0x26612586002b808103e01e00e005f02e816803e00d,9,0xef5197e0e8834a8da10c6636a06c78649⟩,
⟨2535,0xdeb69b04cc21810286001800bc05682a012208c04081f00f007403901c00c005f02e011003e019,30,0x8ed0de9254049f02d113b3299c35c477a8f10034a32fc6980cfd0d2a368434b8da800343d146c50b292b2418f432495bf31b4638478e8da2⟩,
⟨3528,0x104881410207403901840be05c02d011003e014,4,0x19fa131834b0d62⟩,
⟨2101,0xd36046418007202f80a403e019,60,0x1302f4c02884280d2a279c6d40dc8106a0e8c0100bb6107e210015e02a631b0636807f8d8a10c0055c16c97462e805d14bdb17362f5a600004186c015782af855b887c110a638854109ac02540ca435a17832e88201c55206a10b121670ba0808c2ed45d0c00d0b292b2456fcc708e86⟩,
⟨2535,0x69b04cc24b08802400f405f018008001a008,9,0xc5519d20260028842800346360c6d18e1⟩,
⟨3528,0x10007e83c41d00cd05802b413a091,2,0x95093a8⟩,
⟨3990,0x6c8b47c26612584782000fd07883a015a09d04882300e603e017808003e016,11,0x4ef48f08db025461394b2d8cbf1dea372094b0eb5⟩,
⟨2535,0x6f5b4d826612584a023c11007e82dc15a08103981a40be04101f00bc05202000f805801a008,37,0xddf253449f09de95342c4c3c5c5fb8db0108e2de00ba0b6e1cf03e584f383a300342a08ac90807154818f432498da31c263e4c7f8e6b1e3a3ae875a8ec11d8663e87610e86⟩,
⟨2101,0x69b02320c0014807c032016,72,0x1bbe4a6893e13bd2a68589878b8bf71b60211c5bc017416dc39e07cb11ee085002404f38f1031f43b0c7608ec21d7420d41d498d80c7a1924c6d17542e805cd8c7c98ff2e8c39ac0418ab71e3a1b0043e088531c42a081eb029502ae0b644d609ab02540ca435a17832e88201c55206a10b121670ba0808c2ed45d0c00d0b292b2456fcc708e86⟩,
⟨2535,0xdd56d3f4d812807f83f41e40b704e824410207303881a4082029,16,0x1bbe4a6893e13bd2a6858985fb8db0108e05d05b718e1003463e47358e86⟩,
⟨3990,0x69b02320c0014807c03200c,81,0xfca30304dc4c5811e12a024aa494b14d41cf0279c78b8f10159463e875a8eb41c5438ac1500e2d054c47b85db0428004002407a298d801fe4da831e864931b45fdcb9b02a21d0a63f8c7f97461cd6020c55b8f1d0d8021f044298e215040a680ab82d9135826ac0f788352e745d002f0012a06521ad0bc19744100e2a9035085890b385d04046176a2e862ca4ac915bf31c2006c00d0e86⟩,
⟨4710,0x8003f41e20e806802c015a09d04d8244118087,7,0x60607e518b026e254048f094d4⟩,
⟨6400,0x3755ba806d0300150056,3,0x3ae469818fd⟩,
⟨6401,0x6ea74d826608c83f41e20e806002b413a0910460204052008,29,0xbf631d60af06fb0eb516e23bd478b965b254c4aa4951929b24cc372094b0f4526d42ca45410aa42b2456fcc7098f931fe5d1878e8e86⟩,
⟨2417,0x69b02320f0060027812c0910390158052019,71,0x63104b898b8316e4bc0ab290d22a905c80a9a16252d00172442a8e9f1cd034ac41f8e401d6033f41530f451b145d0073580830f520a540ab8abe1e3a1b00c7618f131f221f044298e2150422dc4d5812a06525d04bb517431e206400c7f96bc2e8c2adc35a17832e88201c55206a10b12167016302d90118006859495922b7e63844300e86⟩,
⟨2417,0x69b02320c004880a403e019,65,0x9e71e2e39e05650ec31d823ad475a0971058c640434e863d0c926368bfb86c01cd6020c43e088531c42a0814d015705b226b04d5852903de5ce8ba005e002540ca4ba0808c2ed45d0c00d801a07463e5878819000a1220d4c7f88602d785d1855b86b42f065d104038aa40d4216242ce0b292b2456fcc708e86⟩,
⟨2535,0x37adba9d7a099849617e0b403b01b408804382040e6069033014409804101f00bc03e011,31,0x3e74c359620315a62acb340db02cce2dbcb2d8bf717bc3c5c63b8c55091819f075e0ec31d6a38f075d18f91cd63c7467c8e7819e863fc24f0e86⟩,
⟨2101,0x34d811906000a403e019,91,0x56d49e014cf2b421460c5718c430b0614cc5d18b8317855dcaa417202a683b9469588401c8033f415309e729a839e067a0cf901301278028914e085025c478819001f2c142441a89ab135804a845b887c1e3a0ca44428ab7157c39ac6bc86c00d680a54151008331f25e0cbe497362ed45fdcc7f97442e865d04ba017461e8a6360c6d05cb0b125af06c5059c31c42a084300157100e2a9059495922b7e638416c808c00341a8434e8e86⟩,
⟨2417,0xdd569b01fa0ec06002040e4069014807c032011,44,0x2e6603141350ce10b444ef4ace98c4317055bcb9015341dca35b078e8f45100e18f43248d71029216702c48abe10d2221409709ab04ec20d407f98da05b202302e5801a0d422ca4ac90aa42b7e638424f0e6b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2417,0x6eab4d80fd07883000e4069014807c032011,79,0x59e086718c3077856685e98c4103fa3b94b6a13bd0130032814d02a217d016bc6958dcd2f5a5cd80469769105433f413517972f145e90bc117812f005dfc36009711cd63d1400d96bc1b14055c403863d0c920c186b88149079a144013085890b38178055f0869093c3aaca6a087c110a04b84d58276106a03fcc6d02d90118172c00d06a1165263885410aa42b2456fcc708e86⟩,
⟨2417,0x3755a6c07e83c4180072014807c032011,50,0xc5c956f318a5c80a9a0bf92b343b94b6a13bd0b5e373467e826a094a5d9c041897129a83628403863d0c920c186b881490b38162455f087c110a04b84d58276106a03fcc6d02d90118172c00d06a1165263885410aa42b2456fcc70849e⟩,
⟨1129,0x1baad3603f418009003900a403e019,53,0xcf60d801d7c5d8978119fa00d8bb497682ece38ac42c80db1d083ac023482591d3625c424f042831b036280ab88070c920c180a483cd04c216242ce05e0135821a4442812e135609d841a80ff31b40b6404605cb00341a845949592154856fcc708e86⟩,
⟨2417,0x82440a07203881a00aa04d02200f807002f014809001c008,5,0xc900ebe386812c8e86⟩,
⟨2417,0x3755a6c078030012207203400a403e019,48,0x54e16e873c0971070c008093e0bb10b5e3734b948cfd04d45da0bb380831b14055c4038649060c35c40a483cd04c216242ce05e010d2221409709ab04ec20d407f98da05b202302e5801a0d422ca4ac90aa42b7e638424e8e86⟩,
⟨2535,0x3755a6c10283c018009103900a403e019,37,0x2a710be39a07420eb017d049f02d785a61b9a33f41350d8a10c00c186b881490b3816244d58276106a03fcc6d02d90118006859495922b7e63842e598ec31e263e44b88e86⟩,
⟨679,0x3641a6c08c03c018009103c0164032008,14,0x93e02a71bf416e8162808c0034172c6c50b292b2456fcc708d71⟩,
⟨2417,0x1baad3603c018009103900a403e019,29,0xe841d60216442b8e78054e35b0360177f13ce25c44038aa405b202300a4883531b4167059495922b7e638400d05890b963a14c7f0e86⟩,
⟨2535,0x3f41f20f107403681b00c005e02e816e0b005702b413c09d04b024410e036,21,0x99d2780554ca15942e255262dc8f0185830a64998ab7954e2e1c5c80a9a136a2b7e26b08f714d4⟩,
⟨3990,0x3755b4ed9083e00d2029,4,0x1c5621084200ee5⟩,
⟨5664,0x36400f207883b01b40bc05802b412208c04381680b2019,5,0x102d23c016e8a1d0d71⟩,
⟨2535,0x3755b4ed9083f41e20da06c03001780ba05b82c015c0ad04f027412c09104381a406c029,3,0x279c7cb0e6b⟩,
⟨1129,0xdd569b01fa0c003900a403e019,57,0xde823b45b50953127c277a373413517670106279cb100e841d6015eca6a129612e247b82348f452d783628403869d0c7a19246b881490a5209842c4859c157c21f0c710a82116e21a4442812e135609d841a80ff31b40b6404605cb00341a845949592154856fcc708e86⟩,
⟨2535,0x6d436420f107483240cc064,3,0x38a0b14962b⟩,
⟨5664,0x68f82000fd07883a01920ad04e826c122087,4,0x24cc4a6c94b11ee⟩,
⟨5664,0x3755ba9d3603f41e20c003400a403e019,77,0x18af30da59a07ce96672cb63c5c62a867c18ee0e3467c809000a210a0b1009e71e3a17243600bf72f025cdcbfb84a52ed25dacbb3808306163d14c6c136a100e18f43248d71029216702c489ac10d23a14c7f0e3c1c9e3ad47608ec31d7811a46bc98f91b145af0a6a087c110a04b84d58276106a03fcc6d02d90118172c00d06a1165263885410aa42b2456fcc708e86⟩,
⟨5669,0x92c10207303801a40b205602400e80700300148080022005,14,0x66f00ca2f665ce0bb617c62f945f2c5ef0d6c1a5038f07278e86⟩,
⟨6401,0x1baadd4e9b02000fd07883401920c004800a403e019,85,0x18c430d44ed07ce8e282cb631dc7a68c79071a1ea478b809001940a5456717362ed25fdcbc117812efe1b001411625187e3d140ab88070d3a18f432483061ae20524294851004c216242ce05e0135822dc4348e8531fc38f07278eb41d6a3b0475e04691af263e46c516bc1d56535043e0885025c26ac13b083501fe0b64046001a0d422ca4c710a8215485648adf8e6b2c4010a0c6c18da31c245382e58e86⟩,
⟨3335,0x6eab4d810007e83000d2049014807c032011,51,0x31dc0198d072e6836c02250ee50112300415284a510c0055c403863d0c920c186b881490b38162455f087c110a04b84d58276106a03fcc6d02d90118172c00d06a1165263885410aa42b2434a075a8ec11d7811a46bc98f91b145af0adf98e1⟩,
⟨3335,0x6eab753a6c08003f41e20c004800a403e019,26,0xb2d8ef52c2a584cc808bf71a0e26b013b083501fe0b64046001a16525648adf85cb1d6a3b0c234962008506360c6d18e1⟩,
⟨6401,0x3755b21d3604041fa0f106c0104052019,7,0x208c77285a22e1c5b507a285cb⟩,
⟨3335,0x1baadd4e9b01fa0f106000a403e019,43,0x596c77a92a31b90499894b11ee1a0e640473596201e8a4da831e86491ae205242ce0589135821f0442812e135609d841a80ff31b40b6404605cb00341a8459498e215042a90ac915bf31c23ad47608469⟩,
⟨5664,0xe403a01b00cf0648244110087,3,0x45048689299⟩,
⟨6401,0x6eab4d810007e830012207103480a403e019,52,0x2b3a4ecca670ef52cb65880c3618c4317462e02e4956f17ee5c80a9a0c34108e39ac7a288600c7a19246b881490b3816244d60abe10f8221409709ab04ec20d407f98da05b202302e5801a0d422ca4c710a8215485648adf98e11d6a3b0c2348e86⟩,
⟨6402,0xd36046018007303881a0052019,26,0x5b706c017b45e04bd984a52ed25dac0418595100e2a9018300ff01180524c6d059c16525648adf98e1003416242e58d28⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨6403,0x1baadd4e9b02020fd06000a403e019,43,0x22d83478f170d800a085b617241e3a5b582c4859c100e21a4442812e135609d807f98da05b202302e5801a0d422ca4ac90aa42b7e6384c7c8eb4108e2fdc61a1902106a39e06838ec110c03b0c2348e86⟩,
⟨1129,0xdd56ea74d80fd06000a403e019,41,0x8d316dc5e0c3bf9737089412682141901320630d042819021cf0341c7608eb508d263f8c6c0a8210c0201c55206a1060c16244d60276106a03fcc6d02d90118006859495922b7e63842e58e86⟩,
⟨1919,0x4001f20f207403901c20da06c03501a00c005d02dc15c09e04e818004e017,10,0x9e005181ba46160c2995482a9c54d09b515bf⟩,
⟨2259,0x4620fe07b03001740b7057027804e017,4,0x27801460c2c1853⟩,
⟨1919,0xdd5e9b01fa0c004800a403e019,92,0x18ca577cc3c987330c8234cb7a94cf2a94319c0ec0c7531d62fd87a696e41af263c4a6a0eae1dcc39c03bf8d2b1c804ef45ec87a41b9a2fa01d19625071a33846008cf90120121c24f0051229c10a07a298d82d78362834e863d0c920c186b8852904c226b043e18e2150422dc4348885025c26ac13b00ff0d425ce47358f1d1ad80a080a4883531b4172c18585890f520a54bb698ff02ae167016c808c0034201c5520b292b2456fcc708e86⟩,
⟨3335,0x6eaf47c26612583f41e20e806c02b413a0910438204082019,10,0x5b885a21e304a989549266252c4da878e91ee⟩,
⟨4430,0x1babd90e9b01fc0fd07803a01b00c005e02b813c09d04c024411808103c00d804e017,29,0x16782a9647644ce18b711a660bcc29956f2a9c5c80a9a127c277a39c06e68b7816e23c60b5e0b292b2456fcc70852913563c743d48e86⟩,
⟨4710,0x8c41fe0dc05e02dc14c0a004e8258118036,8,0x2a82265c4cc12d725ac4748c179853⟩,
⟨6401,0x69b02000ff07e83601800bc053027413009604882300c0036,15,0x5910b3792a01bd637a0c4c926624f84ef46e695922b7e63844d609ab⟩,
⟨1129,0x6ea74d80fd06000a403e019,81,0x79717a432f88a0929d0b920828c360bf6317662e8c75956f2e4054d06818ea01ce00a50670808916dc64048a702a71a0e47b83bf87a91ad83c74735829505040c2cbd4976d31fe11a47a2801b1b14055c403869d0c7a19241830d71029214a428802610b1216702f009ac157c21f0c710a82116e21a4442812e135609d841a80ff31b40b6404605cb00341a845949592154856fcc708e86⟩,
⟨679,0x1ba9d3603fc1e00c004880a403e019,59,0x37006e9126b25343734c148bf616dc05d0aab154e2a6863ac73c0ee51d783ae815389711e8a4da831e86491ae25db46bc98f91e223628b5e0e6b1e3a35b014101490b380c2c7880469156e04b84d58276106a03fcc6d02d90b961a842c4880715482ca4ac915bf31c2023000d0e86⟩,
⟨1481,0x6eab4d824b08803c012008103480c0040008,5,0xcf41d360144c70801a⟩,
⟨679,0x6ea74d80f006000a403e019,42,0x5650f0a1d6a3ad015389710b92144013085e01e225ce4bfe830b0504201c2c4829a2eda3c402348ab702ae16704348885025c26ac13b083501fe63682e586a11652564855215bf31c20b64046001a⟩,
⟨1481,0x3755a6c08003c41d00e106002b413a09103c016406c019,19,0x3b942dd154e205a60602bd9006252c3d142c496bc1b142a0855215922b7e63846b889ab⟩,
⟨1919,0x6ea74d80fe06000a403e019,68,0x2aa85b9072008d31d601e90aa7162517d03b94600849e00a210a02e48dcd16e23c28c6c16bc0d3a18f4324830604c235c443e18e2150422dc43488851e225ce414a976d02ae39ac78e8d6c050405242ce030b1e2011a455b812e135609d841a80ff31b40b642e586a10b12201c5520b292b2456fcc70808c00343aac1538e86⟩,
⟨2417,0x3755a6c08803fc1800b704e826012008103801a40b205601c00a4040008,30,0x6958dd217b25558a9a0dcd2c4a2fa07728ce1180233e424f005108500068c6c18da26d45af06c5080715482ca4ac915bf31c235c47358d6c⟩,
⟨302,0x3753a6c06000a403e019,58,0x8038bf62d4863acaab0d031dca0a5016280890b44172494b09710efe3aac1538d6c1e3a39ac141030b2e7263e47880f1108d23d146c508070c7a19241830d71029216702c48ab710f8221409709ab04ec20d407f98da05b202302e5801a0d422ca4c710a8215485648adf98e1⟩,
⟨302,0x1a6c06000a403e019,11,0x3b0469818f6025c0c1841a808c01fe00682c48860⟩,
⟨302,0xd360300052019,19,0x1100214178108961ad03328626025c1a8440398d831b41624552059c16525648adf98e1⟩,
⟨679,0xdd56c874d824b07f83c81e20e1068033c110028,12,0x2a043d28b3396d529461fd87e28f452b246384a4187f1⟩,
⟨679,0x34d80c004800f803c019,69,0x36517ec2f681978e9b054e3c5c5650eb51d683ae8c7583530adc32f83330cdf19f2185068f0d7107b40940125805100a601480ed98f92e6c5ec4ba117bb2e5a5fdcc7f97822f025dfcbc286b40036172c07f85890bc036282ce05ca0fe204b833292560ade127816b008c08ec2ca4ac90aa4012c10a0c6c18da0c4c56fcc70801a⟩,
⟨1099,0x347c111039810407e02000f0064010005,13,0xf703e00984ba1173a2e6a5cd0b99801b01fe16706a20eb3⟩,
⟨1099,0x34d80c004801cc03c019,29,0x86902b00f641a9024b0220112c6a20d2801fe1624541059c0cca0b58046047616525648552009608506360c6d06262b7e638400d02a7⟩,
⟨272,0x34d8110060024003c019,24,0x3ca5cb41ec977f04a0092c088001b0b120b58046047616525648552009608506360c6d06262b7e638400d02a7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨272,0x1a6c060024003c019,24,0x19fa347802900532e845cd4b99811008960b582b7842801180068c6c18da0b9616246c5059c16525648adf98e1⟩,
⟨679,0x34d811808b03000e405602a8078032008,56,0x17be51f848b8f841e3a1ad0c2206a411526060c0a9814302621a4871009d074649cc1aa0dcd0b5e169868f0d7103e00a50029826131b4006c07f801a0b125af0552059c1652520c2e507f10c4c1994ac915bf1fa419d4c708f450fc804b8bc0974f0cde04402e58e86⟩,
⟨1099,0x69b02320c002c815403c019,53,0x5ba203e3b9476f947e31786050c098bd521c449cc04f03a31e3a37341aa013e0b5c16bc2d30d1e1ae203fc00d058926d45af06c50a821548167059494830b941fc431306652b2456fc7e9067531c23d143f2012e2e9e19bc08805cb31e263e4c7f9746⟩,
⟨1129,0x37ac19108003681b00b805802b415209103e01e00ac04c,11,0x49f463b8f101a5e3ba8a3f18183028604cc7f8e86⟩,
⟨1391,0xdeb68f829010006d03601700b005682a412208e046022010e07c03c01c80ce05802b0130088008,14,0x8128d2f31dc2f5874202cb1d6033e4a0510e521c411a4c7f8e86⟩,
⟨1481,0x1bd6d3606402900f906d03641740b005682a412208e046022010207c03c01c80ce0580260110082008,31,0x4a3063a8f4a1cf22db878802ce1dac63d46fb0eb22c4663b85eb02cb1d6033e4a05042c21ca4388c708fc51e8a520c24e98f131f263fc78e8e86⟩,
⟨1481,0x37ada6c0a405001f20d906002c015a0a9048823811808804081f00f0072033816009804401e00e0040008,19,0x1ad04a00ad61ce644947c21844302a17247a296bc16525648adf98e1290663fca138e86⟩,
⟨1697,0x34d811906001c80b805602a8078032008,72,0x2a384ad096510a523bc08008ed94ce2c0a4c30a658c772d003c406978ee51dd417242b78e1e284e349c6950d291d9821f00d2809e013a02841d18f1d06a804f800d80ff00341624b5e059c165263885410aa4290617283f886652b24197c31315bf1fa419d4c708f450fc804b8bc0974f0cde04402e58d2b2e885d14c7f97462f265d0c2258e86⟩,
⟨1919,0x37ad97607c02c015a0a404f824411007c03c01800ac04c,14,0x21094ce254049cca658c771bf43c406978ee51dd41274c7f8e86⟩,
⟨1481,0x6f5b4d81480a003641800b005682a414809f048822010207c03c01c80ce06002c015809804401e00e0040008,15,0x3b8c6fb0c7723e217243bf98d831b45af0adf98e11fa43d14c7c98ff⟩,
⟨1919,0x1bd6d63e9b01600a904f824411008103c81c80c0041,17,0x10f5254c528c9398f17170e2e186fb0eb22e2c63b87e90f4531f263fc7768b7e⟩,
⟨814,0x6f5b4d81780a4030015a08103c81c80ce06002a813003c019,31,0x2d98a05148c25303f0c1970bf617ac31dcc75877f027000687e2936a2d782ca4ac915bf290617283f88fd20cea63847a287e4022004b8c7c98ff⟩,
⟨679,0xd36081418007202b0078032008,69,0xbf6059631d494d0cf923e240246e6856f08d217241970f1d10f83878352015802ba1de401380200cae2ec8329065607241a8422598f131f25f9cbc998ff2e885d0cba09746054e33f407f801a0b121780b5e0d8a0b382ca4c710a821548520c2e507f10c4c1994ac915bf1fa419d4c708f450fc804b8bc0866f0220172cb9d0e86⟩,
⟨814,0x1baad6404001b00cc05802a414808703c0130090044,8,0x17383b945fb171631dc31d463b98f9⟩,
⟨1099,0x1baa12583c01b409803901c00ae005,4,0x2d003a600e78d4f⟩,
⟨1129,0x3755ac80a404001e20d805d02c015a0a9048823811008703c01c00ce0580280130088008,13,0xbe021c83e2887294cd254247c419702cb31fc63e4a138e86⟩,
⟨1129,0x34d80d806002b40f8078039019c0ba0570260078032008,57,0x50513ee14345cf806609782e800ad04691a2638cc07f85ca0fe23f4833a8f450fc804b86a817452f0e5d04bc997431e3a363c6af8ce408962db86278d1d2f6e3628352086911262a9033297810cde0440c7f974600a41670594959231b41624b5e18e12b7e172c00d0e86⟩,
⟨1391,0xd36086026c0ad054827c12208803b01780b005701f00dc04c016,12,0x308c081080e90a5208e2f4827a0505003600687e90f45⟩,
⟨1391,0xd3604d81c00c005681e80ca05e02c015c0a004c00f0064018008,46,0x62a0cbf2a600ee44ad0bcd0ade0f6045387940d68143445484b609782ee0010015d01fe17283f8812e0cea1994bc097a52e825d14029059c1652564800d18da0b1231046c517990cde04402e5886911262a90adf98e1⟩,
⟨1129,0x1a6c09b030015a07c03c01c80ba0570260078032008,66,0xa0d14d02be25b78b3c1576317861088c291271ce65a4c6a004691ca238782b7844b14fa33906af8d8f16e22db870b0c4f07243f147a285e02d783628a4185ca0c4c1f90bdb97ec1a3a353cba218ff2e8c014800d18da284e1fc40970f1d0d4821a44498aa40b1219942ce0b292b2456fcc7097810cde04402e58e86⟩,
⟨1391,0xdd569b049616005802a4130091047023011008103901840bc05c02c015c082020,26,0x989947e2ab062185c2971a2d1e6060c0a981430263e288728cf908961bb45b70e1600343d14b5e159231c2520c6a78f1d⟩,
⟨1481,0x37ac24b06d02c015a0a904f826012208e04602200f806002d015c098005,17,0x181424fa4388788127331ec35c863b96801a3807280e68d1d1a9e35e4c7c98ff⟩,
⟨1391,0x1baad36092c2c014805802b415209f04c024411808804081e80e406102e01600ae04c0220104040008,27,0x4a848728bd4302e0800c231842203a4294823953018aa32fc1638cc61798339c2b7801b1fa43d146a8044b16dc5af0c70801a⟩,
⟨1129,0xd3604d81800ad03e01e00e40570260078032008,45,0x5b10ade29f45b885c901420e8c1aa04690d4821a444980ff2d782a906c505ca0fe218983328fd20cea3d143f2012e2f025d3cbe097ec0cde0440c7f97462f265d0c029059c16525648adf801a31b463842e58589⟩,
⟨1391,0x40a0f106882440bc05a02b814009800e,9,0xbbe17ec0ef86268c7525464a6c9508d50⟩,
⟨1481,0xdd506441e20e006b03401740b805802a414c098044021c102041,14,0xab99315317246245c2971a2e265c48b7b96ef302a3e287e28f1d⟩,
⟨1697,0x1bd6d90e9b02000f207883401740b005782a411007e,10,0xa7695021e943c5ca5198f61f8a3d14a4198ff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1391,0x6f5b4d824b10282c015e0a904c024411c08804081c80c205d02b813008200e,31,0x4690a5118473084406863b943a31dc1a84a0510f60b9215bc2258ce41b1e2dc45b70f1d00343f14b5e15921b146384a418d4f31fe42907a28e16⟩,
⟨1481,0x1b20d36092c29c0f106802f81600af054827c12208802f013009400e,23,0xef065f0bd229d23a48100121e25fe61087b0101a224031dca1d18ee31c2006c00d136a29063f488520f45⟩,
⟨1481,0x37ada6c125858029c0f106e031017c0b005782a413e09104402000f807803801840bc058026012803a00e,27,0x5b64a759842225454087a5113929e45c80739970e1e203b94c7b05c919f217d07e285e02b246384a4198ff21483d1470b0e86⟩,
⟨1129,0x34d820506001f00f00720260078032008,77,0xbb81a2612d84ac153018aa199053e8cbf1a7a33182e4844b15bc220036a86c00ade16c46278d9b17760d500f08027013a056045b887c295a11a400d80ff2d7863885410aa40b941fc43130665093a3f4833a8f450fc804b8bdb97812e9e5f04bd2972f2efa5fb0bba0d1d2e8263fcba30052054e16705949592003463682c48c411b1456fcc7097990cde04402e58e86⟩,
⟨1391,0x1baad36092c1e209f04c0244110078030015c098028,24,0x16cc39cc93992a11dca35c863b96801a3807280e6801a26d456483f88d1d1a9e35e4c7c8d8a2d7863847558e86⟩,
⟨1481,0x347c11906001f40c204101c008003a005,3,0x4f832e0b70⟩,
⟨1129,0x1a6c10283000f00720260078032008,35,0x1ad45bb89401d305a002b781cd0b9211a4b5e0a82154817283f8812e0c4c19d433297810cde04406a798ff2e8c0148153859c16525648adf801a31b463842e58589⟩,
⟨1391,0x3535a6c102852028010007c83501800b005481c40ae04d01e00e0040008,19,0x4624a350ad617ec1ad0030894000343f147a296bc16522a0855215922b7e63846a78e86⟩,
⟨1129,0xd3608141800780390078032008,56,0x16cc4a98739844b0ade5b5878812731dca63d86b9065531d65a0068e03540394073404f014308d203fc9b505ca0fe2189833a86650fc804b8bc0974f0cde044068e8d4f2f265d0c6bc98f931fe5d1802902a70b382ca4ac9001a31b4172c2c48d8a2d7856fcc708e86⟩,
⟨1391,0x1bd6d3603c41b00c002b813403c019,37,0x16d41bd03c407ac98f60caa366c95312732d000d506e681cd013c050c7a280ff003416249b516bc165217283f886260cea1994ac915bf31c21f90097174f0cde04402e58d4f⟩,
⟨1481,0x6f5b4d8178078830013e09804882200f206002c015c098028,38,0xb2916531e3a5c505a88b503190528c7358f6216cc4a989398c772d0037340e501cd00343d149b50b292b241fc43f20d1d1a9e3a14c7f0d7931f263fc6c516bc2b7e63846a18e86⟩,
⟨318,0x69b040a0c00390078032008,49,0xbb61740009c1c90a3c0d4804f85a40b6f0b9215bc22585b21a861b5c23497e72f0e63fcba217412e8c014868e82a731b403fc00d05890bc05af05410aa40b382ca42e507f1025c189833a86652b2456fcc7097810cde04402e58e86⟩,
⟨679,0xdd569b029c14008703c419a0c004882200e604a01c00a004001e,47,0x32f81de8bd229d23a48102101c03c2228456b06a40daa3c746d811a425fe4de42161847308c61085b311392542528c00d801a1f8a4da8b5e0b2915042a903f886652b2456fc24e8fd20cea63847a287e41d743b04c7c8ebe⟩,
⟨679,0x6eab4d814e0a0043818009104401cc09804a01c00a004001e,28,0x1b6055d07c20b6e1e3a3b9476b06b50d88250073c02a718ee3af8c7c8f452d782ca4a4187f10cca5648adf98e10fc83ae87608e86⟩,
⟨679,0x69b040a0c00260078032008,66,0xc181842242a407478c077e0da449cc3ca0c4f1b9a1ad06af88a90d480d5043e08691ae207c0294809f02b0014c13084c22e8c63fc1538c4131b4006c07f801a0b1236282ce0b2931c42a0855205ca0fe204b831306652b2456fc7e9067531c23d14bdb97812e9e5e94b9797990cde04402e597742e7434a06a2013e⟩,
⟨1129,0x6eaf4d82050600078032008,73,0x16c01de643b890a981731886020c5e9830308c610cc21101d0efc1e5035a0f1d24e622a43520dcd10f821a46b881f00a520560029826109845d1878898ff31b4006cb5e059c31c42a0855205ca0fe2197c7e906751e8a1f9009717812ee85ce86a20eb5027c050c5948d9b0caa0d5004f058901fe0068ba7866f0220172c33295920c4c56fcc7082a7⟩,
⟨1481,0x1baad90e9b035214007083001600a004e024411c08803d00f0070020,25,0x8a913581ad04348ef51280224cb2d8e7821d43d8421110f7302e6020c2318431e8a2a9059495922b7e638424e8e86⟩,
⟨318,0x34d82050600078032008,40,0x1cf01b5ca518ed61f0817249398df208d2050c1538ec31d823ad475d013e003416242ce0b29290617283f886652b24197c31315bf1fa419d4c708f450fc804b8bc0974f0cde04402e58e86⟩,
⟨679,0x6eab69fb21d3603c81c20c003d016403c019,28,0x1dac16a87c20bf70b9216242ce0b292906172833295920cbe18987e917810cde172c9398675203e56fc3f207f1025c63840880f45⟩,
⟨1129,0x69b04961a809b02901220880398104070028,10,0x3bf09ab15ac1ea43ea101a1e8a520c3f887e4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨679,0x34d80c00398078032008,66,0x56508a71e30148828593e01b443bbc6f590e23130605cc2304692ef463fc15392731b9a357c78e8d9b0d480d50434809f02b01de425a8ec31d82258075a8eb41d663ae855205ca0fe218983328fd20cea3d143f2012e2f025d3cbfc866f0220098407f8d7100a65d0009f05cb003416242ce0b292b2456fcc6d18e1⟩,
⟨1129,0xd3606a418006001f0078032008,56,0x31d62fd813903540b5435e41d18e701d4016e887110f71b7849cc6e680ff1b1417283130fd20cea3d143f2174f302e611848b86b428fc3c7436a97810cde0440332984729061fc40970d7100a65d0009f05cb003416242ce0b292b246368b5e15bf31c2610cc210e86⟩,
⟨1129,0x69b03520c001f0078032008,51,0x3c44772928c18ee2f7c73805b401120b140a18b7016de11a4a3f0f1d122e1b5435a008c2d783628a4187f10c4c19943f2012e2f025d3c33781101ae2014cba0013e0b9600682c4859c16525648adf98da31c20a9cc211843308e62b4c220e86⟩,
⟨1697,0x69b018006101f8078032008,40,0x177034481ab0022097202740ac08690a3422a40f8173b1a0033f8680804a0528006c5520d8a0c4c1994ba7866f02200148c6d05cb04c25d0009f05890b382ca4ac915bf31c203fc00d02a7⟩,
⟨1129,0x34d81a90600078032008,58,0xb48959d2b0a59e0b3613e027b659b89009714242e43a887110ee083e40249398dcd0d42148856f0469302e6310c0418bd30606118c2198422d7817283f8865f0c4c12747e906751e8a1f90088012e0a52098407f8d7100a65d0009f05cb003416242ce0b292b2456fcc6d18e1⟩,
⟨1697,0x34d80c001f8078032008,51,0x403cb2d13d527b04f8090b96f204006298c329830243c43b0a569273284e373489286a115ac2b7800d865f0c4c3f4833a852904c203fc6b880532e8004f82e5801a0b12167059498da1f0811a4ac915bf31c21f9008814831e8a17283f8812e⟩,
⟨1751,0xd3608741fc0e9070837c1b00be05d02c01580a904f8258122088,17,0x100f27aa5968b790200243c4628a56801b00343f147e90f4524e66194c5313d8⟩,
⟨2101,0x69b049610007883b81c20b005682a414009c04c024411c088,14,0xa651506262262c07c518141ec443dc9530f452b246384a419427⟩,
⟨1751,0x1a6c10e83f81c20df0600078032008,69,0x5ac17ec5244a5398eb1ce034cc5bf0d791e303a8074c083529b4429880d1427297c1b5c6bc0d3526f84f609ed936a2d78362832f86261fa40148294826101fe35c40299740027c0068c6d02a71f0811a43f214831e8a17283f8812e12801ad078e86d50d421624bc0866f0b96167059486652b2456fc939867531c20440c530e86⟩,
⟨2101,0x6f83500fe06002fc1740b005682a4110087,3,0x53587c114be⟩,
⟨1751,0xd3608741fc0c00300078032008,66,0x7ac8dab1bd65b646cd960806a854c010007d9013a4f2c8c5087c295a20d490b86d700363f149b516bc31c42a0855206261fa45d3c294826101fe3e1023487e429063d142e507f1025c250035a0f1d0daa1a84bc0866f0cca49cc6e68d7100a65d0009f05cb003416242ce0b2931b45648adf867531c20440c181854⟩,
⟨2101,0x2000e106f03681b00d005d02c014009b048822010e060,2,0x6f48f59⟩,
⟨1751,0x69b043a0c00300078032008,61,0xb7d1e223ab874f8e982c88529c2dd165b1b564a6895312a2254020d4a98121527c01b5cc18136a2d7836287e9052904c203fc1538f8408d21f90a418f450b941fc409709400d683c7436a86a12f0219bc33292731b9a35c40299740027c172c00d05890b382ca4c6d15922b7e19d4c708110⟩,
⟨1751,0x34d80c00300078032008,80,0x77e2efc7220da217ec39e86f58cbe31d63ac46cd82721b5642981ec08a706a835e4a98101a10d216e81d18ea019f23e08a1388931f9c3d8487110f7201243b0c4a18130dae49cc6e680ff2d782a906c514830b941fc432f86261fa419d47a287e4025c5d3cbd28d7100a65d0009f001a31b40a9c23489400d683c7436a86a10b125e0433781100b96167059486652b2456fcc708e86⟩,
⟨2101,0x1d20a903c01c80e0048,7,0x63ac5fb0e96292252945ef8e86⟩,
⟨318,0x1a6c0600078032008,31,0x20d402500890dae250035a06a11f0811a41539740027c3d14046001a0b12167059494830b941fc433295922b7e63843f2012e2f0219bc08805cb⟩,
⟨679,0x5e027c08003c81c80d005a02c015007e03a01c00b803c017,9,0xe500cc833ec28e85261c7a355452d0e86⟩,
⟨1129,0x6c874d824b0bc83a415209803901c00a8048,14,0x5f014a3089663e4c7f0cfd31fe5f8cbf4801a2d783628c708e86⟩,
⟨1697,0x8c81e40e406803081680a8041,4,0x19fa2d20ba00e86⟩,
⟨679,0xd3603a4180072038018403c019,42,0x68e01d01af033f423497e3054e127c35086a40daa19585b785bd2d782a906c5059c16525e04bbe835400de18982c480ff2e9e19bc08805cb0cca5648adf98e11cd620d43f8812e05b404f8046001a⟩,
⟨1751,0x81427c07e03b01a00ce04601f80e806c01e,4,0xf0022b83cb0664⟩,
⟨2417,0x8140ec068033811806202f,3,0x1e004538794⟩,
⟨1751,0x34d82050bc03501800a003c81c80d005802b8078032017,46,0x97490ec2796224c450886912e21ad036b8b7e1c3442946aa8a4f13561498291850d0a521624b5e0a821548167059494830b941fc433295920cbe1898adf8fd20cea63847a287e4025c5e04bbe866f0220172c6a78e86⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1129,0x34d820507483000e407002c015c03c019,45,0x44b0ade63fcba3049f0dae313c51a046924e65a006e681cd1a86353c68e96bc1b14167059486752f6e0d5003786260b1203fcba7866f0220172c33295922b7e638473588350fe204b816d013e011800681538e86⟩,
⟨1391,0x10285b028011906001f00f207203801a00b0055026010407803a0120080032005,17,0x87811021ad00a989570b60275cbf384bc096c5d10ba1974101fe16706948e86⟩,
⟨1751,0x10285e02d814006001f00f207003401600aa04c02080f006e024010006402e005,13,0x8781102054c25c06b40a36147452d05b001fe16706948e86⟩,
⟨247,0x1a6c10283a4180072038016003c019,58,0x5fb0e7231d63ac03bf8be00daa63e4c7f00f731fe5f90bf486d703e0127c2b786571a52194867e8469003636285410aa40b382ca42e506750fc85e04be7007706a801bc313058901fe5d3c33781100b961994ac915bf31c239ac41a87f1025c0b6809f008c00340a9cb9d0e86⟩,
⟨247,0xd3608141d20c003901c003c019,25,0xcfd1a3c16c807b8d8a06a801bc313058901fe5d3c33781100b961994ac915bf31c220d43f8812e05b404f8046001a⟩,
⟨1129,0x34d811807483000e006002c815803c019,33,0x14a41d401850c758bf6203e13886e682ec1ae23d142f00b290fe21f9009702da01180d50037813e0c4c162407f801a2e9e19bc08805cb0cca5648adf98e1⟩,
⟨1391,0x1b2307903a4152070,2,0xa520ea0⟩,
⟨1751,0x6c881e40f107482c015209f048821c0c0048,8,0x20124a986fb18eb30302fd8a51148c⟩,
⟨1751,0x1a6c12585e01e40e905802a413e09104401e40e006002e81600ac04802080e003a017,31,0x37a8950189918ea2f549ed8f1d0ca449cc69985211a1c37d8c758bf606ca1b5c6bc98f10ade4da8b5e0d8a15042a90ac918e11fa43d146cd8e6b⟩,
⟨812,0x1b22d36092c1e60e905482601220790380180090041,16,0x6582fd8c7f98eb31fc5c586fa0be01af2023000d16bc1b1463847358e86⟩,
⟨812,0x69b02f011807483000f2070030015803c019,56,0x2d803c74b2c18c81e22296863a8f620cae34a432912a624e634346f998eb17ec523075018f906585c60b8a06d7093e11a47a28d7a1b145af02ce0b290b941fc433a87e4025c0b680460d9b06a801bc09f06260b1203fc00d174f0cde04402e586652b2456fcc708e6b⟩,
⟨1129,0xd36092c1e60b0054828012c09104401c00c0036,13,0xf5430a036ac4ce136a2d785648c709483135842944d58f45⟩,
⟨247,0x69b01d20c003901c003c019,43,0x63ac5fb167e28d415bc234852924e6127c6e68121039a16c86a18d4f06585d00bf180f7054e20d42e580ff0b125af05410aa40b382ca4ac915bf0b941fc433a98e10fc8044009702da027c023000d0e86⟩,
⟨679,0xd36092c3200f207082c015209f04c0244110070030017409001d,19,0x19480e50c751af263c4c758ea017ec108887b901f24e60068b5e0d8a31c212747e90f45⟩,
⟨812,0xd9103801a20980488180090041,5,0x129b16d82fd8c758df6⟩,
⟨1129,0xd36092c1d00e0050026012208e04401c00c005d024010405001d,30,0x6870d4f0ca4076063a98eb17ec5d1887e98ff1d4063e419610f416cc00689b51817308c3e10ac907e429061fc47a28df71ae65af06c518e1⟩,
⟨1751,0x1babd7a6b23537a6c12586a41b20b0054826012c09104702200ba01d,23,0x49f47888c752314195c32902041a345814b4401d831d6006c00d0fc51e8a5648c70984230866118ba318ff⟩,
⟨1919,0x34d822811088743900e806b83401920ba0548270130096048823811a088,17,0x12b22a3e57d8af4920123e2509c852913c25903f8090d10d22d103d14a419860⟩,
⟨3028,0x6c8f5e9ac8d36092c1e40e806c82c015209804b024411c088038017409001d,30,0xa0b10f028525b80869913c2d1657c4b3c077f21ca4a6c5fb06d71d4063e4b5e065f30846114c041843302e61b4c230f842b246384a418f45⟩,
⟨679,0xd3603c81d00c0038018003c019,54,0xe696821a6a1dfc5fb10e531d60cb06fb0d7217a84bfc234856e1ae637dc153936a2d783628594865f1fa419d416d008c06a801bc09f06260b1203fc00d174f0cde172c332984230866114c0b986d308c3e10ac915bf31c21f9008814831e8a17283f8812e⟩,
⟨1129,0x34d80f206a83401920c003901c003c019,60,0x18b20c247a30e98240443c0a0d14292dbc434c1b1113c1a805a2caf896221ae243947d0808c1f8a5af032f8fd20cea366c1aa006f027c162407f86653084611cc041843302e61b4c230f840fc8520c7a285ca0fe204b870b0143054e03dc313001a16525648adf98e12e9e19bc08805cb⟩,
⟨1129,0x1a6c07903541920c003901c003c019,28,0x1a06073c7500c7725364a602348d8a02862ca432b02a701ee0d50037813e0b1203fc00d174f0cde04402e586652b241898adf98e1⟩,
⟨1919,0x1a6c079032418009603901c003c019,53,0x129b1d9e3a805b78d030d482f583db0fe02434353cb3c04692d7836285410aa40b383f4833a978105b40230c211817308c3e103f214831e8a17283f8812e02862ca432b02a701ee0d50037813e0b1203fc00d174f0cde04402e586652b241898adf98e1⟩,
⟨3028,0x1a9bd3603c8180072038015803c019,56,0x3e0127c36785b41e305c38a8291a425423c4475018f92e765d046818cfe00361670bc08f4a1f8a6108c238f840fc8520c7a285ca0fe204b8758835631d631d4688865606a801bc09f058901fe19946c50143054e03dc313001a16525648adf98e12e9e19bc08805cb⟩,
⟨1919,0xd3603c818009603901c003c019,65,0x15f9040053aca74918a295a53fc93e97051e2046909509746039e0740b3c0d4f17a83ac863a98eb17ec1dfc00d96bc1fa419d416d008c1e943f14c21984730ca61087c207e429063d142e507f1025c050c59483561a22195815380f706a801bc09f058901fe0068ba7866f0220172c33295920c4c3628adf98e1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1129,0x69b01e40c003901c003c019,46,0x5fb046918ea59e087a104825fe1dfc688865602860a9c9b516bc1b142ca47e9067505b402301aa006f027c18982c480ff00345d3c33785cb0cca6108c0b98461f0803dcac915bf31c21f9008814831e8a17283f8812e⟩,
⟨1919,0xc803c41c20b0054827c122087,2,0x9531009⟩,
⟨3028,0x69b01900c003901c003c019,64,0x133c26ac9bc857d21e8342463a8656028635cc3bf82ec0a521388ba30e972e2a63fcc758bf717ec4da85948d7a1b145af07e9067505b402301aa006f027c18982c480ff00345d3c33785cb0cca6138c211817308c3e1007b95922b7e63843f2011029063d142e507f1025c5a3cb5016ef2dee5c70b8c0469⟩,
⟨3039,0x34d81fe0db05001e60f106483001600a904f824411007c0308130078020,27,0x56bcb8816671e30596c3678c78135654c081d8f1125fe4de4a0510fd1e8a4da8b5e0b292b246384a4197132e28549c70b15bf⟩,
⟨306,0x69b0180072038018403c019,58,0x4c489ab231443d00990bd618ee63fc6bc8e971d423a805ef835602863f1407f858926d45af06c50b290c4c19947e906752f025d3c33785cb05b40230037813e00346138c649842302e61187c200f72b2456fcc7087e40220520c7a285ca0fe204b8b7796f72e265c702348bd4⟩,
⟨3039,0x34d824b0fc03cc1e00c905481c00c0041,10,0xa448ee91be839e81b28ea02e245c4cb8e0e86⟩,
⟨247,0x34d80c003901c003c019,47,0x1b4c4d5957620764c6097f9379281415b85b3077f25362f7c0990bd42a4e5c4cb50168f08d262e8c441817309c6114c2318421f0803dc7a2858926d45af059495922b7e520c2e507f10cea63843f2012e2f0219bc08805cb⟩,
⟨247,0x1a6c06001c003c019,45,0xee52c4428d4153902d28d61f2ca518bf62f8e5f90c7f98eb096c12fc26104c11d82258075a0eb31c9e38f075d00f71e8a03fcb5e0a821548167059487f10cca5648adf98e10fc8044009702da011801dc09f001a⟩,
⟨306,0xd36092c1600a904881cc0c004801e00e0048014,11,0x407c6f90bf631fe63ac26104c11d863ae8c708f45⟩,
⟨679,0x34d80f2064830003c019,31,0x5888a358ee629202db42b7101f1e8a5af05410aa40fe21f900970eab0d882db835a89400cca5e0433781100b9616242ce0b292b2456fcc7080f7⟩,
⟨1129,0x34d80f2070030003c019,54,0x294849f0dae5d187c218ff1cfa63e46b88df60adc35cc6fb96bc1b14520c2e50fd20cea3d141aa006f0c4c5d3c362013216dc1ad44a017810cde172c2c480f700ee1f9008806650fe204b82ce0b292b246384adf80ff31d62fd815382da027c023000d0e86⟩,
⟨1481,0x1b21d3605001d00e106002f813e09c04882200fc07a01e00e0050020,24,0x2a60402077a93e02cb63c60c1812a225401724c210b661f084da8b5e15922b7e6384a4187f11fa43d143f21273⟩,
⟨306,0x1a6c079030003c019,69,0x12a01b8c31d4824065203b007289f017461af263c478c18ff1cfa3b582e4927308d263b8c758bf6054e5af02e5065f1fa419d47a28d9b06a801bc313174f0d882b7878e8a7d15a81ad06c50aa416ee5fb00990b6e0d6a2500bc0866f0b96162407b807705b404f804607e4022019943f8812e0b382ca4ac918e12b7e03fc00d0e86⟩,
⟨679,0x1a6c070830003c019,57,0x12a71b8c142c29484e227c05d1878c18ff17cc172493985ca0fe204b832f8fd20cea3d1416d008c1b360d50037813e0c4c03fc00d174f0d882b7878e8b6e14fa2b5035a0d8a15482ddc35a89400cca5e042c4859c01ee2ca4ac915bf31c25fb033781100b965c50b8d0132⟩,
⟨247,0xd36030003c019,36,0x17ec4624c758ee61be637d0153813216dc3c7456b06b50d681b104a000f705b404f8bc087e40cde0440332808c00343f147a285cb0b12167059495922b7e63843f8812e⟩,
⟨272,0x69b01e60e006002440c0019,40,0x30a03d5028510a50a224a704d589ac17ec13880c801392e8c63fcc7598f91be637d02de001a1e8a172c2c4936a2d782ca4ac918e1290617283f8869d0c9203dcadf97132e28549c3f2012e⟩,
⟨306,0x69b02300f30648300122019,30,0xc280f540a14429494e0511135626b027109e81e8a172c2c4936a2d782ca4ac918e1290617283f8869d0c9203dcadf97132e28549c3f2012e⟩,
⟨318,0xd3603cc1c00c90600244078019,30,0x73c0b6e21fa12842e1940a0af663e4c7f9746026403fc00d058926d45af05948a8215485648adf98e10b941fc407b971a0fc804b80880e86⟩,
⟨679,0x34d814007983801900c00308120078019,49,0x13131db62dbc78e98b73108613c36a903c0a1442942878529135626b027101902e8c16fcb8b18ff31d62fdc5fb001a1e8a172c2c485e01af43628b5e059c16525648adf98e129061fc4097069d01ee5a3cb5016ef2dee5c4ca93971c⟩,
⟨1129,0x34d80f307003201800b00308124078019,40,0x262616947a414a51cf42e145b70f1d094215ecc7f18ff2e8c16a4044808c1f8a3d142e580ff00341624b5e0b2915042a90ac915bf31c2520c2e507f1025c03dcb4796a02e245c70b8d0e86⟩,
⟨318,0x69b01e60e00600244078019,10,0xbc298ff054e2fdc234813e2e381f900970110⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨679,0x1a6c07983201800b00568184090019,35,0x61087c1103c0a5226ac4d604e203205d182df98ff31d62fdc5fb001a1e8a172c2c48b292b2435e86c516bc2b7e63842e507f1025c1a7407b968f2d405bbcb7b971c⟩,
⟨306,0x69b01e60e00648300122019,26,0x3600b6e128039e087e940a2f0663fcba21746026416249b516bc0b382ca4ac915bf31c217283f8971a0fc804b80880e86⟩,
⟨272,0x34d80f30700300122019,56,0x2a60407477a984424fa6054c0a0cbf21c413942cb850814fc5028c77857b2fd45d5078818ff2e805d1804482a7026447b833e887c10d2221455b813e02203d14046001a0b12362859498e215042a90ac905ca0fe218f432480f72b7e6368c7097142e3c5c743f2012e⟩,
⟨306,0x1baad3606a41e60c00568244092019,41,0xc27050c39e067c90061ea8605cc2218461e8a4da8b5e0d8a0b941fc431e86491d745c6893e01102e8009d82bd858915042a903f2012e01fe636807b82da0118006859495922b7e63842e58e86⟩,
⟨306,0xdeb69b01e60c00568244092019,66,0x5c394d4094239cc73d095f23b8301c277981400cc1ea4a9810e21cd6449480e8fd31f0804c88f7142727523d142ce14830b941fc431e86491d745c50b8e171a24f80440c7f05080d1416b06bc98f91b145af0bba174004ec15ecc7f858915042a903f2012e01fe636807b82da0118006859495922b7e63842e58e86⟩,
⟨306,0x6f5b4d80f30600244092019,41,0x112021e8483463b80431fa821f0a5681322e8609d8c77857b31fe3d142e580ff0b124da859498e215042a90ac914830b941fc431e864901ee56fcc6d171d0fc804b893e011031c20b68046001a⟩,
⟨318,0x34d81180798300122019,26,0xc09903c083e14a44d589ac09c427a07a285cb0b122ca4ac915bf31c217283f8869d01ee5bbcb7b9714093a1f900970110⟩,
⟨272,0x1a6c0798300122019,28,0xdc42f987388b6625342fdcc7f1783026463fcba21746027c49f0088058926d45af059495922b7e63842e507f1025c5c70b8d0e86⟩,
⟨306,0x37ada6c08c83cc180019,70,0xabb07f72bbe1b8c63307f630ee62e4c30986f23c06318c6298c331905b009d994ce284e3c4063b887c1e3a2adc55f0098012e0e8c36006b4006a0240bc197362e885d0c2c485e02d781670c710a8229061fc4097063d0c9203dcb478eba2dde5c50b8d171e05ac023000d047608500440c6c18da1652564855215bf31c263bcc7f971d⟩,
⟨167,0x1bd6d3603cc180019,32,0x17d026ac2d785ac1ae2342c4f401a0014e04c86bc98f931fe172c07f801a0b125af06c5059c16525648adf869d01ee5a3cb50042802206360c6d18e1⟩,
⟨167,0xd3603cc180019,70,0x3fb06e31e1a3e08ab098c33084614c81e050a214a16f043e0ab70a5226ac4d60ce11ae2025c78e86b409c427a00d000350120014414117852e8c5ce4053847605ac10a0088171a2a4e5c4cb7b96ef2d403ae8b478f4501180068c6c05cb0b121780b5e059c165263885410aa42b24520c2e507f1025c1a7431e864901ee56fcc6d18e1⟩,
⟨272,0x1baad90e9b0350140079030016e0ad0480220050020,12,0xdc43a6c76b07f616d43e087a28b292b2456fcc7087f1⟩,
⟨306,0x1be0db03841be0d706002e816e0ae053027812c036,4,0x13344f00b4e169b⟩,
⟨272,0x37afbaad360300032011,58,0x8d2162d0fec2fd863b98eb1d3616a807406e21dca51f8c2398433084044043e0f1d135633846b88098012e33e414100ae01ce024012f047605ac127824e808c00343f147a285cb0b125af02ce0b2931c42a0855215922b7e6384a4185ca0fe204b807b80a72e725d18bc298f9⟩,
⟨318,0x6eab643a6c0c805001800ad04881e40b2019,17,0x10060b4439e02de86e21e8a162459495920c7a192407b95bf31b463846b88e86⟩,
⟨318,0x6eab643a6c10e85001800ad048816406c019,51,0x596c86a94442c865614aa996d92e085c3ca6694d429a039e04a006c01e3a51ec76b0ee5027c35c42c496bc0b382ca4ac900a713584294c5e984723b8610c3f21427275247b831e864901ee56fcc6d18e1302e611880e89ab0fe204b87a28e86⟩,
⟨679,0x3755b21d3608c043a14007c83c81da0d806002b415209e04b00e006c020,21,0x99a2780554cb8794d01cf025003600f1d28f62ca4ac915bf31c242944d58f45309c6150a5f0e86⟩,
⟨679,0x1bd7dd56c874d821d07903b41b00c005682a413c09d04c025812205e02c00e006c020,31,0x1ba05b78c751b9a2fd8a669006205a39e03710ee5054e5af0bc297c531e263e4c239817308c40744d58b382e8c2ca4ac915bf31c23f147a28e86⟩,
⟨1129,0x1baad90e9b043a1d80e4071032014007903b41b20c005682a413a09804882200f2020,20,0x2be244f07cd929b21a64c5cb6c94cd200c5340a518e780dc43bb47a28b292b2456fcc708e86⟩,
⟨318,0x1bd7dd56c874d821d06002b406c019,85,0xc780dce56e478e8cbc2cb655947eb13c02a5008104cd050a2c0a552c6fb01d831d62fd8b1116a51dac3b9423482a70a2014a424f8b38027c62e8c44186d302e4770c301847308a6118c21901d23dc509c9d494be00363f142e580ff003416242f0059c16525648a4185ca0d3a18f432480f7014e5d18bc297c531e235e4c7c8d8a2d7856fc3f2042802206360c6d18e1135842944d587f1025c3d14c271854⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨679,0x6f5f755b21d3608741b20c00530238078019,53,0x10e523da4a6c87e8fc3203e2fd8c758e7803b02500b0286b40400143c294849f167035c400d8fc51e8a172c07f801a0b1217809b5059c16525648a4185ca0fe218f432480f7014e5d18bc28d7931f23628b5e15bf0fc810a008818d831b463840970e86⟩,
⟨1297,0xdd56d3b643a6c0a0036018009104600f8078019,32,0x1f9649f0c0b85a2308c2dbc7c20ee52946409473c0f1d12801b5435a0f450b125af05410aa40b382ca4ac915bf31c2520c2e507f1014e1f900970e86⟩,
⟨1297,0x37afbaad90e9b043a0c004b023006c019,64,0x197c0efcb010cf903b04394b038e92302a2668910098f0bf60f4456f05110b961780a4180f72e8c5e14bd48d7931f23628b5e07e4309c3a1075804c202b0167007f80a7054e221443e18e215042a905948bd20400006c00d10a5135617283f8812e1fa852b409f15922b7e3d14214011031b06368c708e86⟩,
⟨1481,0xdebebd04961b6068831c1700b705802bc1520a604c025811c08801f80d803e005,17,0xcbe03b00efcb0396021d242668910098f0bf60f4456f05e02e8c5ea45e90cf9⟩,
⟨1481,0x37afbaada76c874d821d0c803601800b005782a414009804b024411003c01c00d804001f,34,0x5b78dcd1dca43dc8128e781e3a250036a86b40b923d589b50b2915042a90ac914832f0a35e4c7c8d8a2d7856fcc70984e0400006c00d10a513563f507a28e86⟩,
⟨1297,0x1bd7dd56c874d821d060025806c019,53,0x16082db23ef4a149844224060542e491f60a22080000d8fc50b9616249b514830b9418f432480f70fc83a1075804c202b0167007f801a014e0a9c442887c31c42a085520b291fa852b409f15922b7e10a008818d831b4638485289ab0fe204b87a28e86⟩,
⟨318,0xdebeeab643a6c10e830006c019,52,0x6e631dc73c1298253642785fb18eb00de0b680ec0261209414a428882a7110a05607ea087c295a04f804605cb01fe00682c4859c165263885410aa42b24029cba30d7931f23628b5e15bf0fc810a008818d831b4638485289ab0fe204b87a28e86⟩,
⟨318,0x6f5f755b21d36030006c019,25,0x6e21cf03b58a518fbd308404f87e28f450b122ca4ac915bf29061fc405397850fc810a008818d831b463840970e86⟩,
⟨679,0x69b02800c00388184070020,7,0x1b005b7094016525648adf98e1⟩,
⟨1297,0x37afac613f092c44221d0db03c81da0e8070036818c0ba05b82c015a0a9053025812207903081780b005502080e006c020,17,0x15b52b0a51104cd14cc24fa3b3863c0c7714ba1ba06948b6f2f8a5fa44d618bd⟩,
⟨318,0x37afbaad36030006c019,75,0x3e6ca6694d0253639f07738511054e596c8ee91ee2752082828810d221843f808250d2b093e34d468205b6028a37e8c5d186d30c05234897901f30886114c23184330842fd809187d431d635e0a1d18ee027c42944d58f450036172c07f801a0b121780b5e0d8a0b382ca4ac905ca0fe218f432480f72b7e029cba317850fc810a008818d831b463840970e86⟩,
⟨1297,0x6c834d8118060024406e019,20,0x203e16882dd05761e8a36283f880a70fc804b86b8819000341a7407b8b292b2456fcc7085cb⟩,
⟨1481,0x3755b21d3605001c20c00488164090019,35,0x250073c06c02da63c748128ee50b5e0728c758bf617ee407c70b001a1e8a172c2c48a821548167059495920fe2029c6bc98f91b145af0adf98e10fc804b86b88e86⟩,
⟨272,0x1bd7dd569b0180019,51,0x4a6c7d0984717ec3e10c758ed61a1c39e02de85ae054e05146e685c90a2235c416d019004ec04f83f20428022035e4c7c8f4501186360c6d05cb01fe00682c496bc1b14167059495922b7e6384a4185ca0fe204b834e80f7014e5d18bc28e86⟩,
⟨318,0x34d9a3e07903c41b40d806482c0152091,4,0x28d640b4a460f45⟩,
⟨1481,0xdebec874d80f206c03241800b0054824411007803081580a803e01c008003e016,29,0x4e510d232f868188850daa3c74ab412991f0842f4a488e701d4004f87a296bc1b142ca45410aa42b2456fcc7094832eb40a9cbc28e86⟩,
⟨1481,0x1bd7d90e9b01800b0048818406e019,42,0xab40f840da615bc75005b41a0663ac5fb05c90b7a16b86b881900d1414207a296bc1b14520c2e507f1025c1a740538110011202300a298da00345d182e580f7054e5e142ce0b292b2456fcc708589⟩,
⟨1647,0xdebeb1f4d80c005801840b2019,39,0x1b5455b86911e223c60b87170f1e3a55a07c20ea02952340c2da05ae1ae23d14b5e0d8a290617283f8812e014e04400a298da00345d182e580f7054e5e142ce0b292b2456fcc708589⟩,
⟨1751,0x37561a90a003e41e20e806d03601800b802080f8070020,6,0x55b8f110daa5c3878e9568⟩,
⟨3028,0xdebeb1c1f00e006001840bc05a02c01580a804101f0080038019,15,0x18c8bdb8ab719fe1b5437406f50b482dbc7730d030b385e14be297e9⟩,
⟨3039,0x6f5f4d80fd07883a01c00c0058027412208804001840bc05801f00e0050020,27,0x53508ee942723da21f05b3088519f21b54378136a2d782ca4c710a8215485e14be298441f085648adf98e129061fc47a293ac⟩,
⟨1751,0x37afac7d3609981e20e807003601800b705802440c2019,49,0x12201fa853b4a7094ad1e30341c5b88bdf1e2213345ea06d730883e10b5e0d8a15042a90a4185ca0c7a1924bc28110028a42943f8812e1e8a01ec02985cb31b4143c288049f0cde16242ce0b292b246384ba300ff00341780adf80f7⟩,
⟨1751,0xdebec8758fa6c07883801b00c005802440c2019,31,0x2dbc2908ee41af25298a52856f1cd61b5cb5e0d8a0fe204b805397e9054e5e144d609ab0b92127c33785890b382ca4ac915bf31c25d1807f801a⟩,
⟨3028,0x6d3b643ac70bc03c01d20e006d02a40e006102d0120082038,9,0xb5d14c420d474b0e6b31da3af47500e86⟩,
⟨3335,0x6d3b643af3d1f03c01c00da06c02a412208704081c00b4041,4,0x204a2d7478e8e86⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1751,0x6f5f643a9bd3603801b00c005802440c2019,58,0x43e127d110a31d436a86e81a0e610c7c20bd41e22133468198f11cea3a8036b8f452d783628c710a821548520c2e507f1025c029cbe297e9022002240460145054e5e14c76807b00a6172cc6d050f0a20127c33798eb0b121670594959231c25d1807f801a0bc056fc07b8e86⟩,
⟨3028,0x6f5f643a9bd3603c01c00c005802440c2019,66,0xb22127d2780596ca56897b1fac3f50c2a184e04086118c2198421e225814b4c8f84099a07605ea0d031af239d4750001b2d783628a4185ca0d3a029cbf48110011202300a280f7054e5e144d610a5135617243f8812e1e8a01ec02985cb31b414a424f866f31d616242ce0b292b2456fcc70974601fe006836b8e86⟩,
⟨3335,0x37afb22d3603c41d00e006c83201800b0048818406c019,54,0xabc172031783c7498b9842132c2f7c2d28f842906172831e8649014e42944d587f1025c3d14294850f0a20127c2f0169903b035e4b5e0f11099a340c6c5014501ee01ec02985cb0b121670c6d00ff0cde63ac5fb008916525648adf98e101180068ba30110⟩,
⟨3499,0x6f5f69db21d3603801900c005802440c2019,19,0x5b8ca50149e1a0e63dc3f8812e0b921b5c5ea0bf601122ca4ac915bf31c2023000d1746⟩,
⟨3791,0x1b7dd6385e01e40f107482a40e006102d0158082038,7,0x28f85b78ee41a0652942b78e6b⟩,
⟨3039,0x6f5f757a6c07883a01c00c0058027412208804001840bc05801f00e0050020,9,0xf11156e2f7c36a8b292b2456fcc709785⟩,
⟨1751,0x37afb21d3603801900c005802440c2019,53,0x150325523c4478c0b7016e22f7c6838f4a1d9e3a106d58bd40dae1440287849f0cde63ac5fb0fc51e8a03fc2f00d8a290617283f8812e0c7a192405397e902200224046014531b40068ba305cb01ee0a9cbc2859c16525648adf98e10b1226b02e48e86⟩,
⟨3028,0x37afa6c07883801920c005802440c2019,48,0x1e2253505b811dd284e2f7ca5685100a1e3f5024f90e51ae247b49b81844027c43f494d9488291803fc00d05890bc04da8b5e0a821548167059495920b9418f432480f72b7e6368c70974602203f0c0538fc51e8a520c3f8812e⟩,
⟨3039,0x3757b2111808741e40f007403681920b804081c00c2041,9,0x16222ae039c078c0b6f16e23c74c5e0e86⟩,
⟨3335,0x1bd7d90e9b046022d0df06d81e00e006c8324180091040018406c019,49,0xabf13343c107670f1118f0339852e8ab72cb61ba037806f50dc01b5410505100a1e14a4738049f2c4435c400d80ff00341780b5e00f7014e5d18be297e902200a9cbc2859c16525648adf98e10b1226b085289ab0fe204b87a28e86⟩,
⟨3499,0x1babd90e7f03f41a90b005001fc0fb07803a01c00da06c03001740b805802a413a09104001c00c2050020808003e019,19,0x5c1c8ee91ee284e55a043e0e70110a16f436a86f027581a4434d15851e301670c220e86⟩,
⟨1481,0x37afb21d3603a01c00c005802440c2019,90,0xabb8e4d2bec31b06450d9b0cde16f4b85970d1c885b64a5d86f3093e48808138fd4112617ec2878ade114221a436a86a4156e3c4494e8dab1cf43ac475a8ef52cb64a7094c0cf92c4042746838bdf30a86308c5e18a530f261ccc371844308c6108a358f8401fe00682f016bc31c42a0855214830c7a192407b98da2e8c5f1408802a72f0a167059495922b7e63842c489ac214a3d1489789ab0b92029c2e507f1025c2f5036b8e86⟩,
⟨1481,0x1bd7d90e9b01c00c005802440c2019,21,0x5a41d6239c073894910b922f5036b87f1025c029cbf482a72f0a167059495922b7e63842c48e86⟩,
⟨1647,0x37afa6c06002400c2019,20,0x19c20a0812f047605ac0680214008c00346360c6d05cb0b122a9059495922b7e6384b9c9746⟩,
⟨1481,0x6f5f643a6c07003000c2019,4,0xb921f90337812e⟩,
⟨1647,0xdd5ec874d814007903401800b0054827412c09104402040c003e01c00d8060020,46,0xaaa0e7013342df835d0abf1e30590c77a8df02cb63f58b6f10e529a25350c0b927d23b86150c271847308c610cc21101d23dc509c43e0f11110a2adc55f06b4165263885410aa42b2456fcc7089ac214a26ac7a28e86⟩,
⟨1751,0x3c01c00980380180090041,5,0xbf631d62db06fb0ea0⟩,
⟨1445,0x1a6c08c04001c00c806001c00c0019,49,0x15280a1455e0c2718bc262e61084cb05a51f085a642b781d81bec63ac5fb14830b94029c6b996bc1b141f905ac98da0a52127c2c4859c01fe42944d5819000341a7407b87f1025c1b5c59c0d710b443f147a28b292b2456fcc7085cb⟩,
⟨1647,0xdebec874d80e00680300102019,68,0x1f3657d4af8913c1fba43948d2186e30c847b4c21150128d63d2887e94881ce216947c506d71d62130848789400cde4da8b5e0a821548520c2e507f10c7a192405397850220064034e830a01182ce03f20b591f8a172cc6d012e0a52143c24f8d710b4417247a285890b382ca4ac918e12e8c03fc00d05e02b7e03dc78e8e86⟩,
⟨3039,0x1a6c08c04001c00d106001c00c0019,15,0x4a6c2d286d716b2636859c0d710b442ca4ac915bf31c2172c7e28f45⟩,
⟨1647,0x6f5f643a6c0700300102019,45,0x99629565558a548f182e403b985bc06d80dc42f7c196066f1e3a029cbc2811016701f905ac8fc531b414a424f85890b3803fc85289ab032035c42d105c900341a7407b8b292b2456fcc7097460b961fc40970f45⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1481,0x37afb21d360380180019,51,0x4770c2194d4203a47b8a13887c1e221b5c4428ab7157c250036a86c00cde143c4d587e4093e2ce00c80b591ae216882e48fc51e8a172c07f801a0b1217802ce0b2931c42a0855215920fe204b834e863d0c9203dcadf98da31c25d18bc28110⟩,
⟨1647,0x1a6cd1f03c81e20e106d02e81600a004d8244110028,6,0xa510f5a16cc4a987a287f1⟩,
⟨3039,0xdebebd358e0e905482000e40700240080032014,3,0x129041a8e6b⟩,
⟨3335,0xdd5e9b037c1b60bf05001fc0c0053025810004f01c00d804001f,18,0x5660ece114e26684348abf110a1b5434a86911e302a903600b292b2456fcc7089ab⟩,
⟨3499,0x1babd3609f837c1b60bf05001ae0cc06002a410004f01c00d804001f,17,0x6d515bc2adc4cd0f112a985910683904a214a26ac4d60f4516525648adf98e1⟩,
⟨3039,0xdebec874d80c004001c0090019,67,0x5b58ab40f111ce02adc2d78d710daa06403450dab254032f0b2d9854309c4a88c210b661f082f7c0ec01ca1d7a35e4c788ea00cde63ac5fb101f085810a023b09460d803d14c6c18da0b9603fc00d058926d45af06c50a8215481670594959231c2520c2e507f1025c1a7407b80a72e8c5e14bfe81101c2c1724adf8e86⟩,
⟨3499,0x3643ac7d3604602000e106001c006e019,33,0xe700b5e40940e50d791cea3a803378d7124f81f900c8019500343d142e5936a2d7836285948a8215485648c7085ca0fe204b834e80f7014e3858adf8e86⟩,
⟨3803,0x6d3b643a3e08003e41c20da06b82a4122087,2,0x8129698⟩,
⟨3803,0x3757b21d63e9b04cc24b08c03c81c20b704e826012208804081c0082028,38,0xff90d425443f58b2d8df0200a4eb07888f1816fa2df87380edb209407606bc8e751d4019bc93e07e4003600689b516bc1b142a08552159231c2520c70b0f1d214a1fc47a28e86⟩,
⟨3823,0x3643af4d4de9b02000fd07083001780b705682300e005902b0130090019,24,0xfec477073818432ae82da841a94ce0b5e31d475e0d0e31e05af0adf98e12906172805398eb284e1fc40970e86⟩,
⟨3499,0xdebec87537a6c06001c0090019,62,0x8f087f61d4015bc6bc8eef277a3c4443e0ab7157c026004b83a319f21ad001a809004bc11d816b0a49034010a076d89ab135836acc75808c00343f147a298d80b9616242f016bc1b14167059498e215042a90ac905ca0fe204b831e864901ee56fcc6d18e1014e5ce4ba317850220172478e8bdf⟩,
⟨3803,0x3647a6c12583c81b00d006482980e0028,8,0xfec4274750056f1e8a5af0c7087f1⟩,
⟨3823,0x37afb21d63e9b04960f206c032414c09803801800a204802080e0050011,14,0x3fb109d084a20d40740ebd00343d14b5e18e10fe25d1876d8cf9⟩,
⟨4133,0x69b049610007e83c41a00cd06482b413a028,4,0x275052303fb07f1⟩,
⟨1061,0xdebec874d80c004801c0090019,60,0x292239c02128365204a31dc7778edb1e2221f055b90a50130025c67c86b4135635c401a809004bc11d816b0195034010a07a2808c003463602e585890bc0167059498e215042a90ac907f1025c1a7431e864901ee6368c7080a72e725d18bc281101c2c1724adf8f1d17be2fd86d58e86⟩,
⟨1061,0x6f5f643a6c06001c0090019,12,0x203e1f902128bf61b5663847a295bf0fe204b805385c9⟩,
⟨3039,0x3643a6c133092c1f20f207803a41c20b00548244110070,17,0xeb51dea3ac4b2d8e7a1ec21088b719813293e5284a538f45093a49f0c708e86⟩,
⟨3039,0xdd5ec874d817e0a003c81c20c004c025812208803c01c00a803801b00a004001f,37,0xd07197c6150c2716d71e3a4a88c21157416cc3ef45ef81ca1af239c0750066f24f81f9000d0fc526d45af06c50a8215485648c7094831c2c56fc4d610a513561fc47a28e86⟩,
⟨3335,0x3f41e40e605e02dc1600ad0548230110087,7,0x53448ee16d9308661087c11427⟩,
⟨313,0x37afb21d3603000e0019,83,0x51fca620e700fec341c72881f5277a5d941d90e911e22340467f8c5610f821a455b8abe1e3a3ad465f809707461b2c35a0282091800fc048025e08ec10a05ef89ab13580f3428785290b4c16a86b8827604c215fc09c82da084a006c0460fc51e8a63602e580ff003416242f00d8a0b382ca4c710a8215485648a4185ca0fe204b831e864901ee56fcc6d18e1014e5ce4ba317852ffa04402e48e86⟩,
⟨1061,0x37afa6c06002400e2019,26,0x24389ac04bc0b580ca842801180068c6c18da0b961a7407b97392e8c1b6008806c012801624bc2859c16525648adf98e1⟩,
⟨1407,0x2000ff07083701b40cf05d02c014009b048822010e060,4,0x1bd43d64b3212a2⟩,
⟨3039,0x34d824b08c04001e40e106e034013009104401e0082028,29,0x18eb17ec076059c0d792d2e35c47730dea1bd052a07ac8f5a16cc00687e2936a2d7836285410aa42b24385893e101f0fc81fc4c708f45⟩,
⟨313,0x1bd7d90e9b0180019,63,0x5a106f591d9313060acc231843203a47b843e08851ae21ad00c8068a2a6026b06f812a017be596c2bf927c0fc8109478c0b781e3a4ef49d606c00db01b884a001391c2c172400d0f450b9616249b516bc0b382ca4c710a82154856482e507f1025c1a7431e864901ee56fcc6d18e1014e5d18bc28110⟩,
⟨272,0xdebe9b0180019,70,0xa6d96442894552893e8d0723dc596c9d60fd41fc00828788921a21a44128266807b1a6a3410a4698a617a816d81628145308e6118c2198421bf41f50852901f135626b05fb05110fc8048c21418eb1af01278a1d18ee02720440ba30f45003663602e580ff00341624b5e0d8a165256482e507f1025c18f432480f72b7e6368c7080a7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨313,0x1b20d3604601fa0c005802440c2019,59,0x536ca6a164428945528b2d91dc24fa341c8f70fd404143f80a4698a60400611cc231843308443483ea10a50a5234d45fb09ab1358127c0a281230a223d1400d85cb01fe00682c4859c165256482e507f1025c029c9d6063d0c9203dcc6d143a1af05af0c7598ee0b6c3628adf98e1⟩,
⟨1061,0xd6309f84cc24b0bd05801c00cc03e01840bc05a02c0104074020,5,0xb7114fa1ba077a8c77⟩,
⟨1061,0x6c834d827e07e83801800b0048817806c019,62,0x6820d2608961bb49508cf9096c439444281581fa821f0a56927d23de1094c0b984630861f504a809ab13583d142e580ff00345af0c710a82154817283f8812e0c7a192407b98da31fe044078b18ee1d8250e82db0d8a2e825fa8ba017c12e840a9cbc19744027237e82ce0b292b2456fcc708589⟩,
⟨1481,0x37ac2300fe07e83f00fe07e83c81b40ba05c02a413a08103d01c00c2041,10,0x9db967d1de65594b900e7316e463fc78e8e86⟩,
⟨1752,0x1b20d36092c46022110e83fc1fa0f206b02e015e0a604e8260122037,19,0x4070515151c29da4ac80e7969125a834d4b3e801a1e8a56489d6143a1af03628b5e18e1⟩,
⟨3028,0x4fc21d0f804001fe0fd07883a01600af053024410e07a,4,0x20383bc0a76928c⟩,
⟨3028,0x6ea84fc21d0fc07c02000ff07e83a01ae0b805802bc14c09104381e80f0070,6,0xab297201dce39f05ea0e86⟩,
⟨1061,0x3641a6c13f03f41c00c0058024409e019,69,0xee71ce639d05ea06d80b9262b4c5d18c4317a611cc2218453086610853e8b6f1e3a406836784a10b240ca445084e50d14142021286941e8a02302e580ff00345af05410aa429061fc4097063d0c9203dcc6d00a731fe044078b143a0b6c3628ba097542fd45d00bb51743054e5e0cba201391bf4167059495922b7e63842c48e86⟩,
⟨1743,0xc8033c19a0b004e824411c088,3,0x439494f91ef⟩,
⟨1752,0x4fc21d07f833c1980b0057829811c07a,3,0x487877814ea⟩,
⟨1752,0xdeb6c834d827e12586a42f40fd079033c1600a904e826012208804081c00c2041,43,0x34d4825044b0400535086a91dc1a0e47b8a5686d8214a54c0b2205c914fa2dc400d801a2b242a90a4198ff1e2c4eb0760943a1af03628b5e18e1308e62f4c2118c4308662e8c2286cf302e61187eb0f45⟩,
⟨1061,0x3641a6c13f06a41fa0e006002c0122019,49,0x4c60358320c68206e00d2c17ec37406d818ee1b3cc0b98460b9603fc00d05e00b941fc4097063d0c9203dcc6d00a7022016d86c517412fd45d00be09742054e5e0cba201391bf4167059495922b7e63842c48fd6197c1094c770f45⟩,
⟨1752,0x6eab641a6c0d404641e40ba05802441100700308160082028,16,0x16de275c77389ab1ce639d073587d41f7a3f147a294830fe23b04a1d0e86⟩,
⟨313,0xd9069b01fa0e006002c0122019,70,0xa811667254652880e78d1c1a0817246418a7d0dda2dc478e8c7a0dce31dc3678fd60d28596c65f98ad3174605cc6218bd084a611cc221845308c610cc2106d8054e5f04bc197ea2e845d10ba001390b6c37e800d0f450b961624552059c16525648a4185ca0fe204b831e864901ee636805398ff02203c58c770d781b145af0adf98e1⟩,
⟨1061,0xd9069b03500fd06002c0122019,47,0x5b6ca688f541f9047b867c94ad050c42908530e6b224a3ef47e2936a290617289d6063d0c9203dc760943a0858127416d008c02462fd880f8139014e1fc40970f4531d663b8c6d0b292b24162400d0d781b145af0adf98e1⟩,
⟨313,0x6c834d80fd06002c0122019,53,0x15742dac3b9c61d8e791cf8309c73582d219f23d50c2204252f265d0cba0974002460b685fb05ba0cde407c21601391d6063ac6bc0ec131dc3d14c6d008c003416249b516bc1b142ca45410aa42b2456fcc7094830b941fc409700a731fe044024e8e86⟩,
⟨1061,0xdeb6c874d824b0d484641fa0f207403441600a904c02440e4069024810404001f,47,0x3c5c5b896f80de05b7834b01cd216633f89db0d2b2cfa35c4ab295772ad65c80b8712a61dca39e061d0c3700343d14b5e0d8a29064eb031e864931b46384c7b18423086611cc5d18452e825f04ba10cf91d083ac0c7f8e86⟩,
⟨1481,0x3643a6c08c83801a20c004881a4090019,33,0x69419781bc05fb05bd16de4a6c95187cd1cf00a9c19605cb0b12167059495922b7e638409700f731e263e4c7f81102f925d0cbc197442f825d0867c8e86⟩,
⟨3028,0x6eab643a6c0d485001fa0f207403841a20c005c02440e4020,9,0x15742dac1b8c95316bc16525648adf98e1⟩,
⟨1061,0xd3606a42320fd07403441800b004881c80d2019,19,0x172421285cb16525648adf98e101ee2f50bc19744027263fc08800a729061fc40970589⟩,
⟨1481,0x37adba9d63e9b04961a90b004001fa0f907903c41d00e005e02c01520610278134082020,24,0x2df03c5cb6f0b7121661b9c9c68d712aca55dcab597201e8a4da8b5e18e1290663e4c7f98423086611cc5d1845⟩,
⟨3039,0x369db22d6385e00f20680308168082038,2,0x5310b6f⟩,
⟨1481,0x1bd6da76c874d81a908c83f41e40e807003441800bc05802a41300910340120070020,29,0x5c92e1c3b945ef8cbc18ea63ac5fb129b25464a8473c02a70658362859495922b7e6384c7898f931fe63d8bc197e72e885f04ba10e86⟩,
⟨1061,0x69b035211907e83a01a20c005802440e4019,33,0x28605b417242128bd41d083ac0046001a0b9616246c5059c16525648a4187f1025c029cc7f8110275818f432480f72b7e6368c7081392f065d1067c8e86⟩,
⟨1481,0x3643a6c08c83441800910398184092019,30,0x63b806225421f4073c05a40b520a9c2c4859c16525648adf98e1025c5e4cbe497432f065f9cba20e3c1c9e3af8c7f811005b4023000d0e86⟩,
⟨3028,0x3755b21d3606a42800f207403841a20c005c0244070020,14,0xaba0f1d1dca1b0037109401cf04a98b5e0b292b2456fcc708e86⟩,
⟨1061,0x34d81a908c83f41d00d106002c0122019,26,0x94d8bf71cf017241538db017a83b0c21285890b382ca4ac915bf31c2520c3f8812e014e63e4c7f811002725e0cba20e86⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1061,0x1a6c0d484641fa0e806002c0122019,54,0xb7c0f172aee5c805bc0f1d1dca1b0037109402dbc39e0a6894d423b8509ca568fd421ca47b45b304252f065d107a2858926d45af02ce0b292b24520c2e507f1025c029cc7f8110275818f432480f72b7e6368c7098f60272610cc239817308c62e8c228e86⟩,
⟨1481,0x1bd6d90e9b03f014007e83a01ce0c005c01c4070020,16,0x2df03c5cabb972016f03c7477286c00dc42ca4ac915bf31fe63d84a018e1⟩,
⟨3499,0xd483f41f20f207803a01c80ce06302f01740b80570298148094,13,0x14db28885c90aa995522a384ac8b901843314c6108c5d1845⟩,
⟨3803,0x34d80e006001e40b2019,7,0x37342de8d710b965648adf98e1⟩,
⟨3499,0x1a6c0d483f41d00d006002c0122019,76,0x116c29f41d88ef503ea26b00c80edb1dca36acbf517612efe172472889402dbc39e0a6894d423b849f4a13867d2cb652b44508fd61fa83f747ed03e721ca4b448f6842c16cc3d1400d801a0b9616249b516bc1b142a08552059c16525648a4185ca0fe204b834e80a731fe044078b13ac0c7a192407b95bf31b4638424e81393086611cc0b9846317461142128e86⟩,
⟨3823,0x69b044211807e83801a20c005802440f2019,49,0x14d423b847b8a13887c110a1b8c36a85a42f085f94be217c10de02dbc288050f0658127c59c0edb1f8a3d142e580ff003416242f0059c165263885410aa42b241fc409718f931fe04409d6063d0c9203dcadf98da31c204e467c8eed⟩,
⟨4133,0xdd569b049620d08c03201300790388160082038,14,0x5260e5d31d63b0c5fb0bf716703f147a28d8a31c263e45bb17e5⟩,
⟨3823,0x1a6c0d483f41d00c005802440f2019,36,0x1d8633fc5fb85af0b544094bc08e7817a84a9880f8eef028c00687a298da0b9616246c5059c16525648adf98e129061fc409700f7014e63fc0880139308610946d58e86⟩,
⟨4430,0xd483f41f20f207403841b40b8,2,0xaba16d6⟩,
⟨5669,0x1af4d36092c35211808003e41e80f207402e0130041,18,0x5fb18eb16700760b110d712aca55ac00d0fc51e8a5af0c7098423086611cc5d1845⟩,
⟨6013,0x34d816008c03801a20c004882000b0019,22,0x37805100658127c59c0fc51e8a172c07f801a0b1217802ce0b292b2456fcc7080f731f263fc0880cf9⟩,
⟨1061,0xd3606a41fa0e806002c0122019,55,0x3ad45670cff1d9c1a682d70145293437346b8977d2f865fdcbc197812efe1a442bc89401e2e39e0b92170e1e3a58948a717201dca3bbc6d58425003463682e5858916525648a4187f1025c03dc0538d7931f263fc0880d8a2d7856fcc7098f6027262e8c228e86⟩,
⟨1061,0x69b03520fd06002c0122019,33,0x5af19fe40940a317422f0216543710e78291a3b58a518e6b084a610800d18da0b9616246c5059c16525648adf98e10fe204b807b80a731fe044009c8e86⟩,
⟨313,0x34d80fd06002c0122019,38,0x2d7902519fe524c0a30e842e843ac0bc085950dc439e076b14a31cd63ef42128139003463687e28f450b9616246c5059c16525648adf98e129061fc409700f7014e63fc0880e86⟩,
⟨1061,0x1a6c0748300120019,30,0x2d78cff03400518ba117810b2a1b8874d8ed6294639ac00d05cb0b12362859495922b7e1fc409700f7014e63fc088049e08506360c6d18e1⟩,
⟨3499,0x1a6c11804601d00c003c8164032011,28,0x2c300d947d08bf631d603a076d85aa00943d142e596bc0b382ca4ac915bf31c217283f8812e014e63e4c7f811005ac023000d0d71⟩,
⟨3803,0x69b035211807e8300120019,51,0x2fd8af298eb257c4ed896a008903b059f4aa98dcd28f252688a717201dca36ac4d58d71032a0680046001a0b962ca4ac914830fe204b834e863d0c9203dc0538d7931f263fc0880d8a2d7856fc24f042831b06368c7084253084611cc5d1845⟩,
⟨313,0x1a6c07e8300160019,49,0x5c92dbc3a6ca6894d423b8509c43e009707460240bc197362e885d0c76d98ba308e6114c218f84084a12782140139275800687a298d80b12167059498e215042a90ac914830b941fc4097063d0c9203dcadf98da31c2029cc7f8110⟩,
⟨1481,0x34d811907e0300120019,26,0x35a0ab7006a11d816b0f1008504958046001a31b063682c485e01548167059495922b7e638407b81102e6c5d0cbc19744⟩,
⟨3823,0x1b7ad9007b01f80f007683901780b805802a414c09d048821c102041,6,0x6fd100516dc590473e0e86⟩,
⟨3823,0x6f5846022110e87c032017a07e03c81d00e406d02f01740b805802b415209e04e824410e08103e016808203a,31,0x58049e196972888533cb6396f52df03bc8a3f0f0b14fa3ba85b88b6f1bf4401877790a62dbc623cc5e98c931423c74c7b18fc1e204770a1391ee⟩,
⟨4133,0x6f5b4d81f00d485e82800fc07903a01800b0054827813a09101f00e0060020,38,0xaba0dfa1dd42db83710e7c29a03bbc8ee11ee284e63f0c7b087c1e20221455b8abe1e3a1ad03600f452d78362859498e215042a90ac915bf31c2520cc211843308e605cc230e86⟩,
⟨5669,0x1ba8d3606a42320c005800f4062019,56,0x244c599486a92a31fac32f865f86e70b6c31dcb1b96de1bf45334a68100623b847b843e090f110a2af87a285892d78362859498e215042a90ac9063d0c9203dcadf98da014e610cc23986f30f46108c0b98462f825d082e4813931dc50e8c7b0e7c31f82500c708e86⟩,
⟨3823,0xdeb6c8046022110e87c032017a07e03c81e20e807203681780ba05c02c015a0a904f0274122087040816808203a,4,0x1bf42dc08030eef⟩,
⟨6013,0xd3607c03d810007e03c41d00e707202e81600ac,5,0x14b929f45420a7594ad⟩,
⟨3823,0x1bd6d9069b046022110e87c032017a07e03c81e20e807203681740b0054827813a091040816808203a,8,0x1dde4ea4bbe96de1e8a520cc508f1d⟩,
⟨6013,0x22107883941780b0056829013a091,3,0x53408ee11ee⟩,
⟨6401,0x8c043a10007903c41d00cd05d02c012208a,2,0x8d212a1⟩,
⟨6402,0x34d810007883a01ca0da06802e816009d04d8244110028,15,0x3f50a5690e529a047b4a808b661e943f14c0b98461f08520c3f88f45⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨718,0x1ba8d3604641d00c005800f8032008,63,0x6a45fb02ce0b744a6c67c990218ee64047168e401dde3c7436a962531d639f0c7718fa31f863d800d136a2d782a906c518423086611cc0b98462f265d0c4a010250b925e0cba217ea2e803d287e28f8429063d142e501390220029c31e864931b41a7407b87f1025c167059495922b7e1624c708e86⟩,
⟨1647,0xd3668f81e40f107083681740b004d8244110028,4,0xcde10b0c70849d⟩,
⟨2946,0x1a6c08c83c41d00c005800f8032008,70,0xb3c10d62d205110abc16f52df04298b6f177d284e4ea443e004317ec31dcc7596221bec2e086e6866f32023f142e580ff00344da8b5e18e215042a9031e864901ee636805398f931fe6108c219847317461147c214831e8a17283f8812e2e86172478e8b701e2e2e0036a8ab70b121670bc197441e2004e459495922b7e63841670110⟩,
⟨718,0xd3604641d00c005800f8032008,45,0x15741dce37e873e0e7817042df45b80f1d0daa2adc78802ce128040942c496bc0b382ca434e863d0c9203dcc6d00a731fe04407c20f4a0b94520c3f8812e2b2456fcc708fc51e8a5fa8ba017832e88172409c8e86⟩,
⟨2946,0x3755a6c13304641f80f407903c01d00e106002f81600ac05482441100380170080028008,39,0x50585dd96d9004e50e881383a329762f50ac290e208443d5020f842c00344da8b5e1844317a6108c509843302e61187c214832f065d1024e8fd411422a0855215922b7e63847a28e86⟩,
⟨3823,0xdeb6c834d814007e03c01c00c004c01d4070020,16,0x1a543c4068218fc089639f01538dfa00345af06c515bf31c263fc7598e86⟩,
⟨2946,0xd3604641e00e806002c0032008,49,0x6c016ee25007880e7831ec3bbc5c105cb0b941fc409700a731fe0440bc197440b9204e456f09ac11263b3025e03290cfa02300ac03a80bf60f44baa17400a1e17802c4868a059c03dc07f801a15485d042ce0b292b2456fcc708e86⟩,
⟨718,0x69b02320e806002c0032008,41,0x11ef21ca590c954165b2b0a53a4a768b82243c3f5045089ac0cfa1a2856b0ade059c5af05948a82154818f432480f731b462f4c211817308c3e10ac915bf31c2520c7a285ca0fe204b82e48139⟩,
⟨2946,0x4cc24b0d483f01e20ef06d02e81600af04e824411c088,12,0x23de4394b2192a82cb65614a7494ed317a6108c0b9846⟩,
⟨2946,0xd9109983e01a90bd05001f80f107403801b40c005d02c015e0a604e8260122088043816809004101e00e8070020,16,0x14fa3bc85b80b7125500cb0a810f1d0daa2b7880e0b822b7e62f4c210fd4⟩,
⟨5669,0x6f5843a1f80f807b01f80f207883a01c00cc05f82e016e0b005782b01300910408120082037,13,0xb722af00cb0b7714b92a045420a708a2e29ce63e4c7f8f1d⟩,
⟨1426,0xd3604641e20e806002c005c019,71,0x3c2c5b80b7106586408b6c94ed29d64070b1299011e3a1b54345153013582e0844985920652228443485cb0b1236282ce0b290c7a192407b98da31f263fc0880f4a1f8a6108c2398a1308662e8c228f8429063d14ba097ea2e805da8ba197832e880b68167008c003419bc2e48139014e17283f8812e15042a90ac916bc31c24da8adf8e86⟩,
⟨2946,0x1b2208f03c41c00d104c0244090041017808003e016,8,0x197813945fb032c25464a6cc78867d⟩,
⟨5669,0xd36053029411e066030012208f0360184088037017806401c00c,23,0xdec6428c4d1888165c1d804e50b12362834e98f131f263fc088067d16525648adf98e10a1003dc7eb0f45⟩,
⟨1129,0x1baad3606a42800f207683801800ad05482741300910440180090020,23,0x58885fb0ee731d611a47410df61b9a37e8b5e15922b7e6384c7c9842308e6180c21981730da6220c230e86⟩,
⟨5669,0x69b032014c0a504781e20cc06002c012206c0308120088037017806401c00c,30,0x8728b822c4a14202e58589165263e4c7f81100cde029c2e507f1025c5af09b511ee10f821f8c710a821548564831e864901ee56fcc6d18e1⟩,
⟨6402,0xd9109984961fa0bd058023c0fc07883801b40d105d02440c205a024010407402f010007c032009,12,0xdde29f478c82ec0a203bc8ac28b82255033e42e585e0⟩,
⟨1129,0x69b02320f10740300160019,84,0x28885bd4aaa95852c86596c7eb0fdd21ca64084d589ac2c4a11a485316de299a3a34bbe83d823b847b8a1393a9204a21f033e887e0b2419bc2e5858926d45af06c5059c165263885410aa40d3a18f432480f731b4029cc7c98ff02203d287e29843308e62f4c211817308c3e10ac915bf31c2520c7a285ca0fe204b8baa17972fd45d00bcf17412f065d10be097420b9204e416d008c00de01ec167001a⟩,
⟨1426,0x1bd6d3607c035217c0bd05001f80f207803a01800b0054826012204801c00bc04001f,47,0x34905560b70156e2db480f8d2a1e202fd8687844b31f863ac6bc0ec11cf83a7873c0e8d128047708f714272752409443e067d10fc00687a296bc1b142ca4c710a821548564834e863d0c9256fcc6d18e131f263fcc218e86⟩,
⟨3823,0x69b041214007e03c018006102200f0048019,28,0x1a483c402630d0f089663f077785b61af012fc73e0e78054e38582e580ff00341624b5e0d8a0b382ca4ac915bf31c263fc0880e86⟩,
⟨2924,0x6c881e00e004c0180090041,4,0x31d62fd86fb0b6c⟩,
⟨718,0x34d81190740300160019,51,0x63b8c758bd417ec3d5080f842c16d83bbc194859208d201ec03b82da059c12742e497832fe25fa8ba217412e80023000d05cb0b124da8b5e059c165203dc05398f931fe044009c8f4a1f8a61107c215922b7e6384a418f450b941fc40970e86⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1129,0xd3603c01d00c00580180032009,57,0xaac2fe232106490b77156e5e006950f1017a8072874f0eb231dc31d4c758ec317ec2fdc2110f54203e10b02140b6c05ac0b68046001a31b063682e5858926d4167059480a731e235e4c7c98ff02203628b5e01393088605cc230f842b2456fcc7094831e8a17283f8812e⟩,
⟨1426,0xdeb6bd358e24b10487e02300fc07903a016e0a903001680b203c01c00c8032005,21,0x14792de038c077380fb0b5e3a107880e8203b00728b888eb21d7c63b82e580ff31f263fc6b88e86⟩,
⟨1481,0x34d824b08803c81d00e106c03241600a90440104040008,14,0x12f0cf908503e8480f98d831b45af0c238f842b246384a418f45⟩,
⟨3028,0x1a6c1330814352110070830016007102c8158092019,23,0x107c779049d1d6a0cbc67e85a61e8a023000d16bc2b243628adf98e10b941fc40970139317a6108c0b9846⟩,
⟨1426,0xd3605041e00e806002c00c0019,53,0x18eb0b242fd855b8bd41e2039e0c7b05ba0b925cd84a817822f005dfc55200a71af263e4c7f81101b145af009c98ba308a3e10a4185ca0fe204b802909ac135609d807b85a21ae209e42348589059c172c07f801a0b38636859495922b7e63847a28e86⟩,
⟨1481,0x1bd6d90e9b02800fc078030007c038,11,0x23204a00f101cf063d859495922b7e6384c7f8e86⟩,
⟨1129,0x69b01e00e806002c00c0019,33,0x101f085016e824f05c90b2416882878d7104c209e42348f4531b063682e580ff003416242f00d8a0b382ca4ac915bf31c21fc409700f7014e044009c82ce⟩,
⟨1426,0x37541a907e03c81e00e806d03001700a9044021c0c205a02c8158090019,24,0x2cf03eacb48155b2e442fd8ade18eb28fc343877285ae0b7a16d86b88d7931f26108c21984731a2611470b15bf⟩,
⟨1481,0xdeb6c874d80fc07803000ac03e01c00d8048014,17,0xd2a19fa12dc2600950156e5e04bbf8f100b9263d85520d8a16525648adf98e1⟩,
⟨3028,0x10681f40aa04101c00c8048014,3,0x12dc6950ab7⟩,
⟨3823,0x37ac14107e03e01e0072030815408203a01c00d8048014,13,0xe5d147c2dbc73e0eea31f83c405ea17e512a05e04bbf8e86⟩,
⟨3823,0x6f5b4d81a907e03c01ae0c906002a412c09103901840aa03801b0090040014,25,0x6a51e203b9cc7e0e7c054e3bbc4508fd4218448685948a8215485648adf98e131fe6108c5d1845214a26ac7a28e86⟩,
⟨1129,0x34d80f00740300160019,47,0x2fd87778d3531d634106bc0ec131dc17242878529093e0c280c80b590b240514044846931b402307e285cb01fe00682c485e02d7836282ce0b290d3a03dc05398ff022004e47c215922b7e6384a418f450b941fc409702ce⟩,
⟨1426,0x6c834d80f107403681740b0054827412c09104401680ac048,26,0xaf494cd2efa44f08ee11ee27524a6c7f010d217ec34ac69a98eb1a0835e0a1d18ee30846180c21986d308c3e10a418f45⟩,
⟨1445,0x3643a6c11804601f80e006002040e0019,16,0x2c4437342d28b8716e03c742e596bc16525648adf98e1014e3c40c7b0110⟩,
⟨1426,0x34d80e806002c00b0019,56,0x19fa2f5026009502f025dfc36a85a5156e3c40c7b05920a1e14a43378113093e2ce0185019016b202307e285cb01fe00682c485e026d45af06c50a8215481670594869d0c7a192407b98da014e044009c98471f085648adf98e129063d142e507f1025c0b387558469⟩,
⟨318,0x69b01d00c005802440ac019,32,0x31d634385fb05ae0112168809f066f1e8a023000d136a16522a0855215920b941fc409700a71af263e4c7f81101b145af0adf98e1059c11a46b88592⟩,
⟨618,0x1b21d3608c044221d08c03c41d00c002c80f0032011,37,0x4c004d41688bc0977f2da6027c35a147e0120143c772826704c236ac23b02d61e8a023007f801a0b121780b5e0aa40b382ca4ac915bf31c2520c3f8812e01ee63fc0880d71⟩,
⟨318,0x34d80e806002c0122019,25,0x1450b4404f8337801a1e8a63682e5936a2d782ca45410aa42b2456fcc7085ca0fe204b807b80a7059c11a46b88592⟩,
⟨318,0x1a6c0740300160019,27,0x2adc135049e1e2010a092b013e0b2411a41671847308661087c20f4531b0636859495922b7e6384a4185ca0fe204b80880139⟩,
⟨618,0x34d81180788300160019,16,0x13561f50c23851128745288a518f450b941fc409700a731fe0440212813e⟩,
⟨291,0x3641a6c08c0300160019,27,0x611ca4787d417ec26ac09198eb0a2235e0a1d18ee00343d14c6d05892d78362859495922b7e63842e507f1025c029c212813e⟩,
⟨291,0x1a6c08c0300160019,32,0x16a216bcbf28cfd2f025dfc2ca86e2028c3b5873c012304d40068c6d05cb0b12362859495922b7e63843f8812e01ee029cc7f8110027239ac09f0e86⟩,
⟨618,0x1baad90e9b02800f20748300152020,9,0x6e21cf03b58a518b292b2456fcc708e86⟩,
⟨718,0x34d80f006002c00f2019,40,0x3bc04e00d502da1a082fd82dd044b1ce41b8800d808c0034172cb5e0d8a16525648adf98e11cd65e4cba197e731d663b87580ec104d45e0cba20123027c1fc40970589014e63fc0880e86⟩,
⟨1129,0x1baa07482a40f0070,4,0x1dce39cc73a0e86⟩,
⟨313,0x1a6c06002c00f0019,45,0xf6219f252a003302da1dd42fd82dd0f10203e49f05bb8dfa0d800a9c4a004691e8a023000d0d8a0b382ca4ac915bf31c2172809c8e6b084a3b04c7598ee04d45e0cba20123027c63fc08800a70fe204b82c48e86⟩,
⟨167,0xd360300160019,35,0x1b606fd18470b7419bca510e72059c1b8809c8eb01d8209a8bc197440246109409f058926d45af06c50b2915042a90ac915bf31c217283f8812e014e63fc0880e86⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨291,0xd360504180019,43,0x3b6c5b505c910f8027c04b89ab006a02400ca97362e845e08bc085cb01fe17802ce0b2931c42a0855215920b941fc434e80f7022035383fb15bf084a127816b04280fc8029c09718d831b46384046001a⟩,
⟨313,0xd360460180019,45,0x88510f81ad05b5050f13563b6c13081950b9603fc2f018e215042a902e507f10d3a03dc21282d608506360c6d008c00343c405bb86c0024616244a3059c1d3663fc3fb0b292b2456fcc7092560fc8029c0970110⟩,
⟨144,0x69b0180019,46,0x1d4050b19460e1404b849a0926024012f0a7d2e6c5fa8bdd97542e865d0009c8b7816ee0a9c360012305ac3a6c21407f61a9c1f904a300a731fe044007b812e0b382ca46c50aa42b241624adf808c00346360c6d18e1⟩,
⟨167,0xd36092823204101d00c005802000f8058022008,11,0x25812583a7078a19f443498e100345d00b9b1743⟩,
⟨247,0x69b023207e03881800b405602080c005802000f805802200e,10,0x65184930750029800d17542f765d00b9b1743⟩,
⟨272,0xd3604641fe0fd078027413406002d015808203b00c804401e00d,47,0x60acc2d11d627c84ef40cc8b6c05960e1470d07f41a4e348006d0cfd1d6612d8050809f074663842e580ff0b385d00ba097442f265d0cc7c82d6011800685508a86275639e024f18ff2e8c54c04ab09ac1bf62e5c0480e86⟩,
⟨291,0xd3604641e0090040810407603000f806c03200c,54,0x5fb971c2c4c42689f787f40fe206640418b6c19e809501270f452ed45cd8ba198f90e30172c16b008c15423c749d5863d01760068ba717412e403c405bb95402aac54c06fd8b6e172e024078b8b7824ac3b945bb0e7831fe5d1824f042831b06368c708e86⟩,
⟨272,0x34d811907f83f41e007e03e01e00c005a02080ec06001f00c804401e00d,43,0x22684788e3a1c66346068b0d1d02200f1c1c297442fa45f64ba188ac0c7a02ecba718da31c239e024f18ff2e8c18802e90d772fd41a34ba004b6013e2a1807f801a0b385d044ab09ac1bf62e5c0480e86⟩,
⟨247,0x69b02320f00480204082030016007c032016,54,0x71981f21a2c34f868e80f70750044006d0eb3096c027c09185d21aee139c4ab09ac1e2e37ec7880b7616f02db85bb8e78003603fc2ce17412e8863fcba317542fd45d0092b049e11582a1834680a705ac023000d07180b9610a0c6c18da31c22e5c0480e86⟩,
⟨272,0x4640e4070030017c0ae051026011007c03b01c00dc04001f00b0038010006,23,0x7c83d2882a059213c45e98bcc1a7c0eb81d60d1d2e825dd0bc997ad2e8622b030285f9074a5d50ba00e86⟩,
⟨272,0xd3609282320810380104070030016008003e01600a004401c008,45,0x2c90f4a1e8c5e984f10d2a283070d0da81a4e34a46950d2019fa04404d60eb31bf612d867380980142027c2fc86050750029812583a500360068ba097742ea85d00bc997362f5a5d0cc001744150c1a340538e86⟩,
⟨291,0x20c04081fc0be03e01d80c803e00f,3,0x17506d083d2⟩,
⟨291,0x23208103a81c00c005601f00ec070037010007c02c00f,24,0xc1a2b2827181230f4c13c45060e1a1b50349c6948d2a19fa3accba117f72ee85d50ba018002e88139c4ab0e86⟩,
⟨302,0x37adba9d9083c41a00b805b82c01520a404382040fe041,17,0x16ed2aa45404c2118bc3160426c8c28f1008d23b945c00b7e1f8a63fc78e8eab⟩,
⟨313,0x1a6c08003fc1fa0f107403401740b805b82c01520a4,8,0x2a025350c5694ad3088503884d8f45⟩,
⟨318,0x69b02320f106802e81700b705802a414809004081f80f806403001680ac019,31,0x4e067e8e2a17c03ae8a5181391b503c4000d17402f265d0cbf398002e8863e474298fe31fe127821418d831b4638478e8eab1e2e4958ba30e86⟩,
⟨291,0x34d8119078824010206002b010407603000f806402c00f,64,0x297e5b64a9a9576295a6108c6718c23178503884d91852aac11a45c38b7d1e2c04f878b812e19f21fc41288157013e05743bc84b90246139c4ab1530135837ec6f60fc51e8a03fc2ce0b972e8863fcba317362e86495838c05cb093c0b5821418d831b46384046001a15422a183468f1d154063940480eab⟩,
⟨302,0xd3604642000ff07e83c41740b805b82c00f00300128080022008,14,0x9c846919f21fc41288157013e1de400d18ff2e8c5cd8ba18eab⟩,
⟨313,0x34d826712504642000ff07e83c41700b003f01f00f006102b00f8076038018008003e01600a004401e008,26,0x1c286ed004034986900bb319fa3acc25b012e07a417486bb84e712ac385ca9809ac00345d04bf517402f825d085508a86⟩,
⟨291,0x1a6c0a004641e209002b010407603000f806402c00f,61,0x14e627ce4684c2e98c7305c60a88eb06200746138c12b13bd274a367467796d202725c80abd0f171dca3c403408b6f0d6c048c7e28f4501fe2e5cc7f97462ea85d00b9b174324ac127816b008c1e3a1acc543068d0e30172c2ce13ab0c7a02ec21418d800345d38ba098da31c22a80c728090⟩,
⟨313,0x34d811007f83f41e80f107083041700b004e826812008103080c0040008,20,0x29cc4f9c8d0985d318e60b8c1511d6074609589de93a519de3f147a298d831b4638478e93ab⟩,
⟨302,0x1a6c0a004641e2090030810407603000f806402c00f,63,0x1bb43190385013000805dc0d13096c04b8a9816d20272181431017202af4138c78b8ee51e201a583408b6f0d6c16c407f8b9731fe5d18baa17402f6c5cd8ba197c12e84495824f02d601182a8431e80bb0850636000d174e2e823c743598a860d1a1c602e598da31c2167055018e5012034f068e8123⟩,
⟨318,0x125046410207e03e01c00c005701f00ec070030010007c03201600a003c010006,29,0x26e03e838683d1850507a413c42e909f80b6435dc6d417452ec25dd0bf517402ed45d0cc00174411582a186a20d3c12ac26b06fd8e86⟩,
⟨618,0x3fc1f20f107403601820b805b82c0152087,7,0x611c8569477287e5500aab10a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨318,0x1a6c08c824010207e030015c082030016007c032016,68,0x230a1de4c6704b92a8c3b2478305d407a436882828d7104d41e8c23484f10fe227dc0690b8701f42df478b013e1e2e006c7e28f452e885d08ba298ff2e8c5dd0ba0176a2e86495824f08ac150c1a3455018e502203aac07b859c01fe35106f6153012ac26b06fd80a705ac023000d07180b9610a0c6c18da31c22e5c0480e86⟩,
⟨167,0x34d814008c8240082030016007c032016,40,0xf4c2264565060d09c613c434b89f9027c26b06fd812e02460f1c0880eab01ee1acc3468a861158029c07f859c172e0240bfb97742ea85f48ba007180b960b5821418d831b46384046001a⟩,
⟨247,0x69b04cc14008c830416e09002080ec070030010007c02e008,47,0x6094c2d05df27c804e4aa28aa0079a5c809de8e9b04b03b949d293ab1e203c5c5b70cef1dd818f435b06810d6602ec3468a861542639400d18ff2e8c5d38ba097362e86495824f042831b06368c70869d2da437ec5cb9533⟩,
⟨272,0x2300db03fc1c80c105b825810e036,5,0x16de133c2600aa01533⟩,
⟨167,0x1a6c0a0046412004101800b003e019,86,0xa8114701cd61fc45a5829a1d2422a05668ac91e2e0440acd98c7315c6138c17982e305a60a88eb13bd0c320e8c78805e90c401dd09d295cd04961ad8a6c03ab0150167c4648e9b078a19f445b8ce219d03394677849519f221a401d80f71bf65b484d589ac0a10142429480a71e8a03fc2ce0b97012063fcba317f72ea85d1cbee97402e9c5d04bb517362e86495838c05cb05ac10a0c6c18da31c2023000d0e86⟩,
⟨247,0x674046020508003f41e20dc06082f016e0a905002000fe07002f00f8076031017008003e011,16,0x78e0eac44c860d1ca22b3056716de1d9c5c4cacd894431905fdcbaa17d2⟩,
⟨291,0x6eab643a6c13308c42000f106082f01740b705802a4140096,12,0x295a50f0a7014a327ce40f4c2f184730a6520c8528f45⟩,
⟨247,0x1ba9ce808c02320f1070830416e0a904e82000fe07003080f8076031017008003e011,13,0xf7277a3c40544869a2e8c5fdcba015cd1d9c25109d593a5⟩,
⟨247,0x3753a6c12504641e209d04001c007c03b01880b805002000f806402e011,25,0xf1727c803dcc2d87bc2e26251009193a52b9a37ecb6909ab1358142029498e131fe5d1824f0946090c2a849d58090⟩,
⟨302,0x69b04940ff07883041740a904e80d8062028,16,0x2e2625103de185e30b64f9c9d295402da426ac4d618e1128c520c9d595d3⟩,
⟨318,0x3755b21d36099c4600ff07883841820bc05b82a4076031,15,0x50f4a5195552e26616c4a213e40332385cc70801a128c520c8528f45⟩,
⟨618,0x1baad90e9b04600ff07883801820bc05b82a4140031,13,0x143d29465554b89985b12884fa0c7089462906574c8528f45⟩,
⟨679,0x1c107f83a017c0b805b82c0152087,4,0x308842b4c2d9859⟩,
⟨718,0xdd56c874d823011283fc1e40f105f02dc1600a9,13,0x12e8285c3eccaaa909b226650f4c221850290642947a294a3⟩,
⟨1061,0x3755b21d3608c03500ff07903c41820ba05b82c0152028,14,0x91016f5295a5b787d6943c0fac44cca4190a51e8a528c1671540⟩,
⟨1291,0x23008003fc1e20e8073838017c0b70580298120087,12,0x24a45804a2514fa21465408ad616f52aaa620cc5818ce⟩,
⟨1297,0x6ea76f7a6c11808742320ff07903c41dc0e8072830416e0b0054820007c03c01d808003e016,25,0x3a507ce183490f0ab328f052b478816ee29a05bb4746950831fe5d18baa17402fe25d0455095d3214a3d14aa018b0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<100 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040 else 0x182030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c0490091011e0238046808c011602280448088010e02180428084010602080408080)) else (if page<4 then 0x204040408000ff01fc03f407e00fb01f403e407c00f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c2 else (if page<5 then 0x28e05180a28144028605080a08140027e04f409e013b027404e009b8136026a04d00998131026004bc096812c025604a80948128024e0498092812402440484090011f023c047408e011b0234046408c01170e4e045808a811402260448088810f021c0434086010b021404240840107020c04140820103 else 0x30c06140c20183030406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405245b48148))) else (if page<9 then (if page<7 then 0x38c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187 else (if page<8 then 0x40a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d203a207400e7844b039c07340e601cb039407240e401c7 else 0x48a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206)) else (if page<10 then 0x50c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246 else (if page<11 then 0x58c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149813905240a44148028f051c0a34146028b05140a241440287 else 0x60e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3416602cb05940b2416402c7)))) else (if page<18 then (if page<15 then (if page<13 then 0x6920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832d06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308 else (if page<14 then 0x7140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a else 0x7960f281e483c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b)) else (if page<16 then 0x81610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc else (if page<17 then 0x89811282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c8218843001ee10bc217042d085810ac21504290850109c2130424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c else 0x91a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d))) else (if page<21 then (if page<19 then 0x998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd09782f5025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e else (if page<20 then 0xa14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a428884e809ce13985c104e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd else 0xa9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c851811a6145c28b05150a28144c28905100a1e1438286850c)) else (if page<23 then (if page<22 then 0xb1a16302c5858a0b10161c2c305850b08160c2c105810b0015f82be857c0af615e82bc85780aee15d82ba8574014e15cc2b905710ae015b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c else 0xba217402e785ce0b9a173004805cb0b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca05930b2216402c7858e) else (if page<24 then 0xc221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d2 else 0xca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a18503098612))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xd261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa19503298652 else (if page<27 then 0xdaa1b5036986d20da21b4036706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a00d3e1a7834e869c0d361a6834c86980d2e1a5834a8694 else 0xe2c1c5438a07130e241c44388070f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc4165437086e00dbe1b7836e86dc0db61b6836c86d6)) else (if page<29 then 0xeae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6438c0717 else (if page<30 then 0xf301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac8758 else 0x16cc1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc812e0f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd0799))) else (if page<34 then (if page<32 then 0x1028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f904250fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb866f else (if page<33 then 0x10aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b0815 else 0x1128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c03e5842f885e10ba217042d885a10b2216042b8856)) else (if page<35 then 0x11a8234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845289711148228c45108a11140227c44f089d1138226c44d08991130225c44b0895 else (if page<36 then 0x122624484888910121e2438486813e1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d5 else 0x12a425444a8094f129c25344a6094b129425244a40947128c25144a2026a128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914)))) else (if page<43 then (if page<40 then (if page<38 then 0x132249984c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0011012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa0953 else (if page<39 then 0x13a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c0990992 else 0x142228405078a0e141a28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d1)) else (if page<41 then 0x149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8bdf14683b3c5198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12 else (if page<42 then 0x151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50 else 0x159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90))) else (if page<46 then (if page<44 then 0x161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0 else (if page<45 then 0x16982d2c5a50b4916902d1c5a30b440d422d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5b6032c0dae2cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10 else 0x17222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d07900d945b58b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d)) else (if page<48 then (if page<47 then 0x17a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b99065c2e605cb8b96172a2e505c98b92 else 0x182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c220d45f00bde17ba2f705ed8bda17b22f605eb8bd617aa2f4c5e90bd1) else (if page<49 then 0x18a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12 else 0x192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c52)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x19a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92 else (if page<52 then 0x1a2434446880d0f1a1c34346860d0b1a1434246840d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd2 else 0x1aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d069999001a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d13)) else (if page<54 then 0x1b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d52 else (if page<55 then 0x1ba437446e80dcf1b9c37346e60dcb1b9437246e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba168a36e46dc057f1b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5436a46d40da71b4c36946d20da31b4436806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d92 else 0x1c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50b671bd237a06f38de60d0437946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd3))) else (if page<59 then (if page<57 then 0x1c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e2813ce389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e11 else (if page<58 then 0x1d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e50 else 0x1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a702b78e9b1d343a642348e981d2e3a5874a8e941d263a487488e90)) else (if page<60 then 0x1e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db43b6476c0ed71dac3b5476a0ed31da43b447680ece else (if page<61 then 0x1e9e3d387a68f4c1e96341c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f11 else 0x1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d94b100f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f50)))) else (if page<68 then (if page<65 then (if page<63 then 0x1f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e547ca0f931f243e447c80f8f else (if page<64 then 0x201a4030805900a0efe40248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc142c7ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd0 else 0x209a41305b4104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c409081190222042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e)) else (if page<66 then 0x211a4230845908a211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a24140827904e else (if page<67 then 0x2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85702a7215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e else 0x221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e61b3c87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd))) else (if page<71 then (if page<69 then 0x229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c else (if page<70 then 0x231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c8c80917122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a6914c else 0x239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c)) else (if page<73 then (if page<72 then 0x241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc else 0x249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c) else (if page<74 then 0x25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c86e4127124e049bc937126d24d849ac935126924d0499c932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c else 0x25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c))))) else (if page<87 then (if page<81 then (if page<78 then (if page<76 then 0x26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba4974012325ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc else (if page<77 then 0x26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b else 0x27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b)) else (if page<79 then 0x27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b else (if page<80 then 0x28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb else 0x28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b))) else (if page<84 then (if page<82 then 0x29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0167146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b else (if page<83 then 0x29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b else 0x2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb)) else (if page<85 then 0x2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b else (if page<86 then 0x2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d08a715732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b else 0x2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a)))) else (if page<93 then (if page<90 then (if page<88 then 0x2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca else (if page<89 then 0x2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1216232c445884b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a else 0x2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c)) else (if page<91 then 0x2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c else (if page<92 then 0x2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc else 0x2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c))) else (if page<96 then (if page<94 then 0x2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c else (if page<95 then 0x2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d else 0x3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd)) else (if page<98 then (if page<97 then 0x3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d else 0x3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d) else (if page<99 then 0x3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d else 0x63fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 51, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6387) : wantedMask i=outRhs i := by
  by_cases hh50 : i<3200
  · by_cases hh25 : i<1600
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
          · by_cases hh23 : i<1472
            · by_cases hh22 : i<1408
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
            · by_cases hh24 : i<1536
              · have h := outPg1472 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
    · by_cases hh37 : i<2368
      · by_cases hh31 : i<1984
        · by_cases hh28 : i<1792
          · by_cases hh26 : i<1664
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
        · by_cases hh34 : i<2176
          · by_cases hh32 : i<2048
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · by_cases hh33 : i<2112
              · have h := outPg2048 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := outPg2112 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
          · by_cases hh35 : i<2240
            · have h := outPg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · by_cases hh36 : i<2304
              · have h := outPg2240 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := outPg2304 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
      · by_cases hh43 : i<2752
        · by_cases hh40 : i<2560
          · by_cases hh38 : i<2432
            · have h := outPg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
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
            · by_cases hh42 : i<2688
              · have h := outPg2624 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := outPg2688 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
        · by_cases hh46 : i<2944
          · by_cases hh44 : i<2816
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
          · by_cases hh48 : i<3072
            · by_cases hh47 : i<3008
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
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
  · by_cases hh75 : i<4800
    · by_cases hh62 : i<3968
      · by_cases hh56 : i<3584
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
        · by_cases hh59 : i<3776
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · by_cases hh58 : i<3712
              · have h := outPg3648 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := outPg3712 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
          · by_cases hh60 : i<3840
            · have h := outPg3776 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · by_cases hh61 : i<3904
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := outPg3904 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
      · by_cases hh68 : i<4352
        · by_cases hh65 : i<4160
          · by_cases hh63 : i<4032
            · have h := outPg3968 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · by_cases hh64 : i<4096
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg4096 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
          · by_cases hh66 : i<4224
            · have h := outPg4160 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · by_cases hh67 : i<4288
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg4288 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
        · by_cases hh71 : i<4544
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
          · by_cases hh73 : i<4672
            · by_cases hh72 : i<4608
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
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
    · by_cases hh87 : i<5568
      · by_cases hh81 : i<5184
        · by_cases hh78 : i<4992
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
        · by_cases hh84 : i<5376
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
      · by_cases hh93 : i<5952
        · by_cases hh90 : i<5760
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
        · by_cases hh96 : i<6144
          · by_cases hh94 : i<6016
            · have h := outPg5952 ⟨i-5952,by omega⟩
              rw [show 5952+(i-5952)=i by omega] at h
              exact h
            · by_cases hh95 : i<6080
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
          · by_cases hh98 : i<6272
            · by_cases hh97 : i<6208
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases hh99 : i<6336
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6400, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank52337) j)) : ∀ i<6387, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
