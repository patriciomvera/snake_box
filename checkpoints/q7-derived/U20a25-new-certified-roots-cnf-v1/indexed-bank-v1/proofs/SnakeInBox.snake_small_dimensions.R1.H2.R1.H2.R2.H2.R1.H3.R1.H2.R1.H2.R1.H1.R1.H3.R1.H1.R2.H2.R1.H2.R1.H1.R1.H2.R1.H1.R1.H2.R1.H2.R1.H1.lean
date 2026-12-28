import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c190403019d2f32a90b0c04442114090303c8041c09100c060201b331a101fc0321204311100807380c03328e0b01f119020411070917101b0f16101907092713032f8501eb04400c307f090107201f0c0301c304191004041c0f140d040401f630e601c0160a09070f080336f21c25030503c520020518031d0704042a03061201020c07031b02a201d920010f040b080336fb18240309030907025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d11b010209040c080101c0201c0309050101c02010080705021868601807090305073f01050c0137a401025b200183051305020402040300,553) else (if page<2 then (0x3c01031c01030c01032f8502b301e11e08040602019d2f86039001aa020208070103db2fb103a3105420180702110e050c140b0d070230a40482120e150806021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010102a101a9480107100313080233fb01b6014107100f05080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d0305018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f1805032eea1b02bb166a402010180902070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e1303050e00,532) else (0x35aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e082109032f8502bb01c1030636ff0108061910060333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f1111080301af11200110050301c1061910010e0602019f1c440303019f300c24040334e825020431b473381520050432ff506b20051f060303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b0802202002021801023001031010020208010233e5091728030185060331c6041721070f79070333e50642030e770408050900,507))) else (if page<4 then (0x1c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c04090237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a04075b33ae1b027c0f10230204010902180e020f038507211c050509150902623707071a1a02040121020f0c010201f72f8502b320600187070233fe090e030501a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a01818030433ef0f190f083006025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270a023192743b18040432c51b03cd0214100807191f0a0236da0c44030336e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b0420050334a601b730030401c0271803035b019d329b7c11050332c701af49030434ab01864207180c050700,576) else (if page<5 then (0x42002010c038408020b171e13080236da28020636fa081904060e1f07012d01f931866f1c042c251c0902318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a100b02318a018040200f05035c02fd31d9780f19170a0e0903328a0e180e0c171107091b0a01318a01801f2216221a070136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c0441060e07060236da250335040303ad0403082d050301c708111c0318060133d160100309062f070236de241a031409160701039538040612030315080132fe7c04600748060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100f081b0204011e110236d70711112e05032d33fb01b7030533fb42025a19050533f9300186013018060301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f090714050700,562) else (0x10038c1c09031904062d09012e019d31a93030081878080201f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b04190902319360020501cb31a93030206711070231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e0502019d2f8602d3370709212027090332f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b728020414040b0d0818060234970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a0807120e080230a402f1017930050331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0811040302850804032d050403860d01021906071108090302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020820050300,551)))) else (if page<9 then (if page<7 then (0x2d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f060131ca2907107005022ebb02a7287c0408100f30090231e23128071820060231865b20083d1b0602019d2f8602a3018010300d1a0802318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec202049012807032f8502b30180400f083c0701432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef4041253605012fdb01e01f07030e210a02010209090e080908261202162ef002ea0612300607162ef01a02d0182b02030909161c1b350e0104872f8602e940412806022fac028c183f18110e321808330b0131b87a060859050201f92f8503b3372a05023293441b1204025a31952020210f30070331b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012ef002cb07071a040c2f090916210911310f01038c0c090329050436f2010603a4101904062d050700,581) else (if page<8 then (0x30030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101c02010080703060101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a9083851040335d5404504080f5c07012ed8028a28018008130c115b090102b343020402db1b3d41040201b632fc20401822060232df02db16422819060202f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b33806064f080132df1b02af081f0a0708182226104c0d0133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e313090308050207080309150306022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012844050800,604) else (0x1c0011f18040401c02117070403018e3217220404018e32201801060f020809001e01030e0103060240030102a301c11e19072206012001023e01030e0103060220030102b201c30c111f05021001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e06020180311106080a06013801021801020801023e01031e01030e020803010401013e01021e0102300103101002020e0102380103180103080802030133fe1903050741060233fb42027c30080721080202ff1f2c030121060402ff4020100806060201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c030080721060600,420))) else (if page<10 then (0x31bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f38060201d7190f03023306025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160a1008030199040b21041d060436d70108039101086001900f091f1a0f0f080201c0011f030532dc01c0160a10010e070202eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a0907010a290609060516070201c020100f0306060101ac29040803041d070230e60180402010050303d730dd2702601e11340d140a0204e12fcc0c5f153b410f100506020408070908100903081502019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c020110e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050133fe1007110403348707070a040433fe1702062c5b32ff01e00e0208073f090234b37e3a0107071f02080900,596) else (if page<11 then (0x2d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401c038020501f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a0134880180570a18170601328a183f0a071102150801019d5a30df58683f060232d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060233d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e080700,558) else (0x10100202180840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e03010838020220180202301002023001031008080301400103200206030120100f077d0502020204030131b108473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0131c3113f78040235a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c07210f110f0802039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d241080721080700,455))))) else (if page<18 then (if page<15 then (if page<13 then (0x10010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d0102023330070131f3203737032d060131f3120e78040231f320710726050103c80104032119040f24060103df010403da010403d7010403d2010403cf010403cb01040c02225004040385012120040c06030403050222050134a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a7019102042d33f901df0305339f3801a7030535b129020501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a070133fe170a0730050201e0130507052b060233ef0f1908071917070230a403e3380710050201c0012e030432f004b7020536ef380709040301c0330507040235af722909040536fb041724040f060102bf01af30200a080d07012f8602b277094044060201c12e0907050a060133ef0f190f191f060233fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e040336fb1b0a1a040807070106090302041806070131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad0204084740090700,488) else (if page<14 then (0x1e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010124010122010101801d0b0300,492) else (0x1e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c03050180700c030306380c0800,429))) else (if page<16 then (0x1731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c050401049d2eef03bb131e07031025070504100d000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180700e010504380e0800,432) else (if page<17 then (0x2f8502bb019f241d17060233af010331d9027b030340010320080202019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f090311070030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601025b31b902022dfe03ad020c018005012f851a0380081f050231d3250b151b040f7a08010382200b0213050231ad3f017904012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa08137605012eac03ad02042eac03822b022b6106012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c7403020c0a6a030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c100700,509) else (0x32a967070920050101f00f05051e19060202a73086019d06090807200907110837110f1110024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e06025b30a302d2081603176038090233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b030304041803010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f090137090233946d13601f03150703018060071805132907025b5b02a52ebb02e640290e29081b06180d026e2f8502bb6858050402a13220071701153a20100a0233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f020601c10e3003061b0602338b01802011040430df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090232d001db10120403379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172808110800,505)))) else (if page<21 then (if page<19 then (0x33a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e339031404030395380402120907070131860180041b221a0522080201c0201c030306060113038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b2008194926080133c401032e3380061277050233cd010333ae4f02033398010432911802040612370303019d2f8603ad022b40060233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa070920110500,478) else (if page<20 then (0x1bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288127103023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0132ef01020c212010160412140803410e01028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407011d01893209040336e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e33903011305020395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090510080132ac245c5f081a070107100c0b01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d0309120309140800,441) else (0x200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109160800,427))) else (if page<23 then (if page<22 then (0x432eac038a03032eef02ea202001890501328a01022d31df02022eef02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f1012060742060330fa5f202021050530b765202003183f0a07180a01018a31d502d2380199050230a303a317086110060131e120018503023288010431db047c030201f7319f38060e70060230a31a02b1182711077b02100a022eac02eb48572005060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f060170300,535) else (0x32f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232c40180402707050232ac01b0103f030202210801329118020333ae06126f0402400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a07200a060202be32ce2e10511f32070301f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101e00f1003021329070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f85038a200189180500,514)) else (if page<24 then (0x39e0106039b010603921c02011130060134d4350321040136dd0105039f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e03040434c9033f02011b03031a090033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f28190600,431) else (0x2020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e30050230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e0402018931bc206f1005024331dc020431df40020431bc207d03030180403c0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd1c020111301a0700,417)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x2d33ad01fc0c03444c07031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202020e0202080830030133a12b40121a240602038c0b060605202407014001020420020133cd7c010b08301f070136d703221d031e0601028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a242060810060608700901442eac03a31027163f070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271021c070003af0102202002023c01031c0402023e01031e0201801b0400,440) else (if page<27 then (0x1c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d0401328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f030135af3c401f070514070202060c060d01039023084f20031e07000180010134e804401d0400,500) else (0x35f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230a3028b4838053b1040080230a102bb01802f18050330e60180063d0419060235af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c070235f76001020c1012110709020c0c0132d40180180711102f09200900,585))) else (if page<29 then (0x2043703032eef03bb020432880105020c0204328c082f030320202003012f8a02b10f17190978070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030136d80e090106200a070f0901133810700402338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006010286018060030532ee0838410f10063b080101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f0901370901328f6f110f044d1f0507350a010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f0309053007010180601f03060b06020180601f060c05032f8501eb01e01f090906032d2e32a93e01801f0a1f070a071f0b0601022d110101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c1b200b00,564) else (if page<30 then (0x31c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef02f04b03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c40103383b02032540020101b55b30a402d11e321111273f0a010180023e03010180010320043c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a08480403328804372020210600,380) else (0x39e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d080403603030300107070326090001800101500101080102044002011801011401010e0101400802012d34a107111020018f07023c01023808020204042503002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237010605060101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c06022ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d0207086d0801018b01c0182718050427041418096706014302a50915202202090d0902270414180a66210700,454)))) else (if page<34 then (if page<32 then (0x33b209710303370920510612060107051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630e060131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301028a01df081d04010403090901041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408074904140a0230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20806012120260700,409) else (if page<33 then (0x400103100206030133d9018a2e0b04024001031004020236eb042711030429070035b1102001a1040130a102da40030230a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c04590502019e01052e70329f205105022ed4038620072a0a4618080131fa1076030232a302046d040232ec3f050507100103025f13280c00,490) else (0x2d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c060335aa0809101705022ff301e010511610110f180901400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb400203300103019d2f8602f6742010060233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022f9202aa0608095f06052d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b14241206290d00,483))) else (if page<36 then (if page<35 then (0x1f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711050433cf08701008070731290900,412) else (0x18001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c0309382c0600,375)) else (if page<37 then (0x33b301f00906031e060201f00f03021c050232f37c010e04042d33b101f1020c05040192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0232ee080188030535ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d050535a3010d010918060301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e2807022ef102a138080f21070f29090332f37c010e1018060231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a1806070201f00f0c18041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f60810180811070132f10e224e220e12070201885832f10e224e22110f0e0a0101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080201f731e1091b0420283019090235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00,608) else (0x1008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070235d608300818180a260803018933994003050188339a330d501020070201bb440908101b060234ac350505174817070235a90811100f0818180a260a0434a10811100f0818180a16100b15100e0118181f310f0501018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031f3120e780401018858338e104011500701339f1d1040110f09070201f00f03020438060132ac0180471831050132e102d10711090404301f1011300c015b33b301f00708031e20300900,479))))) else (if page<44 then (if page<41 then (if page<39 then (0xe2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d01818080a0e1f490b0901338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b1f0402019d018831b0030431fa17101018050233c622154004011004020202023c310400,497) else (if page<40 then (0x348818103069200137080004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b118040311060601110903019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b0602018701a60f08200a07070a180a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f0707100503019d2f8703810e0a0b0d070302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e210151360a00,562) else (0x2f33a9019202640721070333d473071110050301ff050d0f0f12060132f95506570402338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a091d050201ff0e0a0c040333ef01021f02011a070231b8220e270307050207222f0b0334a20f31482105032d33a901ff080404348821780e0119060334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080335901b027c0e050435a4020b0136050235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0601030692001370800,528))) else (if page<42 then (0x2ef00391090818113f070201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c600301029f06012e1207071b07090202a6202029060150070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d09012d33a901f807181806025b32cf01f80708171107022d33a901f807210f12370800,519) else (if page<43 then (0x4040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050234a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b80180080633050201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e110a0132a4200180410f0f050c08010230fd02cc060857193f09380a00,528) else (0x2eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea401056050131b001d9070907030c0a4c09017c040202020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030135aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050102ea30c50282011d22391010270a0101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101ff0c1014140501329b0e67030202f033105708390600,499)))) else (if page<47 then (if page<45 then (0x32e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811102f48080335aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050231d17c7c071110172819240a0301fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac04903b0400,510) else (if page<46 then (0x1c03f030e04032d3001c00f050427070502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040230f301f92620040501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005010e3011010906124e08015d01c0011a24070a0b1b09025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c3f28080a0a021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01061220112a46060131bb03040805040e0217470a02019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233d0110d0317071a02033b0a0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c1020060131c2196001020d0b0409180a01039a0206010508040408040a020565021440050001803f0200,619) else (0x1b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf01860277210116080103880c11030d050201a0070a07070613070133d01906017803020c0f090135af018912030335af0197020401ff180414040201ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0131fa1937091f050234a506780718050333d85101930418050233ef070204019e32a929061f050333d10197071104022f8502b301800e32050334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909012ed402e70f410704650701030108151b071a070201fd0f3005040401c03f03020405030c0c091b07050401fd0f300502021860400900,514))) else (if page<49 then (if page<48 then (0x40200202021e0202041c020208180202101060030131a937290707092749080101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030102060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080135d80677200402021e0202041c0202081802021010020201ff03020c0705022ef14d0501ff05067e0b04200a0134b2101769040201b630a102db180f3039070201b630a102db2750191f07012fc301f807110e025801051c0a022fc301fb030179010f0b04031d0b0101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040333a13067030401ff031504051b060101ff0c0c0a040234c901020418061a07012e33fb081006591116080234d00105018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff08021717410700,499) else (0x80102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870410400,347)) else (if page<50 then (0x804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a01802012010470300,433) else (0x4010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020303d931e101870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030233cf06027e040335aa0104038c010433d50277030432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134a220018018040130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197070110050101f801061111050201f80712060a050220010308020e03013680361c0d040120040c490400,363))))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then (0x1895b33c6406002021008015b34a70c76011d0f070120010304020e03015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120104b0300,551) else (if page<53 then (0x101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04104d0400,411) else (0x349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b0303020457030331d501e0100f4117060330f7019401c20d070a100f0901160b03100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f03020418060130a402d2190710310810240c0a010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208184f0400,391))) else (if page<55 then (0x5b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d02540500,371) else (if page<56 then (0x31d940103604012eef1a02e120100f09012c09017c040202020220030118010135af7c0f0c0a050131c20198020230ff02c9206107180607011c0102319f01fe070833075607031e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b041804022ff1181b4e01fd03030903067413070d01349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050101f807030e1005012ef01b018801a70f31181020180a0201ff03050907090601442eab01eb01d0100f10030609012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d41570500,430) else (0x5b319702c80e1138060301a001901f090f19100f0803011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e050235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c020460060001800101040418030108081003016020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a0907012ed44302a702027a0f020d035e0b000180010104021e0301040802020206180301181b02d1018d040204100202020e1003016020020234cc010301f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e5b0600,483)))) else (if page<60 then (if page<58 then (0x3011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e00127040430070231e901e01f070209022d0802018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a0710400b0131e901e028030602b00e1109040430070302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070230fe02d91e0b082302030803080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132ef0102150e0208072009162a0c0132b101be2317071106021f0302043807030e280901319902b10207150a0e07045b33c7180a0202030a0420220b020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071227600b00,625) else (if page<59 then (0x35e601022d35bd02022d35bb020234e301023489010234dd010333d4018d02025b34bf020334bd01042f34bb027e04022f34b0082063050233ce1f014033050231d90180020334ba403112040235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a026407001c4e0401fb03011101018609010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301043c020208380202103040030120230e07090109050a260a0101b534a5047720050102021c030135ab027b080402020602020404180301280102020e0202040c0202080810030131ba0801890f04012ed402ee02042ebd01820301fc03010189070331be03010a7f0b046108001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f0302040870600800,356) else (0x40c0403012d32ab01ff100809170a4602026d0c0033d1010301e333cf08018704010180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060133d70277030233a7010332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020234ab0186020335aa010403940701080401100402020202046904006f2ee50202592ee30180030101e130a41b02cf07020f110f0b0215070f0968100001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e640700,412))) else (if page<62 then (if page<61 then (0x3585067a030234b1094031040234a30e1a210e030d030e100a02338101fc0608064f210406720a000180010132f6204028040131e902820213300820070130a41b02b7071107030e30120a022ef002cf1407060337080909160b0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206086d0400,430) else (0x2020479040035b00102358701022d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c34080135bf01032d34ba0203018934af0940040235c1010431e82020030231d101f80e1802200f31080133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e100801339520111012050234ff0d12291807050d0f780a0001800101020602770400018001012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018006720500,453)) else (if page<63 then (0x3a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e01008070305015b02e82ef102d1490721020186090001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b00018001011c03c9020232e1038b3e030232e1018a01c00f58081008790900,480) else (0x804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e0218050211080201e11707050c05022eea1b01b2019804062eea1b516a018f10303008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f38070504180805090902580801d8080305080304082c0d0c030f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b801012eef02f055030101d719020401e010080741050133c707110e02203207012eef039d0226040101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c0201807040201c0201e0111050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f070201e9070907080b060101c020100f040201c0201e0109050131be0401860300,531))))) else (if page<70 then (if page<67 then (if page<65 then (0x32fa29080a0e10080703200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e03045001af110709170a0e08030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c00206018801b60207019f0a3003050289010730a901087901c02e020807060301f1070304210101870700,462) else (if page<66 then (0x1bd0a160a180503019f1038030401af1120070a050301c0200717040401a101b21224030403050909010e0c02028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f03041802170304281703070717060302ac2237030402d90820030509100f110810060402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a0203090c022002010f0c01020904090a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f030701870900,501) else (0x1e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a0a180e0a01870700,514))) else (if page<68 then (0x1c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e021001870400,398) else (if page<69 then (0x70402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e2306020105190a190601050c0902080d100f2005030117020807081807032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c142805021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e05032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f1070304101201870700,487) else (0x1907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c030903030204090101a7013711031c060202c9102f09070f0602318e0d1a0a0e0a0e0703018d0401bc04120a04100b070a0201980401a403101904060207090f03040201881000018419d40201018419d3020101e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b07012d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201b531d101ff1818050401f709190f0818060232ae01c3020631f3018801b61a0807060408070d0b04110603018801b629020f05032f8a3510240401c403090408040c0f08090f0331e801e10f2116020f07025001a807210f05044f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c09200406043198080802a206112e0208072201870c00,529)))) else (if page<73 then (if page<71 then (0x182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b629060530bf02be020a019801a60a0e0208071118090332b101be022117050301bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f070201bb019609111f020f10010e0a02308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f050401880700,576) else (if page<72 then (0x2d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e030108043c0301380820030108021e03010804020202021c0301103002022010020238081003014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a040307070a030d0f110704019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301c0010507060b38040403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a08060906020830030213050402b13f030e0703061801880900,449) else (0x1a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c02220401318e01f90e020807200702030c18090318060201e130f602b0080711060202b1070831090e060202bb37020402e3070908040202be1e020407240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c0806032d31f202b8030e2a0707071f0a0102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102b20241050902121008010711200a0e050302c9100f190710060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c9270304080403210318060301e130be02e80f020f06037901e702080e180602029107090f191006030e2908030213090f080202d908180810070807080102ca0711101a011d01090804018a0c00,507))) else (if page<75 then (if page<74 then (0x408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c0700018b010031a502a50e02023330070102a6070315021902082d090102bb30070927018a0600,406) else (0x2e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004031c01030c0440030120023e0301200103100838018d0400,413)) else (if page<76 then (0x2001031010020202a40f05042c0f09031009012f8502e3100305071910080201c03f0505080f0f070140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d9211703031001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f04032d018101c2200c0e0201090301910b00369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201e130a402cb070712061108180b0b0401c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c03090401900b00,518) else (0x2ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030101ff090310251b060132c503020c102f06022fd81b4f01fd020903090c20130b02400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f85038a020320201001910400,419)))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then (0x6110a060111052b08010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020705160601110f1e080201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b4010602b13804060e1001940700,444) else (if page<79 then (0x31ef400202083802022f85038a0203202002022018020202a8021e1d0a0e0308080102e71f0603080729070202cd1b1d030202a8071110190701170802018b01c02602171110070801400103200206030134a6041844040201bb061f011e0502018b0201c03d070406021109024001032004020201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d7101811072906012ef01a02b10711081f18050c0a01351001ec030301090f2005040606030d0f0202be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030140041c030103c00102081010030133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e3001960b00,443) else (0x3b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f80703021348060131d101f807050c050301a907070a0e4106011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b003040729050220010308010301b53393020402af180110040230ca02b41007020f0602020e020202cb09070303040c020202ab28020402af010602a81d07080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02012702ab180719070a17080102cb0601140508070820090210010232ef07090f072908070232812001c7110719060332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b01990800,414))) else (if page<81 then (0x202004030160019c03211d041b070260019c0328280d060201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050131cd0401f80303010d0414390a0110010202af1c020930050131d101f80304110b1c070231cd0401fb04111f0826080101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b0600,444) else (if page<82 then (0x4e01fd3f05130502018b01c31c2011050304070928030e070901a009001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c030809270601019c040709110b0c2408014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4301d030907019d0700,415) else (0x2cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad080403180425070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090101c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e200505071001a00800,451)))) else (if page<86 then (if page<84 then (0x1c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e040434a30e01050616180807090201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102bf010302b445020202c03d040301a50500,385) else (if page<85 then (0x1e5020809073006012d32ab01f8010605032d32ab01f803042106020191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e060102b007071107042d07012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb0708171120080102a80c0c030302bc080403211b060101ff06023004025001af08090106091718090133b301024001020810020102b007070a0707022008022f8a02c02808090f060101990721030302b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050302b70819170a0502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a083706022e308d02c91f04032e32cc1804020b06030f0c180419050231c401b60a1f1205032d32aa028011270a0707080101f00f030207360602400103100206030140010310040401a90400,442) else (0x1fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c01a90400,397))) else (if page<88 then (if page<87 then (0x41c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f0504191f060101f00f03061b0502030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c11070132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f09182001ae0600,465) else (0x2501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e0208030101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201f901050107110d16080201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e2001b10400,437)) else (if page<89 then (0x402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f8030601e1010601c1010601a90702055b31cf01f80106110e070330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a0701080103021030030102a402132d01b70500,510) else (0x31cd01ff040d0b0b15070101ff0301180c050201fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030c0c0a1f060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e020401bb0400,461))))) else (if page<96 then (if page<93 then (if page<91 then (0x101002021e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e021701c10800,346) else (if page<92 then (0x10020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501319902b0020830a45301f801020408090e110a01101002021808020233d01f020302b70718030333e8070110040120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021001c70300,347) else (0x2a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220020201cd0400,334))) else (if page<94 then (0x31cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b00403111001d40600,361) else (if page<95 then (0x40c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de0700,315) else (0x1f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e01ed0400,293)))) else (if page<99 then (if page<97 then (0x1c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5029b0200,280) else (if page<98 then (0x1af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c602c70200,278) else (0x1a4010101a00101019c01010197010101940101018f038d020001a8010101a40101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed0200,278))) else (if page<101 then (if page<100 then (0x18001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f0200,263) else (0x5301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200,216)) else (if page<102 then (0x1b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701015901012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012304810200,242)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6581 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6581, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3724,0xcdd87e41fa0fa07c81c00ca061,43,0x5a50b680c68190e37980e216a619d85c088b717151d180040caf191d32e864487df996a32d065b0cda19ab1b423c88cce199933523c2c7a68f831d1c36746c28df92f323b44be719a2333a6668cc79243⟩,
⟨3752,0x19bb12503f41f40f903801940c2041,16,0x1d502f6c7858f4d1f065e6476897ce33446674ccd198f1d1a5f587458e8c⟩,
⟨3030,0x33760fd07d03e410007f03801940c2041,29,0x1712284c5bf46f493ff1d5034cc69f0bd61b423c88cce199933523c2cbe719a21e9a3e0c7470d9d1b0a37e4cce999a331e3a347458e8c⟩,
⟨3561,0xcdd83f41f40f903801940c2040,43,0x33b00e2170200205c54caf0fbf1bd265d8cbc16571bcc508cb42165d27fe2e4c5cc19b433563c88cce199933523c2c7a68f831d1c36746c28df92f323b44be719a2333a6668cc78e8d2fac3a2c7461243⟩,
⟨3030,0xcdd83f41f40f903f81c00ca061,3,0x2f585f00de9⟩,
⟨3031,0x19bb13f83f41f207f03801940c2041,47,0x136c6760de60352039cb810bd700206578cb48fbf32e065bccb90f89283450b89ff8d3e1f38660cb8a8d33336866ac791199c333266a47858f4d1f063a386ce8d851bf25e6476897ce33446674ccd198f1f622f585f01243⟩,
⟨3723,0x337627e133092c3f010007d83e41e80e80738350198041,17,0xadb2db45778a8f975d2c265d5cb9c8633285c3e2c60493ff0c066674ccd198f⟩,
⟨3723,0x66ec4fc1f807e83ec1f20cc03801940c2041,42,0xcaf8fbe2b5c0040adc17af03885910b150de61d385d7cb16975c2f1659e074599b433563684791199c333266a47858f4d1f063a386ce8d851bf25e6476897ce3344667474697d619d86668cc79243⟩,
⟨3031,0x19bb07e83e419807f03801940c2041,55,0x1dc038c8c091a7c5e2c69890322da64c9cb680d6d23b65a508b60c68190e37980e216a600206474c890fbf32d465a0cb60e8b1a0433b0c3c99b433563684791199c333266a47858f4d1f0636746c28df92f323b44be719a2333a6668cc78e8d17ac2f805eb9243⟩,
⟨3723,0xd2166ec4961f907c83b01ce0da06c03340fe070030812008203a,43,0x23d447306e60ee056444aa902d2e443170a9290172d9c31a0cc71839336866ac791199c333266a478597ce33443d347c18e8e17c06474caf196a181245bcb9c8da11b0a37e4cce999a331e3efccb61243⟩,
⟨3724,0x1f908003e41e20ec074039c1740a9,12,0x29fc5360899951f32ce65a4c7c8fbf32d86578cb51243⟩,
⟨3723,0xcdd892c3f20fb07c83b01ce0cd03f81c00c2041,38,0x74596dd196c05544aa882f1d182b783198f89283450b860493ff0c066088cda19ab1e446670ccc99a91e165f38cd1199d33343d34cc78f831d1c3ec4cb6996700203efccb61243⟩,
⟨3723,0x19bb0fc83f41f207f03801940c2041,21,0x167c2f1659e0745997432d05e647688e8d17ac5c485eb8f2233386664be719a933446674ccd198f⟩,
⟨3035,0x337624a0fc03f41f20cd03801940c2041,24,0x2f5e2f6cb15167c2c5a5e2cb3c0f2233386664cd48f0b1e9a3e0c74717991da25f38cd1199d3334663c74697d6⟩,
⟨3031,0xcdd83f41f207f03801940c2041,43,0xa601738621114431a056d882f2db45778a8f8acc2eba584cbab9739285c30249ff860317b63a2c5eb8be0069060e4cda19ab1b4236146fc8f0b1e9a3e0c74717991da25f38cd1199d3334663cbeb0bd6⟩,
⟨3030,0x66ec1fa0f903f81c00ca061,56,0x29c45634a7792392af2502496292ef22de51a85c58b6b16f265d07df991031da636ccb4996832ce65b0b0997572b705ce4a0d142e2cba58b475313ff17262e605eb8bd62fac36846c28df91e446670ccc99a91e163d347c18e8e2f323b44be719a2333a6668cc79243⟩,
⟨3031,0x3f40fc07d826c0fe07d,4,0x28343e287c70fb1⟩,
⟨3035,0x69bc4cc1c80e006802000f107403801820bb05c021c090040,13,0xc5c258a4c74b2106400c84523c5b8864418d0180c9ff8b98⟩,
⟨3723,0xcdd87e41f207f03801940c2040,55,0x48f438d0fad0f185c545ae959d2b3c56e05ed8bd72c5a3a989ff8b93173061e4791199c333266a47858f4d1f063a38bcc8ed12f9c3a347090e9631da6440cb69967323a6578cb50c68190e07380080fbf32d83ea45eb0d85336866accd1199d333437e4cc79243⟩,
⟨3723,0x66ec3f20f903f81c00ca061,52,0x10ca0ad84178992206a0c08ad690172d9c3b187818bd017a83a2c8b60c68190e37980e7014500206578c8e8fbf32d465b0c5519b41e446670ccc99a91e163d347c18e8e1b3a36146fc97991da25f387090e961f522f58cd599a2333a6668cc79243⟩,
⟨3724,0xcdd83e410e07f03801940c2041,54,0x417829d206a0c0880b991c32ba5c88b6716c52f5e27dc634175d2bfc321c6f301ce00206088791199c333266a47858f4d1f063a38bcc8ed12f9c3a2c5e80f030f6422b446a0bd41d2c36746c28df915ec2f3c70918aa33683ea45eb19ab33446674ccd198f⟩,
⟨3724,0x66ec1f207f03801940c2041,71,0x27cc36489462ba83008a87099229ec5834b1515ad2e443d78b82962d165a5e2cb3c08fb1a7c33b869897152e026404cad87681f7e3eec7dd0e8c11ea22b47c70af611a83c0c5e80bac179e2f50c1c98aa316266d0791199c333266a47858f4d1f063a386ce8d851bf25e6476897ce1d1a384874b0fa917ac66accd1199d3334663c7459243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2883,0x33760f903f81c00ca061,58,0x58708d4119a22b447f945a17166440c8519602b3c56e0322147b285c59e8b300c682c3a5880aff0c871bcc2d0c317962d1d4c4ffc3018b9317303a307458e961c243ea45eb0fb1315466d0cd58f2233386664cd48f0b2f9c66887a68f831d1c36746c28df9333a6668cc78e8d⟩,
⟨3030,0x19bb0fc03e419207d03801940c2040,35,0x3ef0cbd80102efe0738a15942e1bcc59e8b1119b41b0a37e4791199c333266a478597ce1e9a3e0c7470ed11f602d0ccd599a2333a6668cc793ff173058b45c99243⟩,
⟨3030,0xcdd83e419207d03801940c2040,51,0x5a988ed95a41bcc56e00e70bdb22d840dc008195e323a64487df991031da65a8cb4196c17ac66d06d08d851bf23c2c7a68f831d1c3a34bd897992f423ec05a199ab1e446670ccc99a933443b44be7199d3334663c7530b982c5a2e4c65b1243⟩,
⟨3030,0x66ec1f20c903801940c2040,33,0x15b02b7065a8b23162a2dac37a4beb0fa917ac3c88cce199933523c2c7a68f831d1c3a34bd88fb0168666acbcc8ed12f9c6688cce999a331e2e60b168b93⟩,
⟨3561,0x66ec1fa0f903801940c2040,43,0x5ac417801032bc45007df95b832d465a0cb616462c5437a4beb19b41e446670ccc99a91e163d347c18e8e1b3a3614bd88fb0168666acbcc8ed12f9c6688cce999a2c5a2e4c6438c6817ac663c6fc9243⟩,
⟨3723,0x337624b08003f01e20ee07403641900c105e02e01600a40430194088024,25,0xfb723e647b48e2882f11441e9caae14852b5c56d0ad219ab33446674ccd198f1da262d4c7a190b32a2656c7dd1243⟩,
⟨3030,0x33760f903801940c2040,54,0x15f02e7114420bca8709921d165354b30162a2c48659c7df8fba09e013cc00804e503603ea46f48c19190e31a05eb162d17262e601a41822336836146fc8f0b1e9a3e0c74717b12f325e847d80b4333563c88cce19993352668876897ce333a6668cc79243⟩,
⟨3561,0x353a24a08003fc1f80f607883a01c20be03a01940c2041,23,0x6578cbe17222cd03c0cb828f9a161a33b05e78b1817be38485d68fa9315466d0cd597a133443b44be7199d⟩,
⟨3723,0x66ec1f20c105881c00ca061,31,0x59187540de9180456e0791199c333266a47858f4d1f063a386ce8d851bf25ec47d80b4333565e6476897ce33446674ccd198f2f1630245eb0e8d⟩,
⟨3724,0x66ec1fa0f906081c00ca061,45,0x10c329ca4e048b7973e1f7e5d7cb9c996a32d0659ccb617722c543aa0beb0da11b0a37e47858f4d1f063a38bd897992f423ec05a199ab1e446670ccc99a933443b44be7199d3334663cb16978b18122f587469243⟩,
⟨3723,0x33760f906081c00ca061,42,0xb9f15a732b85c14ad20f9a19d82f3c7090bad1f523a30745978b181262a8cda0da11b0a37e47858f4d1f063a3874697b12f325e847d80b4333563c88cce19993352668876897ce333a6668cc78bd6⟩,
⟨3724,0x66ec3e20f903e81c00ca061,27,0x37980e7175d002065a47df995d32c066d06c28df91e163d347c18e8e2f623ec05a199ab2f323b44be719a2333a6668cc79243⟩,
⟨1818,0x33760fc07c81c00ca061,45,0x1b00020321c3b40c680e345b38b910e8c1e062c346760b1817be38485d68fa930f262a8cda0f0b1e9a3e0c7470d9d1b0a37e4bd08fb0168666ac791199c333266a4cd10ed12f9c6674ccd198f17ac3a98b3c0e8b⟩,
⟨3030,0x66ec3e00f906681c00ca061,53,0x2e7105e0b68aa702391f7e000000801af190e34086340ccf2d9c35b469897152e445c08b890348309466d07858f4d1f063a386ce8d851bf23a34bd897992f423ec05a199ab1e446670ccc99a933443b44be7199d3334663cb3c0e8b1f5c5f5838d1243⟩,
⟨3724,0x66ec1f20cc04301c00ca061,50,0x2a106b409de13b038984e2279c3798b15175d32ce66243b40fba1f8061e4cda0f0b1e9a3e0c7470d9d2f625e6476897ce0c064ffc75317d6183e36146fc8d0219e034ccb7f16781d161c687d80b4333566688cce8e8d19d86668cc79243⟩,
⟨3724,0x33760f906601c00ca061,45,0x1018206e6474c8916d632d465a0cb38c682eba321c6f301c400203a3067619b41b423c2c7a68f831d1c36746c28df91d1a5ec4bcc97a11f602d0ccd58f2233386664cd499a21da25f38cce999a331e59e0745871a⟩,
⟨1818,0x19bb07c81c00ca061,51,0x2b6c26816e02a3e2b304fb814501ce50b4b1515ff002065d0cb48fbf32b86574cad996017ac5c4874617d60e344ffcb3c0e8b2f623ec05a197991b3a3b44cda19ab1b0a37e4791199c333266a478597ce33446674ccd0f4d331e3e0c7471243⟩,
⟨2883,0xcdd87c41f20f10728334172067,21,0x15f18d027dc41794b92bbc547ca661822336866accd1199d3334663cbd4995c00203efccb01243⟩,
⟨3030,0x1bab0f884001e80f107603941b607403081600aa049,15,0x4ffcb3c142c2d0e3ea470d01b0035e66d0cba195c00203efccb01243⟩,
⟨3723,0x6b244420f107283641ac0d4066832413604c,5,0xce928505090be71926⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3030,0x66ec3e20f906681d00e0061,61,0x94f09a00a944ff08652f162e609ff8e8b00de13947d4882f2ca053143da14cd29725b786340bd603886088cda19ab32e8657007380101f7e6580b880de62c385ce4b098b431d763c88cce199933523c2cbe70f4d1f065ea4761071a33446640cb4995d1d1c36846c28df9333a6668cc79243⟩,
⟨3723,0x3f810007e83c41ca0db,5,0x167827fe5974a161650⟩,
⟨2883,0x33761f107c83340e0061,33,0xe8b1f5236805eb17392c262d0ccd58da11b0a37e4791199c333266a478597ce1e9a3e0c7470ebb2f523b0838d19a2333a6668cc7999032d26574cba195c⟩,
⟨3030,0x33761f107e83e40e0061,64,0x121a26a84aa87b915ee297450b8be01f123ec0a0d16e027fe1f24b4d0b932cf027dc41794b42cb258b4aef151f299858b056616132e723a2cbd3182f307266d0cd58da11b0a37e4791199c333266a478597ce1e9a3e0c7470ebb2f523b0838d19a2333a6668cc7999032da656cc89996932ba65d0cae0b43⟩,
⟨2883,0x19bb0f883e40e0061,52,0x11742434469095517a8134058c0bdf027e2e4c417962d159827dca9c16202bfc37982728da01f522f580d30d0219d82d0c073801032d23efccae9960307262a8cda19ab1b0a37e478597ce1e9a3e0c74717a91d841c68cd1199d3334663ccc81243⟩,
⟨3030,0x33760f905c81f40c204d,27,0x243445d095511a418bc5ea0b1817be180c5c996782c5a5778a8f8acc307262a8cda19ab334438486d00d851bf26674ccd198f⟩,
⟨3724,0x66ec46022c08003f01e80f1072836c1b20cc06001d00c2020,27,0x52b46b294c5245e3c0c38a062717a819105ef8ea627fe180c5c9967830f262a8cda0e121f5266accd1199d3334663c6f31243⟩,
⟨3725,0x2300e204001e80f107603a01ca0d906a03301600a4,3,0x5a68a5694b7⟩,
⟨3752,0x1a6f06603200ce06102c0154010007,12,0x5a408ec60a8d6518d06128cda19ab33446674676199a⟩,
⟨4416,0x1a6f0f804001e80f107403941b20cc06082e015207d03381840aa007,42,0x5820b1817165784b1f8fcf246c53c0ad711fc1d5055d47818e8d06044714a5414c52a1c62a86d097a21c243ef07df98f4321664447dd18ef1f7600400e20de6336866accd1199d19d866686d01243⟩,
⟨4589,0x5f00fa06c03081700aa041,2,0x5820b18⟩,
⟨5158,0x4600b00550148080032007,3,0x8b027605a5⟩,
⟨5712,0x1977125836c130018,3,0x15dca2b147b⟩,
⟨6581,0x33760f906d836419207d038018409a029,51,0x2648ad686d61ada22e04690f030e2827f88f6886517be5e2c5cc165027ba5b78c1c987931543c88cce199933523c2cbe70f4d1f063a385a18e1233120044a130768002000000e20da0069037986c28df92ff866d0cd599a2333a6668cc79243⟩,
⟨3724,0x66ec3f00fc07c83300e0061,47,0xb9c7540c68336a20bc8a00e8c0ed03efc7df000000200710b9c8de62c2658701a419b41b423c88cce199933523c2cbe70f4d1f063a3875d97a91d841c68cc80b431b4036146fc8bd619d83ea4cd599a2333a6668cc79243⟩,
⟨3752,0x33761b607c821c0fa0610268104052020,35,0x58104eb8fb0117423d445c0b400da622b44a789a8135a234809e91ed10ca2f4458c0bdf307262a8cda19ab334438486d00d851bf26674ccd198f17ac229c09f8010⟩,
⟨4416,0x337624b10e87201f20db066030410e07d038018405200c,56,0x11fe560045695b42be0134042d08d21e0657704ff03882dfa34c4b8a91602b703c88cce199933523c2cbe70f4d1f063a38bd10ec20e3466405a1995632f2039c0d30de618d0321c0e219b4335666886760da01b0a6674ccd0df9331e04fc008142e285619109ff8603⟩,
⟨4416,0x337624b114888443a0f906d833018208703e81c00c2029,50,0x45684d010b423fc4ff12372dfa4974b8a8087074e45808a015b80c8850b8791199c333266a478597ce1e9a3e0c7470ec20e3466405a1991d01ce37986340c87038866d0cd599a219d836806c2999d333437e4cc7813f0020180c9ff9243⟩,
⟨6581,0x8a444822110e87c038018c08003d01e20e807283681920c105c02c015c040,12,0x24ea52d4ab1925d2aea487491b0b7116fa4ffc5cc1243⟩,
⟨6582,0x19bb10e87203801a008003e41e20e807003681b00d705c02c410e0670240100070029,33,0x166826ea5700b6815f92188407caee0302283419085ed82a5282a5598adc0992304466d0cd599a2333a6668cbc813f0020180c9ff8b98172645ac634198f⟩,
⟨6582,0x19bb114889044221d0e006803180f9066021c0fa0700308100070029,52,0x6d4021c46908ad19e023fc69899b522c066d825d0f2233386664cd48f0b2f9c3d347c18e8e1d765ea4761071a33202d0c5eb191d01ce37986340c87038866d0cd599a219d8368009f80100c063a98b9c914017262e606d08d851bf26674ccd198f⟩,
⟨3752,0x19bb114889044221d0e006d834018c07c833010e07d0380184052020,56,0x13d244d09ba9411336a45809c00b792b7057e48620bdb13ee27f842d19b622d65ce48a00b931d4c4ffc5cc0ea81b423c88cce199933523c2cbe70f4d1f063a38bd48ec20e3466405a18bd6323a37986340c8703880040cda19ab334433b06d00d85333a66686fc998f⟩,
⟨3752,0xcdd88c445222411088741f20cc03e81c00c2020,42,0x36a8a0416302f7c4c909f717264518918151c105e3aa0cc818391e446670ccc97ce33523a385eb190531f262fcc76991018d0321c0e200101f7e66d0cd599a219d836806c2999d333437e4cc79243⟩,
⟨6582,0x337623110e83c41b00c905c02a40c2021,14,0x3ba10852a184518a8e199033446674ccd198f31f23efc3c61243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨6583,0x33760fc06002a010006102d0134048021,27,0x23c4341890d115a2554469062f0d3447b44328b180c062e4cb3c1839315466d07090da01f5266accd10d85333a6668cc7882f⟩,
⟨6584,0x19bb11888843fc0f906081f40e00610268104052021,65,0x6950e7651d88c915f007d63ec01dd8b2d1db41e4090a09a6060422b43ee15dc13fc26a015288d22f163e6809e872c0d341ccc8f6886518122f4458c1822315462c46d08f2233386664be719a91d761c6870918cb1bcc31a0643878c0ec61d840e219b4335666886d00d851bf26674ccd198f027e00407df9243⟩,
⟨1890,0x33760fc07c83300e0061,42,0x8a00739173066e0cdb813f105e66d83b10ea818d0321c6f301c4002065e47df996932d465a0cb3996c1d182f5867619b41e446670ccc97ce33523a386d00fa9335666886c28df9333a6668cc79243⟩,
⟨3030,0x19bb07e03e41920c104381c00c2029,44,0xc884ffc3018b9810ca0a9403784e52dba37988b295b82c5a6088cda0f0b1e9a3e0c75d8fa93356039c6c28df9027e0040b6709922b382d0c791199c33325f38cd487621d1c3b0838d19a2333a6668cc79990⟩,
⟨2254,0xcdd83f01f20c904381c00c2029,76,0x119c34c4c51184e0ec21d6c62117213002600027295dc0f20242045c060500de285c4d207d90d0619a434d02a5121a04f4317862723da219458c0bdf0c062e4cb3c0bd61e102648b91159c2d9c6088c1c985d315466d07858f4d1f063a3875d8b431c2436807d499ab2e201d88791199c33325f38cd48ec20e346688cc808a701ce36146fc999d3334663c09f8010⟩,
⟨2254,0x66ec1f80f904381c00c2029,16,0x35e321c63408ce002066d07090da01f5266accd10d851bf26674ccd198f⟩,
⟨667,0x25006801800a404c008,3,0x1ebc15b829b⟩,
⟨3030,0x1a6f0f804001e20ec07403200fa067030816805200a,19,0xa6c4c902362b5a00006b681b004860b9c64388a218d06088cda19ab33443614cce999a⟩,
⟨3724,0x197706d8260072029,4,0x2ca02e602d28865⟩,
⟨2254,0x33760fc07c81c00c2029,50,0x98e967807f4594017282e3054a3a309ee96dd2c101ed0a660992296e5670b4f8bd633123efc7e008ce06906088cda0df91e163d347c18e8e1d765ea45a18fa933565c403b10f2233386664be719a91d841c68cd1199d3334663ccc81243⟩,
⟨3030,0x19bb0f804001f80f407883a01ca0cd06482a40c2030,22,0x36f077417be2810a860b9313ee4c38a5912322a2c5670b4f8fa933566688cce999a331e5c40a629243⟩,
⟨3752,0x66ec1f80f904401c00c2030,62,0x3418bdf0d442bf85c98a732c0848bca870fcf29dc47148e217a22a3e3ef8c7a18ef1f7655387df84f309e813c02728c2d29643ee800801b0298a5c407d48d85190e31a05eb082f119c1d885a197a91d841c68cc80e8e1e163d347c18f2233386664be719a91bf266d0cd599a2333a6668cc79243⟩,
⟨3030,0x33760fc07c81c00c2030,59,0x1a882008b932cf05c84987150e1a625c88ad6849918e235b416b83021d5013bc27a04f309ca30b4a590fba002006c06438c6817ac6128cda0d851bf23c2c7a68f831d1c3aecbd48b431f5266acb8807621e446670ccc97ce3352531441788ce1d841c68cd1199d3334663ccc81243⟩,
⟨1890,0x19bb07e03e40e0061,60,0x28ac10187da8011002013bc17203022e7206c027282d72c26321c616932d1ada65b063412242b5a4870a83899217ac5314a8f882f119c5c403b10fa90690666cc2519b4335636846c28df91e446670ccc99a91e165f387a68f831d1c3aecbd48ec20e346688cce999a331e66405a19243⟩,
⟨2254,0x6b242000fd07c83c41d00e506a02c01520a4,9,0x17391d16584ccbc196c2438547cbd49243⟩,
⟨3030,0x359397712588743f81c00cc04001fa0f907883941c00da05c02c013a09004381840b8058028013c038018,19,0x1ad038985420ee0521485693632812515ca2317ce30f266d0cd599a22f525e9830193ff⟩,
⟨3030,0x337797712583e41c00da06c03301740b805802401100700308160038018,50,0x9b411a12ca842f82a6140428002f5869895a51ada56b4bd307621e446670ccc99a91686659cc6a98db32203efccb6193c32e865a0b0997391b4236146fc8f0b2f9c3d347c197a91d841c68cd119901d1c3408676199d3334663c9ff9243⟩,
⟨1849,0x66ef2ee24b07c83801b40d806602e81700a804802200e006102c0110062018,42,0x39c8955025204c030a0bd61636136cc0499b433563c88cce19993352264807380101f7e65b0b0997391b423c2cbe70f4d1f065ea4761071a334466407470d851bf26674676199a331e180c9ff9243⟩,
⟨3752,0x496229112088443a1f00e0063026010007a03c41d00e506d03241820b803800c4058010,5,0x8ff082a66d46048992⟩,
⟨1849,0x19bb12584c01f20da06c02e0150088038018409004401880b0030010,56,0x97421944aa8b931d50365839c89750c0666d0cd5996732d065a8cb498bf3220039c09f80101f7e65b0b0997391b4236146fc97a9105e5b38b69842f264e31a0ad689922f4c1d88761071a33203a38791199c333266a45a18f0b2f9c6688cce999a1e9a663c7c19243⟩,
⟨1849,0x33760f906d03141700a80380184062009,69,0x79b13521c504ac894f12e01cb0432967817301ce4c14188511802320681038819d85a80b6996ce18d0018817382e505c60c081a41879336866ac7d70d312b4a35b4ad689922f4c1d88791199c333266a45a18c2d027e00407df996c2c265ce46d08d851bf23c2cbe70f4d1f065ea4761071a33446674ccd198f33203a384179243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨3752,0x337624a07002a00c205c02a8140062024,18,0x3cd89a90e2825644a789700e582194b3c0b9830f266d0cd599a2333a6668cc7882f⟩,
⟨4416,0x12588a444822110e87c038018c08003f41f20f107403941b40d806483041700b0,7,0x56345c719b518125ea4ada17a6⟩,
⟨1849,0xcdd83e41b40b805201c00c2031,77,0x3f0b322f583cd89a915c021944aa8b93228025d4754042f00fe02146810cec264e47e8b5016d32d9c31a0164001d0e7204fc0738c2d002052cc7df9910317e65a4cb5196832ce65b0b0997392ff86128cda19ab1d765ea469895a51ada56b4bd30b43105e23384c907621d841c68cc80e8e1e163d347c18f2233386664be719a9334436846c28df9333a6668cc79243⟩,
⟨1849,0x66ec1f20b805201c00c2031,42,0x6340168185a0040b500de629683efc7b7997532f03a2c39c97a91ada56b4bd30b43105e23384c907621d841c68cc80e8e1e163d347c18f2233386664be719a9334436846c28df9333a6668cc79243⟩,
⟨1849,0x33760f905201c00c2031,57,0x542020831a0008042f0ee056702008f851f0e1870319861408e44ffc3018955172659e04fb95dc2c5a57789e70739105e2338bfe19b4335636846c28df92b5a5c54ad2899216865e983b10ec20e3466407858f4d1f063a38791199c33325f38cd499a2333a6668cc79243⟩,
⟨3030,0x69bc19006102d014005200a,4,0x4860b9c4510c68⟩,
⟨6582,0x66ec4fc26612584001fa0f907a03c41d80e807003301920bc05c02a0120031,32,0x258a5020c76946a218e5214b4396191ede58207e889552dba2bdca170fa01f165bf47c1999c33325f38cd599a2333a6668cc78fae13244ffc4ba8cb6⟩,
⟨6583,0x33761f008003b01920b005601d80e006e030813c07601b,14,0x5960d3e1f603c8057e06330c5a62c4cda19ab33446674ccd198f⟩,
⟨6584,0xcdd899c2000fd07c83c41de0e805e02e81700ac054026c074031,15,0x57885c594232b1a65a4aaa0b8f15bc253c4aa999d3334663c4c915dc⟩,
⟨1849,0x19bb07c81c00c2031,59,0x3ec052e8f20336e2bf0cdc09fe336c25d49ff86031d50340867613272da65b3865b0bd6105e531ca6287b4299a533039c8d6d1e1034c4b8a95ad2b6856944c90348335636146fc8f0b1e9a3e0c7470ebb2f522d0cbd307621d841c68cc80f2233386664be719a933446674ccd198f⟩,
⟨6582,0x66ec4fc24b0f804001d80cc06482c0158070037019c0c204f01d80c0052024,16,0xa0e27f82a00f8b336e18cc31689a9336866accd1199d3334663c3018ea6⟩,
⟨6583,0x19bb08003e41e80e805c02c815807703380c0052024,23,0x48e84eb89f717263efcc82885a10ca65a0cb607902c541f9476e0f5e304466d0cd599a2333a6668cc79243⟩,
⟨6584,0x19bb13f092c2000f907a03c41de0d406883301920b805902b0074036,20,0x320a27ccb0415f929e05634b6e97392aa850b856f16fd2c8427dc4ff17ce333a6668cc793ff⟩,
⟨6585,0xd64e5dc49610007c83d01d00d406483101700b704a022010e018,10,0xc8e91db32d445acb0996dd2e72594085797ce⟩,
⟨6586,0x10007e83e41e40c90480218030010,5,0x13de07f43efc7e01243⟩,
⟨6582,0xcdd892c1f20c905802940e0061,67,0x64748ed996a22d6584cb6e9739285c5bf4aee19b9337410bc172830206100a6842d07c9337066d89938f081a625c54ace15ad2b6856941a41822336866ac6d08d851bf23c2c7a68f831d1c3aecbd48b432f4c1d88791199c33325f38cd48739299453309b287b429a2531c41794c51d841c68cd1199d3334663ccc813ff⟩,
⟨6584,0x359224b08003f41f20f107283241760a5,12,0x1ede5964b6e941a0c883e0ccd117a92998533430193ff⟩,
⟨6585,0xd64eb1c2000f907a03a01b40d40648310170088,8,0x23b664748b5996a1fa2584cb6e9739⟩,
⟨6582,0x66ec4960f906482940e0061,50,0xb28042f27ba48247b799781d1666e417282e306040a944328b932b7066e0cdb0348304466d0cd58da11b0a37e4791199c333266a478597ce1e9a3e0c7470ebb2f521d8839c94cc0f68534441794c51d841c68cd1199d3334663ccc81243⟩,
⟨2879,0x33760f906482940e0061,61,0x11da2da045a86988b2317c03ec059f95ef2bb85e2c7ba196932383efccba99781d1666e418102a510ca59e05cc19b6336e20bca6394d1298a1ed0a6614ca304462c4cda19ab1b4236146fc8f2233386664cd48f0b2f9c3d347c18e8e1d765ea4761071a33446674ccd198f33201d8839c9243⟩,
⟨6582,0x19bb12503e41b60c905c01c00c2009,60,0xd2a1a8889195b600da20bcaee15b8263a54706010c012f1659e05cc073932e64f74b6f15ad2d402d0c58d8ac7038833b0b4f94b432ea3c2c7a697a6167e66d0cd580101f7e65e06c28df91bcc3dbc74587622f523b0838d19901d1c3c88cce19992f9c66a4cd1199d3334663c7c19243⟩,
⟨6583,0xcdd892c46221d078836c162098030816009a030,27,0x10bc2a600b5020004c0417877017264824a8615b80c8851589ff86032fde5ff0c0499b433566688cce999a331e00407df9243⟩,
⟨6582,0x66ec1f20db06482e00e0061,52,0x105e0a94a8e19b62cf066dc3d98ac7038856b467616a02d3e00409ee8de629683efc7b7997532e665e07459822336866ac6c28df91e163d347c18e8e1d765ea45a197a60ec43b0838d19901e446670ccc97ce33526688cce999a331e1ce459f9243⟩,
⟨6584,0x337624a11883c41920b803380c0010005,14,0x43282a5027e20bca8e167817306088cda19ab33446674ccd198f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3035,0x66ec1f20c905c01c00c2008,56,0x2b7045005ed89fe1726216843282a5027e20bca928ea633706088cda19ab1e4466a475d8b430ec41ce465b161932ce65a0cb480101fa26670ccc98bf31da5820b6e991d32d4584cb9c99b61b4236146fc8f0b2f9c3d347c197a91d841c68cd1199d3334663ccc80e8e⟩,
⟨2895,0x19bb12588a444822110e87c02000fd07c83c41d00e506d03241820b8,20,0x1f2456e05a7965922803024b2e97a61ede66887c19619317e5820b6e97ce333a6668cc797a9⟩,
⟨4416,0x3600c005d82c4150090,3,0x4b30ab5958b⟩,
⟨6584,0x197711887f02000fd07a03c41ca0d705d02e014809b04b821c038018,8,0x26864d8ca2b94462b9c153086210c0⟩,
⟨1353,0xcdde5dc49623107c83801b40d806883381980c606002f01740b8052024011007003080e0048018,76,0x1a860824ab08a71118227f846596fe0f3666549ba871315bc57e435a06202b9c26b42a10549267e42b49b194090c7e5010b2b183930f25e9839c996731aa6314c9e19682c2600506810d6d2e2a34c430199b802602e4c6761809336866ac00813ff1ede3f447858f4d1f065ce46d08d851bf21d88bd48ec20e3466407470f2233386664be719a933446674ccd198f⟩,
⟨1353,0x66ef2ee24b11883e41c00da06c034419c0cc06303001740b8052024011007003080e0048018,39,0x15308d0944626d01524cdc07622e7236846c28df91ede5ea4761071a33203c88cd498d527fe04c05c98cec301266d0cd580101fa23c2cbe719a2333a66687a68f831d1c6670ccc998f⟩,
⟨1353,0x66ec4960f906482e00e0061,59,0x5964a0d14170a9221945c98b4f085e0b94171882f2a4a4ffc1a40b430ec458207b7996732d252e4cb40b3f00d600408cf16d02da6477c1810bdb22d63f44b6e991d32d4584cb9c99b61b4236146fc8f0b1e9a3e0cbd48ec20e3466407470f2233386664be719a933446674ccd198f⟩,
⟨1353,0x33760f906482e00e0061,69,0x15b82b685918bc20fb01c36388c76d13810f204310afc885a0f9220bcb2c95dc13fc5470b2e978b2cf01524b6991df00d60c085ed991d22d60040cb4996a32ce3dbcb040fd12c265b74b9c99b6304466d0cd58da11b0a37e47858f4d1f063a3875d97a916865e983b10ec20e346640791199c33325f38cd499a2333a6668cc78739⟩,
⟨2895,0xdd589983900fd07883a01b00c90630300130088030810406e030,11,0x1b9850b8be01f601dc0b6b119e23be60e4cda1678⟩,
⟨3035,0x1a6f08003f41f20f107403681b00d7064830016c098043819c0c204101c00dc060029,28,0x135424343dc8a1717c03ec0b70196b323c2d3c76e03020f200a9409f916b00206088c179839336866accd1199d33345770b3c07c9⟩,
⟨3035,0x66ec1f20da06c03240e0061,42,0x3730a1717c03ec0b7087681f7e2f6cb9c9839336866ac6d08d851bf23c88cce199933523c2cbe719a2333a66687a68f831d1c3aec38d198f0ec41ce456613ce105e547c4fb95de172658b42a49243⟩,
⟨2119,0x33760f906c03240e0061,61,0xd48169e5c88b8a8d33108e5b58b7e95d72d3e5d74a5a1969323865847df997632ea65cccbc142e1d165d4c5ed99ab1e163d347c18e8e2f445ea45a197a60ec43b0838d19901e446670ccc97ce33526688cce999a331e1ce459f8acc279c20bca8f95dc13ee57785c993ff2cf058b42a49243⟩,
⟨1353,0x19bb07c83240e0061,39,0x66dcad68cec2d405a7ca5a197532e665e074596dd1bcc211cb3c162d279c152459f8f0b1e9a3e0c74717a916865e983b10ec20e346640791199c33325f38cd499a2333a6668cc78739⟩,
⟨2119,0x33761fd08003e41ec0f40740320082030,16,0x2a3e05d8b15001032d23efccba9978304466d0cd599a2333a6668cc79243⟩,
⟨2879,0x19bb07c8320172030,3,0x2518aef151f⟩,
⟨2119,0xcdd84001fa0f907883a01ca0d906b8320180030,27,0x5964a0d14172a184870a62817600203efccb3996c2c26211cba91822336866accd1199d3334663cbd48b3f17264ffcb3c1243⟩,
⟨2883,0x66ec2000fd07c83c41d00e506d8320180030,22,0xa86121c298a05d80080fbf32e665e03220e8b304466d0cd599a2333a6668cc78b930c064ffcb3c1243⟩,
⟨374,0x66ec2000fd07c83c41d00e506a0320180030,36,0x1eda5068a0b969a2a1852cc90e14c502ec6448008196832ce58487e89613108e5ce45a193ff172659e07c1999c33326088cda19ab33446674ccd198f2f525e9859f9243⟩,
⟨2119,0x359210007e83e41e20e807283501820a9,3,0x543846714c5⟩,
⟨1353,0xcdd83e40e0061,41,0x1a405a800003f0823605360b9c451082f108e05d86438c680a921ce43b10ebb1d841c687470f0b1e443e0c1a419901e9a6670ccc97ce33526088c2519b4335666886d08d851bf26674ccd198f⟩,
⟨1818,0x337610007e83e41ca0c10370184092030,33,0x1687284665e0cb613a01d4c4ffc7818b9812702464c4819b433563a4863a8c9e1e7c5f387a699a2333a66687c197a9298a20bc1738244331e37e42a48348⟩,
⟨1818,0x19bb08003f41f20e50608184092030,37,0x1711296433b07dd0c15185a004060501ac18861c68c2519b4335636146438c75193c3cf8be70f4d33446674ccd0f832f52531441782e7048837e42a483481d763b44cc79243⟩,
⟨1818,0xcdd84001f20e50608184092030,28,0x26180ba07da801100203a980d80c7e1f521c68ccd99b4335666886c2999d33343a486438302105e0b9c122198f1bf215241a41243⟩,
⟨1818,0x66ec2000f90728184092030,29,0x1ac1886000c48c8bdd1d4c2e4cb3c071a1d763b44c251879312066d0cd58d8504880d206438df918ea32782a48f4d33446674ccd198f⟩,
⟨1890,0x1600a0030013008604001840aa05002080c0038018,12,0xc3a150838706e633121da07e0060327fe3a98b3c1243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1890,0x66ec2000f90600184092030,60,0x285c385869997392bb824c0bab96012f62537c89987621e1024605ee93ff172659e0c1c98793120368474902e61e7c3e0ca8f882f05ce5e64be70c450380068434001af000008846050c19193c3d3463a984a048815241a40d9d1d841c68cc80d85190e37e4cda19ab33446674ccd198f⟩,
⟨1818,0x337610007c83200c2030,68,0x287850fc9d117390a98471041a16132c4010bc899900732d264dc9038fbf31f26384cba99782d0e1d883400e1a1e063ea40d781a1038006f00000221181430646ce8ec22f321c68cc8184a336866ac6d08d851d24321c63a8c9e06040b981720f3e2f9c3d34cd1199d33343e0ca8f882f05ce09106fc854918d0663c1a41243⟩,
⟨1818,0x19bb07c83200c2030,50,0x4ff0a04199c12e831988ad11fc180c4698d9d1f602e4cb3c0eb12fb45a4448e0c431f5201ac0d600e71a6631f84908922000624c464b0fb40e346128c3c9890336866ac6c282440690321c6fc8c75193c31a02a48f4d33446674ccd198f⟩,
⟨1890,0x6f5c1c007a03881a00ca06102a814008e04101e00c8062005,11,0x3104666870e13fc1ca05020181038c3674c3c8bdd⟩,
⟨1890,0x19bb07c8320180061,68,0xc64311076e8ebb0ec43ec0bed161332d463dc84a0fc0085e6624b9c8542035807007d4855c0c3818cc30a09a915c0000c63f094c17ba25d075313ff0c062e4cb3c1990309461e4c5899b4335636846c28e92190e31d464f02e605c83cf8be70f4d33446674ccd0f832a3e20bc17382441bf21524634198f0690264838d1243⟩,
⟨2119,0x19bb07c83200c8061,58,0x6a809701e062e60b3f8ea62744584cb4216911f52310c0d801ac00203ee8cbc196c327463d090e11c5298a5ea475d8ec233206128c4819b4335636846c28e92190e31d464f03021e7c5f387a699a2333a66687c1951f105e0b9c1220df90a9231a0cc7834813241c683b11243⟩,
⟨545,0xcdd83e4190061,48,0x200e3efcc7c99782d0e5a447818e1a1f5206840d781c0037800001108c0a18323674423876213241c68a8f8f3e105e0b9c1810c9e18ea321c1220c681f060d20cc80f4d2f9c6128cda19ab334436146fc999d3334663c2a49243⟩,
⟨1818,0x66ec3fa0fd07c83241820710328154062005,31,0x21680c089f713522b80aff8954105e3dd0cb4922632ea65cccbc0f8333206670ccc99b433565bb4cd117ce333a6668cc789922c5a3b44b489243⟩,
⟨1818,0x19bb07c83040d00650308140062005,57,0x4290ab211cc80b8ea8105e6474913196a1fa25820b0996ba0bae5b74b9c84e22e1a5c2c70d16560e345974b488f031f5233b03d207a80f4c06a40e3014501ce6640cce1999336866ac6d08e920a925bb411089922c5a36746c28df92f323b44be719a2333a6668cc79243⟩,
⟨1890,0x1ac90fe07e02000fd07c839c1920c1,13,0x15dc2f165804b6f13ff2c1c5a10a1117d62dda6688be7162d⟩,
⟨1960,0xcdd83f00e206803281840a0031,18,0x45688ef119a2b806a80b0b1d943a407090fa9312066d0cd599a2333a6668cc78ec5⟩,
⟨1818,0xcdd83e418206803281840a0031,18,0x3b116910f5065cccb38fba00201c68bcc8ed133445f38cce999a331e15241109243⟩,
⟨1960,0xd4e87f02000fd07282f00c205d,5,0xcec2c96340870d199d⟩,
⟨2119,0xd63ea743f810007e83e41ca0dc06a032418208003881a00ce050,27,0x40c09bf8fd12e365ad8cdc96dd2e725dc87d80d311dba35006a816b11e065a1cb431890336866acb7699a22f9c6674b1697a9⟩,
⟨2254,0x66ec1f20e006e836418208003081700a0031,15,0x2e609ff872c28501c50b6d0de630f266d0cd599a2333a6668cc78221⟩,
⟨2353,0x66ec4621fc08003f41f20dd06483040e2031,20,0x28005020a0d946a27fe2dec5cc0afe10a0255041792263220636ccc79990132458b4b2e9243⟩,
⟨2119,0x66ec3f810007e83e418208003401840a0031,26,0x467160b2c1065b0498884733386664be70da11b0a37e42a482212c5a3aecbd487a82cba3b0838d19a2333a6640ccd198f⟩,
⟨2119,0x33761fc08003f41f20c103401840a0031,42,0x8005d70ab0004039c0b621fa220bccb616dd24625088a0d897527fe2e605ee884733386664bfe19b4335637e47490549196c5bb411097ce132458b4bd48ec20e346688cce999a331e6640b2e9243⟩,
⟨2119,0x19bb08003f41f20c103401840a0031,38,0x80078c0ab82dec5cc16dd1bcc2140b0e0954105e0040cb492261f7e6440cba9978108e5974bfe19b433563a482a496ed04425f384c9162d1d841c68cd1199d3334663ccc81243⟩,
⟨2254,0xcdd82a010007d03a01c40b8031,13,0x603173018bc4280954105e62a8cda19ab33446674ccd198f⟩,
⟨2119,0xcdd84001f20c103401840a0031,41,0xd4f0f002e605bd872c0ed01e3038a0de62c165820cb61226244a23387480da01c243ea44239879336866ac6c28df91d241524b7682212f9c2648b1697a91d841c68cd1199d3334663ccc81243⟩,
⟨1818,0x66ec1f20c103401840a0031,37,0x169f19d848906840f031aa0233876e8da01c243ec07d496922d223ed042397a91d763b0838d1990312066d0cd58d851bf21524b76822133445f38cce999a331e2648b169243⟩,
⟨2119,0xd4e83941920c503601700a004a,9,0xc0c19d85a7c6169857336866accd1199d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2119,0x337623007c83941c00ad04001fc0dc06c03481840b805001f00e803801b,39,0x1da00080714034c308c6060cec2ae0548c4238cbc309c600030286ba165c2c8c76e0ebb2f523b44c2b9879316266d0cd58d851bf25bb411097ce105e22342a48f4d33446674ccd198f⟩,
⟨2353,0xcdd83e41ee0e701f00e0064026,11,0x1ee44fb96011ebc60bccda19ab33446674ccd198f⟩,
⟨2883,0x1a9d0e403a01b00c904d82000fe07603881b80c203e00e006c030010,16,0x21483f0021799890a841ae86988b2e164862c4cda19ab334466747491243⟩,
⟨2119,0x66ec1f20e005c02c015a09b04001fc0f607403701b00d206102e014007c03a00e006c028010,34,0x8ae91260ed01c647110b430bae37982710c281d84211cc3c99b4335636846c28df92dda5f38c8f922633200884a61882f111a15247a699a2333a6668cc79243⟩,
⟨2119,0x66ec1f20c103e81840a0031,58,0x38a0de60f185888a4216921f60211caaa08ea11fe2b78456848612ea3a989ff8603119a19c458f04f415c02e605868e0a23da36807091879315466d0cd58d851bf232d8b76897f12fa25f891297ce32d84898417888d0e3415247a699a2333a66684c91990331e0884b169243⟩,
⟨1818,0x33760f906081840a0031,38,0x38a072c0f502e60bcd13ff2dbc37983b114222a7a5974b488fa9108e65e0cb61226105e25fc446871a33203d34c3c99b433561524b76822133445f38cce999a331e2648b169243⟩,
⟨2119,0x66ec4940fd07c83801b80cd06483040e2031,24,0x2c965e68cbc1601244c57c4a82882f2bb82140bc58b9833205bb4cd117ce333a6668cc789922c5a5a44b2e9243⟩,
⟨2119,0x19bb13f03f41f20d9068033c19a0c906081c4062010,25,0x12a022d44120c958fbf085e65cccbc04222856506ca3d945627fe211cb85965d2d225b78b7996dd333a6668cc79243⟩,
⟨2119,0x33760f906c83040c2031,49,0x10a11f8010bccc48c2d08441394c8f947b28ac13d09130b98161a23388f68da01c243ea442396dd1bcc6640c5519b4335636146fc96ed04426688be7199d132458b46b684a31aba25e06998d311a6e33b067b071a0a926668cc79243⟩,
⟨2254,0x66ec1d00d806482e00fa07103081680a2031,35,0xa1c2eb83f808021da07e0103523de0c086af991f0ce22af09130b98161a23388f68da01c246640bfe18aa336866accd10d85333a6668cc78992094635744bc1243⟩,
⟨1818,0x19bb07c83040c2031,42,0x3d20d9d1d8430b409f882f22ca45a0008191d244c3efccb516082d085a44beb0fa9119c211c676097712f033d86b6871a2c5a6640cda19ab1b0a37e42a496ed04426688be7199d3334663c4c91243⟩,
⟨2119,0x33760fd07c83600c2031,50,0x39f947b28ac1bccb9c89f72eae580476b0edd16683ec07af17da2c3e54f4beb1839316266d0cd58da11b0a37e474916ed33445f38cce999a17ba18cc31686032cf02b804a6196c244c2648cc8198f0442547c417885017261c682a49243⟩,
⟨2254,0x359207d03d01840aa041,7,0x2f446d00e12315466d0cd599a2⟩,
⟨1818,0xcdd83e40c2031,29,0x6210b681cfc2ae147b28ac5b744238fa9119c18cc4a60bdd0c062e4cb3c071a307266d0cd599a21b0a37e4cce999a331e3a482a48221⟩,
⟨2119,0x33760f907a03000c203b,39,0x65b0afb12052dba5ce43b809f70ab820bc3730a040b682194566062d0c522bf8cc81839336866ac6d08d851bf23a48b76822133445f38cce999a331e1c68301967817ba2e4c2a49243⟩,
⟨2883,0x33760f907a03681ae0c9060024410e039,19,0x275490299052c1457e44fb882f1408219456619902f9c6674ccd198f17264ffcb3c1243⟩,
⟨2895,0x1b50d3783e41e80da06c035c1920b805b82a4122087,21,0x11df323a4ab0913196a041c582889915f6218857e4b7699a22f9c6674ccd102d002800408b59243⟩,
⟨3035,0x2ec136098030810404201b,3,0x1cfc3200642⟩,
⟨2687,0x337624b07c83d01b40d806b83241740b8054828012208704001e8082038,18,0xb8a8f8b21164058aee0a7f240a2d3ccc816ed33445f38cce999a331e40b48b59243⟩,
⟨3222,0x66ec3900e806c03241100870388184082029,4,0x1abe219cccd198f⟩,
⟨2687,0x33760f907a03681b00c005c01e80c2021,43,0x3b503e4975713ee587cafb196b323c32583c8013f112420bc53f9822336866acb7699a22f9c1c685ee878c002040b45ed93ff0c0659e05c98b432e7236846c28df9333a6668cc787701d2415243b40221⟩,
⟨2687,0x19bb07c83d01b40d806001e80c2021,48,0x29c45d5c78407e71dac24e8c8d07900f24357064b013f112427dcaee082f2bbc547c53f8b4322d65ce4cc81822312066d0cd58da11b0a37e4b7699a22f9c6674ccd198f0e343a98b3c0bdd1726004081687701d2415243b40221⟩,
⟨2687,0xcdd83e41e80d806001e80c2021,8,0xe7e51eca2b0a7f1d241524b3c0b93⟩,
⟨2883,0x33760db06002a013008003880e8060020,20,0xfa622b43c808cb0f601b544490ac0105e6088b3c06e6307266d0cd599a2333a6668cc78b93⟩,
⟨3407,0xcdd83f41f20e806d836018008001d00e0060020,24,0x2cc65810bed0fb0117822e846586df0daa2d003731839336866accd1199d3334663c5c9947b285650b89ff9678⟩,
⟨2883,0xcdd83f41f20db06c03000f4061,57,0x8411780d7033c0fb00a9a5f6834a96080c3a27003870fc000223570799998913ee27f8b28057d140816d02798d4f2a3e2d0ca3d9456301261e46c28df91d245bb411097ce0c063a98b3c084716801b9853f97d6307266d0cd599a2333a6668cc78bdd1726152438d1243⟩,
⟨3407,0x19bb07c83d01b40d706482f8082039,17,0x9c0206a3efcb0515f913ee20bc502086515985bb4cd117ce333a6668cc79243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2687,0x66ec1fa0f906c03000f4061,46,0x9c08e23218845ac3870fbf1ab8659cb0509fe2bec57e4aef08b81174232c36a8d4f2e722d0c5a006e614fe60e4c3c99b4335636846c28df92dda0884cd117ce333a6668cc7871a1d4c59e05ee8b930a92211cbeb1243⟩,
⟨2883,0x66ec1c007c03d01c40c205a02c010407e03d01d00c004001b,25,0xd02117c620c38a093e123060006ae060513fc23d834f08b8115a232c3381879312066d0cd599a2333a6668cc78bdd⟩,
⟨2687,0x33760f906001f00f4061,45,0x6950a9a1874098870e00223570cc489fe2ca028102da0ac70daa2d0c373073f28f65158b6e8de614fe60e4c3c99b41b0a37e474902210e34180c753167817ba2e4c2a488472fac3ea4cd599a2333a6668cc79243⟩,
⟨2883,0x1bd712584681b607103081680b005502080fc074039,23,0x181430e81310e1c00446b1198913fc594050205b4158e61e43018ea617ba50b89ff873f28f651587491243⟩,
⟨2883,0x33760f906c83000f8061,39,0x1a784568605119619c036a8b433004628c3730ad60e7e50b8a3d94562dba3798c1c99b41b0a37e474902210e34180c9ff967817ba2e4c2a488472fac3ea4cd599a2333a6668cc78a7f⟩,
⟨3611,0x19bb03e01ec0b404101f80f407401b,9,0x18023146181456a869e11ea22b44658670⟩,
⟨3611,0x66ec1f20c003e018407e038,55,0x838b0510c422d6411889a15f92bbc5ce447309f7285c23d450b8ad615aa6288c00801415bc1814816801017b619a434d07700ed01b5470d998e2f9c60e4cda0da11b0a37e474902210e34180c9ff967817ba2e4c2a488472fac3ea4cd599a2333a6668cc78a7f⟩,
⟨2895,0x33760f907a03681b00b7048821c0c2041,21,0xc96323a20bccb50b4f2bec5778cc805492dda6688be7102d04425ce46d08d851bf26674ccd198f⟩,
⟨2119,0x33760f906001f00c2038,61,0x114a1ada1fc0417893f0f8a144428489f7169e50b847f0ad615aa07d8c5117f2332a6004bff801415bc181400808ad17b61a682cc87700ed0232c33809aa0dcc243470d8dc5305e60e4c4819b41bf23a48110871a0c064ffcb3c0bdd1726152442397d61f5266accd1199d3334663c53f8b43⟩,
⟨2895,0xcdd83e41e80d806002dc0c2021,10,0x39f947b28ac2d3c3b807681d241524b3c0b93⟩,
⟨3035,0x66ec4960fd07c836c1b00b805482000f606101f80d8040018,33,0x17da2c103ec04e0103516723f0038719891ac45940a171879336866ac6c28df91d241524b76822133445f38cce999a331e5f589ff8ea613fc27dc5a01243⟩,
⟨2119,0x19bb07c83000f8061,33,0xd4f2e722f6c5a006e6169e27dc4178a040b6821945660847168629fc5ee8b932cf060e4cda0da11b0a37e42a482210e345f587d499ab33446674ccd198f⟩,
⟨2151,0x66ec1f20da03e0184082036,36,0x1a6e219c698882f22c826d8bc589f713fc15246048fd12dba6670ccc991d32d4584cb9c8da11b0a37e4b7682212f9c5f58b169691108e3ea4cd599a2333a6668cc79243⟩,
⟨2687,0xcdd83c019208904380e006e030,10,0x4178240206a0c081a40f4d33446674ccd198f⟩,
⟨2151,0x33760f906d01f00c2041,46,0xbc58e9d2bb85a1c80796b1105e408c64b101f337229fc5020867323a65d0c89196a32d0584c7e896182dba5ce4cce19991b4236146fc8f3b0a925bb411097ce0e345f58b1696911f5266accd1199d3334663c6048847⟩,
⟨2687,0x66ec1f20d803e0184082037,44,0x126c3aec7818ed12c7c454c918882f192c357c53f991d32e86548c890fbf32d465a0b04168433206240cda0f3b2dda0884be7071a2fac58b4b48965d108e3ea4cd599a2333a6668cc78bdd0a92219c5021243⟩,
⟨2883,0x36a1a6f0fc83f41f20dc06d83241820a9,6,0xb44964432e848c4cb41243⟩,
⟨2883,0x36a1a6f07e83e41b60cd064830416e0a9,13,0x17112a2c5e68b0095f116865c2cb7699a22f9c6674ccd17d6⟩,
⟨2895,0xd648380100071030816009a020,7,0x1c506810cf630f266d0cd599a2⟩,
⟨2895,0x66ec1f207c030810406e020,40,0xf201f14449082f168633b05a788ad11961ec03698a171f6057bcaee178b2dbc379853f8a040d8c6640c11183933685bb411097ce0e343ea4cd599a2333a6668cc78c09108e2f742a48867⟩,
⟨2486,0x33760f903e0184082036,53,0xd1c1ada34c464b093912665dc0b7c991d1e062248b448fbf32d459444179975325a5820af6976d136c3dd0b6f15ef2f1627dc4ff0f8333386664c4819b42dda0884be7071a2fac58b4b48965d1f5266accd1199d3334663c604884717ba15244339243⟩,
⟨1831,0x1ac905b81fc0e4071030815408203c01b80c0052021,14,0xc087db1d621e40393813f11246088cda19ab334428100080768⟩,
⟨1831,0x19bb07c81f00c2041,52,0x2c7c58f0781997832e424d8a8c0ebb1d843b2049581c419ec33b05a1882f0e4e3ec0af795dc00205e2c39887682dbc37985a78a7f136c219c5ee8c0933203d34c4819b41b0a37e42a496ed04425f3838d16912cba211c7d499ab33446674ccd198f⟩,
⟨2151,0x1b50d3783f41f20c906082a4140040,18,0xa4792312c325b74a110b7428fe5bb4cd117ce333a6668b1696912cba4ffc5cc1243⟩,
⟨2486,0x6a743340fd06e83681820bf05d02dc13607203881a00c2030,12,0x125633d86760e91289c3ec0a0015e928d666accd1199d⟩,
⟨2151,0x33760f906c02800f8061,48,0x26c64d609a195ce136c5a1ca63156a282a506c5c10b7b291e65d0c8818db32d0659cb0416841e9a36846c28df91d245bb4be7071a2fac58b4b48965d27fe2e60449082f10ce1c9c4238fa9335666881109990333a6668cc78549⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2486,0x22510e87002000f707a03041780ba05c0280128040,9,0x15d02b964d00a63141517042dec9ff8b98⟩,
⟨2687,0x11888743f00fd07c83dc1d00c105f82e816e094,10,0x90e93432b0c57fcae817d62c5a5a44b2e9243⟩,
⟨2486,0xcdd83f41f20e006d83501920c104c01c4080030,50,0x45687c5107a1e403c9085a13ee29fc2ae013f0b4822485c5882f2632481c96289b62c1c0040cb4935c1f7e6440c76997532e665e0a0d864428f65158c1119b433563cecb7699a22f9c6674ccd198f2fac58b4b48965d0c064ffc5cc1243⟩,
⟨2895,0x36a1a9d07c83a01b40d806082e81600a805081f00e40710340154080005,33,0x1c519d83b00ab9123a2b9c4cfca609362281250005c7146a336859749ff8b982c32636cb09197432d0584cb9c8da12fac58b4b488fa933566688cce9243⟩,
⟨3035,0x8c43f812808003f41f20f207403681b00d706a031817c0ba05b82c414209b04381a0060029,20,0x6040ae810709e8256c44d091c956a28125000a089380218857e4beb190531b600500081243⟩,
⟨2895,0xcdd83e41b40c906082e814207c0388154080030,49,0x16a62f44405ccdc8ed606041e4815d09f717b6524c5a7813f112420bc91899901e9a6088cda13ff173045acb0900101fa25b74cce1999322465d0cb4191d32d4584cb9c8da12dda5f38beb162d2d223ea4cd599a2333a6668cc79243⟩,
⟨1831,0xcdd83e40f8061,36,0x258a4bf8320064216e22d3cc7688672c245864b6e9739136c3a989ff860317301c9cb48962d108e3ea4cd58da11b0a37e474905492dda0884cd117ce333a6668cc7871a⟩,
⟨2119,0x337610007c83681820bb058826c0c2040,31,0x2d8496306400c844bf8753060317042e60cc80f3b1d241524b0c98ff2c2458b4b9c8da11b0a37e4b6e96ed04426688be7199d3334663cb1f9418⟩,
⟨2119,0x19bb08003e41b40c105d82c4136061,41,0x1324259a45948aa97a91d8433b07650f03175647b44239990315466d0cd58f3b0a9238486d007271fa26670ccc98ff2c2458b4b9c8da11b0a37e4b6e96ed04426688be7199d3334663cac5956b⟩,
⟨2119,0xcdd84001f20da06082ec136061,46,0x3e388ad0f202c2c46b013f10ca224858c11ed105e2dc4913084733206088c5519b433561c687d70e121d201c9c2a496192c245ce46d08d851bf200407e896ed33445f38b1696dd04426674ccd199c3332663c57f1243⟩,
⟨2151,0xcdd84001f20d805c021c0c2041,36,0xf2e04fc4328d6d105e45948aa97a91d8433b05858eca1e062eac58c11ed332062a8cda19ab2dda0884cd117ce1f5c38486d00d851bf26674ccd198f1d201c9c2a48010⟩,
⟨2486,0x34019bb08003e41b00c905c01f40e206d,20,0x296a65a8b4f94c72c385ea476108c119d83b2846b0d081e066640b7699a22f9c6674ccd198f⟩,
⟨2895,0x1ac904001c40d803801800bc052005,10,0x3ea8790128604fc4491822312066d0cd599a2⟩,
⟨2119,0x337610007c8368182061,46,0x9130834105e2d3c45688cd15782c344db199515bc211c31793ff0c062e6043380102c243f44cc8199c333262a8cda19ab2dda6688be7071a1c24368074807270a9258b4b9c8da11b0a37e4b6e8221333a6668cc79243⟩,
⟨2151,0x6d434de0f906d035c1a00c906082dc15a0a9,17,0x14ff2f3263d0bd48fba2bec452891895002ad65bb4cd117ce2dba6674ccd1243⟩,
⟨2151,0x33760f906d03040d8061,63,0x426c7e011d5085e662421504220c80190856f155410ce5ad8aee0d31105e358869b84a31ada223449f094311fc23fc45693ff0c0623347ca0af617302c3470511ed33203d34c4818aa33685bb4be7071a1c24368074807270a925ce46d08d851bf25b741108fb02d24211ccd599a2333a6668cc79243⟩,
⟨2486,0xf407603a01ca0d806683241700a9,5,0xfbf2a464554b4f9243⟩,
⟨2119,0x19bb07c8368182061,51,0x27dc3c915f60f6865aca59991e32365a50b5b0d6d1a6224f44998892105e26d8b4f97a91d763b086760eca1a103c0c4338fb02d24211cb6e973933206088cda19ab1b4236146fc96ed04426688be7199d3334663c38d0fae1d201c9c2a4962d⟩,
⟨2151,0x3d01d80e80728310052025,6,0x7dd0010296404fc3da1243⟩,
⟨2895,0xf407603a01ca0d806803341920a4,7,0x45a07dd191b296452e0b4f9243⟩,
⟨3035,0x6eac4fc26608083e418204c,5,0xf9419dc3334bc5968b⟩,
⟨3222,0x2000f907903a01ca0d806803341920b8,5,0xfbf22ca5820bd49243⟩,
⟨3407,0xcdd89982020f906081a00c204c,13,0xd3317b624ccb4919ab33446674ccd198f0e343a403938549⟩,
⟨3222,0x66ec1f20d806081b40c2029,36,0x1a8034c449d16cc1ada32586a789fe0f24219cb4f97a91d763b086760eca1a103c0ccc81822312066d0cd596ed04426688be7071a1d201c9cb168892333a6668cc78549⟩,
⟨3222,0x33760f906c03040c2029,28,0xfaa1e4045688cd0f602af05700943161a32584491822312062a8cda19ab33441c687090da01b0a37e4cce999a331e3a403938549⟩,
⟨3407,0xd4e892c3900e806c032415209e04e01c40c2051,3,0x10a86af84a3⟩,
⟨3407,0x33760f906c03040d8061,56,0x2f005a484988fb01dac23d83ea88fe1e1024d849f0d4f32fc647c91308340c8850b8a1588ad28f651589ff8603119a2af04d50ae017302c348f69990312062a8cda19ab2dda0884cd117ce0e3438486d00d851bf26674ccd198f1d201c9c2a4962d108e20bc64b1243⟩,
⟨3222,0x19bb07c8360182061,21,0x9b62f523b086760eca1a103c0c6a7882f192c66402a496ed04426688be7199d3334663c393962d⟩,
⟨3407,0xcdd83d01d80e807283801b60cd0648304170028,11,0x19109ff86032f1620d0aee12242a2c20bcb4f9243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3611,0x19bb07c83040da061,45,0x93a11f83588456942e0ab816909ff978b13fc1e4843388921a9e5a7cbd48ebb1d8433b076508d61a103c0ccc81822312066d0cd58f3b1d245bb4cd117ce333a6668cc7871a1d201c9c2a4962d108e5b7864b0221⟩,
⟨3726,0x1ac904001c40d803801800bc052024,9,0x7d512861e404491822312066d0cd599a2⟩,
⟨2353,0x66ec3fc0fa07c837818207103780e006402f,16,0x2f0024c4b490ed61f6023d83ea88fc11fc3c20cc819ab33446674ccd198f⟩,
⟨2119,0xcdd83e4182061,61,0xd4f2ae05ea46760ec219ec30a049f0943126265f89130834105e3a38aaa0ade11fe1910a17142b09ca22b49ff8603119a1ec055e09aa09e82b805cc0b0d23da386cb6f0de6192c211cb169990312062a8cda19ab2dda0884cd117ce0e3438486d00d851bf26674ccd198f1d201c9c2a49243⟩,
⟨545,0x66ec1f2061,43,0x1a0c34d086510ce189c41795162d3e5ea44fb8ec2116e33b076508d61e0618bc5d591ed0c062e4cb3c08471d2036807090fae0e4e1c68b7682210a9236146fc98aa336866acbe719a2333a6668cc8198f⟩,
⟨1667,0x66e84960980308104042018,5,0x5430cd21a6830193ff⟩,
⟨1818,0x6f5f4dd9d106002a00e2061,5,0xbdd17281c8c3bd8e92⟩,
⟨1831,0x34dd9d011083b015a0a404e8244080028,4,0x24ae49a44029443⟩,
⟨2119,0x8801c40c2030017807c022005,2,0x5784a3⟩,
⟨2353,0x19a208801c40c2030010007402200a,10,0x126807d09460b882be8e9200226624cc51243⟩,
⟨3222,0x1bd7d6481840b40380100074032005,10,0x58d84e200d401bc13a05d72ff803903400d85⟩,
⟨3407,0x1ac9cdd092c1900c005b028413007f02c8074030010,15,0x1bcc3380be013f02e506ee8e8607fa1e30cc5857d307266d0cd599a2⟩,
⟨3577,0xd64e74737424b0fc03f41f20f60740320130059,14,0x38d0ddd1e523a18a9d97c52f1e5a14beb19b433566688bae8de6⟩,
⟨3611,0x3593a6ecdd092c1fc0fc07c83d81800a8050027c13008e0400164078018,34,0x4e195de135a51dc4fc0b400f363a184840912027e2194341855a10621c040088fc0331215f0cc60d852e9e37c42bd856a307266d0cd599a21728662c2be9243⟩,
⟨1651,0x1a9dd3766e84961f807f03f01f20f6074030014009c04c02440b2018,39,0x19cc761119731e85ea480210942a7615c8985951f1c362e509ff998b0afa15e42bd8fb033603d0c7a897ce208a15e07e019890af83ed0bae8de60ce23ea4cd599a2333a1534cc61243⟩,
⟨1651,0xd4ee6e84961f807f03e41ec0e8064030014009c04c02440b2018,36,0x124a254caee153b2bec0700794978c1d0c31a06ee86730aba0044cc4857c33185d3c6f8857b0ad43ec0cd599a233603d0c7a897ce1f685d746f30df9333a662c2be9243⟩,
⟨3611,0x35921f807c83d81d00d806081f40b803c,18,0x76117a91614587c784962d335266c07a18f512f9c62a8cda19ab33443e0c7da175d⟩,
⟨1651,0x353b9ba12587e01fc0f907b03a019009c04c02440b2018,55,0x4878899130b11fe42d439188ae2ba8377404215f62bbc3a181ad0d4f28200ff43c606731c3619c47d48df91f685d749ff998b0afa15e42ae80e71b0a00447d81809336866accd10de60c74180c256854d218415e0ba7999d1be215ec2b50fc0331215f0cc61243⟩,
⟨3407,0x1ac907801f407003701800a4014005,13,0x7a61d6201bc3c90240112c3ca47a89822336866accd1013f⟩,
⟨3577,0x37af9d106001f40d0065022010007403801b80c0052024,7,0x22b046a07c50f481e40c110ecf⟩,
⟨3577,0x1bd7ce888c41800ba05c82c012207d038019408003701800a4012005,71,0x539882617be22fc4bd8934054d2eba0d78cb597571d0c6478ba783fd0f18407cb6e8df11fbc15ec2b508c2279c0dd47bb8ec6112837e4cca0ad009a0019c031006f05ca4ffc56614cc301266305c999aa095a3c387a693271e446670ccc1992335204fcc6598db205a3b3c8b617991da25f38cd1199d33343efc1918b94067e180cb3c1243⟩,
⟨3611,0x1bd706001f40ac04001d80e0048005,6,0x9e8ae80c542b803019678⟩,
⟨3577,0xdebe7444620c005d02e416009103e81c00ca04001b80c0052005,35,0x45f81d390460048239445607c5053437e4c111991264e3c88cce199833245f38cd499a2319640b47df8323067e180cb3c0ad01c3604fc6e2999d33342e505661243⟩,
⟨3577,0x6f5f3a223106002e81720b004881f40e004001b80c0052005,66,0x97b15750a9a23081af01711d0c33b01fe878c2972465cc8f191b3234407cb6e857b279c019c03102e51eee0a943c98ebc1d8437e4cca0ad027fe5330b191809304466305c999b0333666a82568f0e1e9a4c9c791199c33306648be719a93344386c09f8dc5333a666856618cb205a3efc1918b94067e180cb3c1243⟩,
⟨3577,0x6f5f3a20c005c81f408003701800bc052005,43,0x37e485293131f805554cc496dd15a015f02bd81480af24f387bb88940f203cec08707c51a9e0c8c19f86032cf06088cce1998332466305c98f4d2f9c66a8cd10e1b027e3714cce999a17282b3047f9243⟩,
⟨3752,0x1babd37e7f44620f106002e81720b0048810007403601800bc052005,45,0x126c24b6073c1fe87a71b0a3f789938eb100de15ec2b503f718d01e4444a02c00b4405647bd13ca2bbc27e491c8ad027fe59e0566162c29986088cda198c17263d34cd1199d333404fc47f84ad3196636c7df9243⟩,
⟨4021,0x3593a42cdd092c1760b901b00c0058029,9,0x5a20af23de89e515de13f4231056619a2⟩,
⟨3752,0xdd5e9bf3fa0fc07883001740b9056824408003601800bc052005,63,0x59d8af9123c3304496092b03fd1d5049b02139327262612b4b1614cc06043b58cd8199b1e1c1e98be70cec03923c0c3d20eb10f2222507a6806f05803d648b5974f1be215a82bd8fc0331215f02d1198c17264f2863401591ef457784fc8ad01c3604fc6e28fa915986688cce999a2cf06088cda1243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3577,0x37579d107e030017204001800b0052005,40,0xda3aa079107a61d6201bc3c8889405803de89e515de2aaa27e45680fb51bf259e0cc8999c333066485cb998c17263d34be719a9334423fc4560e1b027e3714cce999a17283ea4cda0acc⟩,
⟨3611,0xdebeb240fa0790308168088014,3,0x13946e80d85⟩,
⟨3752,0xdebeb240fa06102d0110032014,3,0x13942eb8d85⟩,
⟨4021,0x1ac906e835818a09b,3,0x5ce4b57142a⟩,
⟨4435,0x6b273a024b04c0184070008,7,0x36141678e072ff866d0cd599a2⟩,
⟨4806,0xce80460130090030815407000a,6,0x21782e20afa6628167998b⟩,
⟨4889,0x19a4094026012006701c00c0052005,3,0xa94036813f⟩,
⟨4991,0x7403941c20d806683241720ad,5,0xb4f2ae05b34a661632⟩,
⟨5024,0x19d012584d816c06702080f406e019,4,0xc94164433809aa⟩,
⟨5155,0x3755b21d6383a4192078,2,0x7bc96ee⟩,
⟨5856,0x1a6e05b02a0072019,3,0x1fe82d605a5⟩,
⟨4,0x2100480140060020009,3,0x5000201e9⟩,
⟨489,0xe083c41d00d806482c0140091,5,0x108e1f74643cc859243⟩,
⟨5857,0x11683c41d00d806482c0140091,3,0x42387df1243⟩,
⟨6582,0x1bab08083c41c20c002080e0060020,3,0x1b78bc68fb4⟩,
⟨6583,0x69bc19007903601940aa024,10,0x3d20c191dec31a06ce99b433566688cce999a⟩,
⟨6584,0x4cc0fa07883641a20c9,6,0xb7e97152f165b38b6816d1⟩,
⟨6586,0x8c02000f907903a01b4099,7,0x5cdcba496122c404fa49e7196c⟩,
⟨6587,0x11804001f20f207403681b00b8,5,0x17372e925848b10196c⟩,
⟨6588,0x68f8250068014806401a005,4,0x116c0e700878111⟩,
⟨6589,0x1ac7ce8092c2300e004c01800a8005,6,0xf08dc41bd035b8bba8e07⟩,
⟨6590,0x19d012587241f20e805d02a4110010,11,0x4004216151f1f806624cc5198b323663e4c8f9243⟩,
⟨6591,0x364424b07003681ac09803001680a8005,4,0x3a436486d50de7⟩,
⟨6592,0x8841e80dc06c0354188099,2,0x9a59361⟩,
⟨6593,0x1ac707983c01c0099,6,0x7490f0f1d045ec0bd40f4c⟩,
⟨6594,0x6b1c1e00e004c81680ac054,4,0x1d243ca46b70d78⟩,
⟨6595,0xa0030010004101c00b405201f,7,0x186448686d5119620ec3019678⟩,
⟨6596,0x34dda4012582d808203f01d00d805801c,4,0xd3c192845409f8⟩,
⟨1774,0xd3705001f00c005b02000e004101c00c004001c,11,0x1b3c36519c411962b7437306d50ddc18a43019678⟩,
⟨6596,0xd3705001e40f106482e413209103c8184082030,29,0x1064214a4f58b9a10f631a43f8898e06490ed01a6831407430ddc105c3368acc279c4f2830193ff2cf04f3479d998f095a2f7899391eb⟩,
⟨6597,0xf107403841920b00500264122087,7,0x647c8cf106420ce4c9c8f593dc⟩,
⟨6598,0x34dd9d106402e4132069,3,0x3be49e393ce⟩,
⟨6599,0x337424b07882c4152086,3,0x3f40a809503⟩,
⟨6600,0x1baad3683c0190069,7,0x667463399a2196a66accce1998⟩,
⟨6601,0x34da0f807801e00d2049,5,0xf171946667ccce1998⟩,
⟨6602,0x1a6ecbb892c2800c004000e0060020,10,0x338060a0daa1a5c30193ff331e2e50cc5998a⟩,
⟨6603,0x1a6d08c83200f2069,11,0x319ccce8caa33443d40cd599b42fec5ff0cce1998⟩,
⟨6604,0xd3765dc4960bb,3,0x554cab5958b⟩,
⟨6605,0xd6383c01c00da04081e40b4041,5,0xbe517986678ccf8f83⟩,
⟨6606,0x3645a6d06401840b4059,6,0x633999d19106688cce1998⟩,
⟨6607,0x10e03601600a9053026412c088,6,0x9b291c3234263d0c6813c7⟩,
⟨6608,0x4700b803c0100074034005,2,0x25b80e4⟩,
⟨6609,0x7841e40d806482a4140099,6,0xa959176328a65288fa1243⟩,
⟨6610,0x34d80e1054018403a011,6,0x225883309162e607531996⟩,
⟨6611,0x24a0cd037c17e09b,3,0x503ca09942b⟩,
⟨6612,0x44a0d80608280132094,5,0x10ab279a63487de1243⟩,
⟨6613,0x3c81a00c204902080a4032005,9,0x5a73136607c5dc97fa2ff204785ef0c90⟩,
⟨6614,0x369dac8ce889282500f1058021c100079034019c0c204901f00e0052027012006002000a,45,0x1299209a55f4a40191032b66580ad497212bd23ebc3f00d302d140fec6ad0c711ada5e2c16d89f813fc3b0419382af1d8a66a0cc6198f333466743f3989d3156625cc23989a0568667ccce199833240b9c6481678⟩,
⟨6613,0x1b4ed916744494128078821c0f2072034018409204101d80a4014005,76,0xa9a43fcc8294452ba265804af95aa2c045a40af484041f5e0eb828880e403c614f061f81ed1e06132052502d418e235b43cf8ece02c206944d1015c1d7a3b540f399d633502af8cc6198f33346674cd1001433aa05880618992107c1f9c0a5989d31302b80c55982930145f8cc1f1886312e611cc4d02b417bc667ccce1998332404fc1738c9012b61cb0b3c0152⟩,
⟨353,0xda76c843e017907883401820b003c81c00d0066030812408203e01700a4014005,28,0x2d203ebcad501e31e0629283cf8ece02c2069475e8ed503ce66a055f0bde19200b9c00a013f313a6260c55983e310c625cc23989a⟩,
⟨353,0xda76c8b3a224a09403c40f2072034018409204101d80a4014005,55,0x3ebcb9087e02b6434c06ad168a18e25e2cb8802db13fc3b0419382af1d8a0584996995b085c3ee87e019d512b659e0cd40abe3318663cccd199d02c4052c0618992107c0548c4e98ab312e33ac02a984731340ad05ef199f333804fc64802e733446660cc91243⟩,
⟨353,0x1b7cd9167442500a803c81c80d00610248104014005,48,0x5436403ae038e1be0010036106140c5c2bfc4278ea618124ffc301816100aa60e0c3b98472fbe2b80c4e189b3134626041d89501e4e030c15a015202c4667ccce1998332466bc55f0bde331e3240173813f10626668cce99a2⟩,
⟨353,0xdbe6c8b3a20a803c81c80d00610248104014005,57,0x197932e65994b26171e2bd25974bc596782f8e5c846778f271a6034cc63a8c7105b6311076089b91f5e3b387af0db113f027f86758bbd177e2a906e50ab010c00154c4d18483122607cc10181c30440584cd4199f33386660cc919af157c2f7864802e710626668cce99a2⟩,
⟨6613,0x6d3b58e12903c81a00c204902080a4010004,26,0x60a000f05b60b5062209b91d9c36c45de8aa41b942a24558086031346120c1d9891303e6080c0e981c333e2af85ef0c90⟩,
⟨6614,0xda76c842f012804001e40d005802480e0052008,3,0x1ecc15a0aa4⟩,
⟨6615,0x40a12803c81d40e406801c00a4010007,5,0x2361d560a7076707b3⟩,
⟨567,0x1b4ed64674429012807882a010c07903a01a00c20490208090010007,46,0x7d4171212c056a86ac168a19d65e2c6b68c29182c27f816d82d41d7a3b5437b8235046e08d84b8895013240a7015499a80ed0656c7dd189d314a6260c1c189c33ac3240418999a333a2f7855f199f33386660cc91243⟩,
⟨15,0x6d3b5919d10a403c415007903901a00c2049020802800e004,64,0x25c019747d403611608309021708bd000a003c675849918280adc16d82d4046c0c9c2b70eab0e020c4c3d587a90f6013c011b99a83318663c3b41989002263707dd001006506274c0218a52fbe60ecc4098982ff4626cc1c189c33ae625cceb0c9017bc667ccea999c3330664817388313334667455f1243⟩,
⟨15,0x6eab3a20a803c8184092041,27,0x611c007989a33ac3c9c19419d5000405841738c90333e0d107a80abe17bc2274418999a333a6688cd599af33406670ccc1992⟩,
⟨353,0x369db2109401e40ea06801c00a4010007,5,0x2361d7a0a7076707b3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨567,0xdbe69bb3a39490a004a02300f206482a010c08003401600820380120080010007,47,0x3f4c9c695ae2b3a46788d5168a23d64f709de178b0adc4c9cb7389f813fc0a0476a842e0dee3c9c11a8230046c25c423909501304264814e02a6333e6670ccc1992335e20c4cc6198f1f7e6340c8d195b1f7464607dd9243⟩,
⟨4051,0x1e20e807283841920c10580264122086,20,0x1fa64ae49cb91aa2b5246749ee168a31a06468cad99181f76463c8f592e5318c3ee89939243⟩,
⟨353,0x37559d109403e015006102c0104010004,81,0x16902e9a3f2c4af936827b000288d011aa045e150410b95dc13fc5e2c7e983eb231e47ac9729327085c5b9c239095013243c9c15b93cd1d2408d8bd10c090adc3aac760870106261eac3d8023730705fe8c4e189b312e21a4be603441ea02f78cc6198f18ce003c0088fbf0ed06318c680fba32c43eec008016100042274418999a333a6688cd58abe335e66807bc999f33386660cc91243⟩,
⟨535,0xf207883681b00c90608264122086,10,0x8d991eb25ca4c9cc680fba279a5b9c7df9243⟩,
⟨567,0xda704a00f206802080a402200a,2,0x1848472⟩,
⟨6613,0x1baace884a01f00f106c03041500990308104060004,65,0x164b2d1e33ac7608fa80cec38683db035e06b80880c0201613130627432e8dcf17944d7c9b404fa1c0a468810b99a82f982af8001076833126340cb993cd074e46008f592e5264e319c00798c61f74004098e842e046e227441899af33400d107a80f79333e6670ccc19923318663cccd199d334466ac0089243⟩,
⟨6613,0xdd567442500f807883041500990308104060004,38,0x36988b930701ea43d8189c0f2027f85e502202f1638140b093dc27b63798cea8abe17bc2274418999a335e6680633800f1ef2667ccce199833246674cd119ab00041da00080c09⟩,
⟨6615,0x1baace884a01f00a80308104032004,15,0x5842f002e51ef2667c1a20f5033386660cc9083133346674cd119ab⟩,
⟨6616,0x369dac7d3703000f20680308104060004,14,0xc4c9835179467287031678157c2f78cc78768002066240089243⟩,
⟨6613,0x1baace884a01f00a80308104060004,20,0x33aa676044e88311ef266bc7938e920adc675c008199a333a6688cd599a0333e6670ccc1992⟩,
⟨6616,0x3591a9b0bc83c41d00c104c825412206102080c4018004,28,0x26305a3c6758fa80cec0d781b0865d26be13e8cd4199f33386630cc7999a333a1da0cc4801132b63ee80080992313a6010c4c1243⟩,
⟨353,0x1baace884a01f00a80308168082004,78,0xaef965d1daa3ebc4af8a5c14c429b028415dc13fc26a4bc593dc23404688cec0220043a60a40b09897313a373c5e519a8157c0008c68196f32f63ef0b738fbf2f982bf84a813cd12b60e9c8c012e52cf025c44c919d5264e3c9c74918c61f7447ac2b719d70020319c007842e046e227441899af33400d107a80f79333e6670ccc19923318663cccd199d334466ac0089243⟩,
⟨353,0xdd567442500f80540184082004,36,0x42e318870281612cf025c4cea8f271d2415b8ceb842e046e5f301a20f503318663c44e8831333466bccd00c67001e3de4ccf999c33306648cce99a2335600400089243⟩,
⟨6613,0x6b2353611007883441920300100044010007,5,0x2251a600954b680d6d⟩,
⟨6615,0xd916b1c33c0da06782f814009f04c825411c089,5,0x147225265ce08f89361⟩,
⟨6616,0x33499770ce03841aa0c104c80b402200d,4,0xcba0e3c92683a7⟩,
⟨6615,0x369db22ce889284121780a004401b40d805002641120790308104052011007802800e004,47,0x9346aa99d811722180bc5973813f057709c5938a266c675c5a006d3066600286980224044608941f5999f33386660cc90abe17bc6630cc7999a333a66883b4198900226340c6e0fba31c83ef000813cd2cf00b8c2391243⟩,
⟨534,0xdeb6eab64224a10285e01f00f207403601aa0d0066832414009904301a00c20510208038010007,27,0x1f9810b178b156e31146aa8f5b0a825a505df8fa8266c5a789ea9361334e66a055f0bde1ef23ef4c68191a1f744f34b3c1243⟩,
⟨14,0xdeb6eab3a220910285e028011007c02801320610240104052004,70,0xae397012b563c0c3cf8ece0f565c7c76097972d3e5a50b5b1738042c34c00070ceb0940127812a99d723666340c8d195b1f7460ec54493cd2dce3efccea847205c60d107a8042e042e318870296781c0c2ac044e8abe17bc3de4cd799892f986630cc7999a00223c9c74919a0333e66703b400100004319ccce99a233566660cc91243⟩,
⟨14,0x6f5b7559d110488142f014008803e01320610240104052004,39,0x27f8bc5890727784ebc9da000e08e410b810b8f2718c43a48be6198c18ce004070296781c0c2ac044e8abe17bc3de4ccf99af33406670ccc1992331e6668cce99a2335666240089243⟩,
⟨14,0x6eab3a20f80540184082004,38,0x27b8aa404e81780172856e001c6268c1a97ed2ff4607cc0f1820303a6070c1101610ed000401a20f50157c2f7844e883133346674cd119ab335e66800078f79333e6670ccc1992⟩,
⟨353,0xd37046013008603c8184052005,5,0x5e0020015b83b41243⟩,
⟨534,0xd37674422010e02080fc06e0300100044010005,6,0xf2007e11e21aa445c8014⟩,
⟨6615,0x6b233a224a09484401fa0e506482600c205902080fc06002000c0044010005,31,0x64a066c99762e22592cb4f96cd19d601fc1d3968c04a602506aa978b13fc0858256999833245f8cc0e1804303a15f0cc6198f33346674b2e9678⟩,
⟨6616,0x6b2353610007e83941b80d006482f011804c,7,0x64a066c99762e22592cb4f8ceb⟩,
⟨6617,0x3fa0d806803241880a00488230110087,7,0x413c8ec917c3238632ccba9978⟩,
⟨6618,0x3755b210fe05c02000fd07a03941b80bc04001a00a0030,5,0x9391e063ca0b2b1654⟩,
⟨6617,0x3fa0e506c03401920a00488230110087,9,0x104f23be45f0b5819d9319665e0c8e1975⟩,
⟨6619,0x37559d1094830416209104001a00c2050026810407e030,22,0x19608f611a2246449c8f2815fc4c7498d199f06883d40cce199833246668cce99a233566070c46181e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6617,0x1baace887f42520d80680304140091044021c10006803201840a8050024010407e0300120050010005,27,0x463c82799db23b23048616801b074e6764c8e18cb32ea65e0633999d334466acc10183b303a3b04ccf99af33406670ccc1992⟩,
⟨6617,0x1baace884a41fa0f4070830413008704001a00c806102c815009004101f80c004801800a0040010005,34,0x2a6813028b033acced164c33b25a309930d5507f66010c0e988c303c3798760999f335e6680cce19982cba0fdc6339992085e15f0cc6198f33346674cd119ab⟩,
⟨6615,0x37559d1094844013008703c81d40d006102c81200820300120080010005,67,0x5ce08b5945123b25948b58101e32f0647c83996930d283ebc2a686a9142e01c84ff071f2f16676421783f733ae1b94be603441ea0319cc3b9820306a60785448e051bcc15f0cc6057d09ee3d707608ece2cba3ea07ac98223350667cb3c056a0bc02ac0c4d181f157c2f78cd799a033386660cc9198f33346674cd119ab⟩,
⟨6615,0x6eab3a212908802600f207503081640900410148080010005,60,0x28685a7cb57130025e845a0b70993c3238657ccae195d2b2a56b4bd3168f264e5bac2178f2708e421404c919d72cba3ea07608f591d9c66a0ccf8c67027e608870281612ff460806f3057c331859e02b505e015606268c0f889d157c2f78cd799a033386660cc9198f33346674cd119ab⟩,
⟨6617,0x1b7cd9084001fe0e706c03401920880438104062029,4,0x1e4e404c4280992⟩,
⟨6618,0x42a10006c03401920c606082f81780b805802801220870120050010005,11,0x6c1d38c2d20784764c65191c321e6434a41902d⟩,
⟨6619,0x12903a01c40d006502200b004801c00a0040010005,8,0x1a0c0e383d1801b30406084bef981d⟩,
⟨6620,0x37559d109484001fe0fd07383681b00d0064830416e0b104e824410e074034019405802400e0050010005,26,0x8b099052e70647ca2491d9185a676c79416462b9e4c7498d199f33386660cc9199a333a6688cd595dd22d857a4256902d⟩,
⟨6617,0x1baace884a42000e0064826012207903a01840b20410148080010005,61,0x19da163c677097a0fa80a9a232c27a06d600e41b4ccec871f205a0d107a8198c027e61dcc1a981e1c0a379859e95dd1d7a45b076a8a5b02c25fe8c1015e91f5e29884ff0ab7304466a0ccf95dc2f1659e02b505e015606268c0f889d157c2f78cd799a033386660cc9198f33346674cd119ab⟩,
⟨6617,0xdd56744252100070032413007903a01840b20410148080010005,69,0x15792b6848e4adc96462cd065eccae91302be423fcbd716eb1f500ccc79386d60da6114c239042f33b20d107a8181d306a6078cc4857c33183d7859e916c226c3b5452d81612ff46080af48faf14c427f855b98223350667caee178b2cf015a82f00ab03134607c44e8abe17bc66bccd0199c33306648cc7999a333a6688cd59243⟩,
⟨6617,0x6eab3a2129070032413007903a01840b20410148080010005,37,0xbce1f503ca0b49969033b23ebc75e8a6214b627f8bc599a8333e6088c52981d2cf015a82f00ab0331e6668cce99a233562adcc4d181f113a66bccd0199c333066485ef0abe⟩,
⟨6618,0x69bb3a217c0a002a00fa07903a01940c205c02d810406e020,9,0x6d612a022e457608d416122c6055f0bde⟩,
⟨6620,0x1ac8ce8892825211007e838419209804382000ee074032810407803801b80c004802000c0028010005,38,0x67588d024d40dbc8bc1326010613e88229458085e0fdc26506940a9a08584d186a91172154803906d333306648c0e981f2fc66070c1a981e0af86630cc7999a333a15f4b2e9678⟩,
⟨6621,0x36f9b21cd265d82000ff073836019208702080c4052018,8,0x20264c9c21783f71e4e11c84280992⟩,
⟨6622,0x4001fe0f107383601a00c90608244110087,2,0x809931d⟩,
⟨6620,0x37559d1094844015009803c81840b204101b8080010005,79,0x30a449c99db1e506778993042f07ee02bc0fb05090f8a0ccc58b08cb135413d0cee007233ba3ea0ced168d1f5e3af476a8a7914c4296ccd4199f06883d4000a013f304460a4bf8181c314a6074c1a988c303c36c40b097fa304037982be198c2cf015a82f00ab0331e2adcc4d181f113a66bccd0199c33302f7855f0ea71aaa3750cec99d718ce003ccc9083133346674cd119ab⟩,
⟨6621,0x69b82520a804001fc0ee07103401840a004101c008003000a,10,0x3698333167423f848c8556303a60d4c46181e⟩,
⟨6623,0x6b2353614e07b03c81e20e807383841b40d8064830414c09104381780a0046,15,0xf101f58f08231e539869818cb2dc2422c852931d264c4c00816916c⟩,
⟨6623,0x36f9ac8d4de5d825211007903841b00c906082dc15008704001dc0e806803301840bc05c02d814009004101c00d805202000c0028010005,37,0xb07163022fc3d1807e00fe02241268472085e677cb758f2733ba44d84dc82061d7a3b54ccf999c335e6668cce8014027e6084c2c183e31226070c529881303a38146d88f5e⟩,
⟨6624,0x6b2353612908804001e20e5070832418209804001d00c805c028010405202000c0044010005,27,0x3ea0cec0bd4289a511445e8ceb0a9a01f803f807d074e093423919a8333e6670cc6198f33346674c1118a53102607479d96d3⟩,
⟨6624,0x36f9ac8d4d84a422010007b03c81e20e106d03601920c105f02dc13008704001d00c805c028010406c0290100060010005,21,0x9c4231e6414c65931d203c0fec21783f733c05b4cb75857c3318663cccd199d1d82667ccce19af⟩,
⟨6615,0x1baace884a42200a804c01e40c20590208080010005,57,0x9190aac3ca0cf0168d2bd23ebc7710ede1d8a677c4fc19dc1ba835546eb99d91ebc2adcceb99a8333e5f301a20f5018ce003cc11188c303c38140b097fa304037982be198c2cf015a82f00ab03134607c44e8831157c2f78cd799a033386660cc9198f33346674cd119ab⟩,
⟨6617,0xdeb6eab5361780b803e01c20c906082a013a09104381c40ce0610280104052018,37,0x168728b065cc7d40d1f1eb23d70b8f104822d42190698168d1dbc35007840f031f5e24e849c89370aac66a0ccd199d334466ac7028ab0113a2af85ef0f79333e66bccd0199c⟩,
⟨6620,0x36f9ac8d4d85301e40f107083681b00c9060827412208702e014008800c,16,0x70c3c0c67595ad20ec657cc6596e1214a4c74b4516eb333e667097a1326⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6620,0x3755a9b09483e01c20c906082a013a09104381840b204402080a404000c,64,0x1a6023e8b8f032c29221b1892a09b91f5e49a8a2c168c33ba33ac7d40ab711a624a85e70ece1d7a3c0c49d19d91272155879419dc264c37506aa99a82f980d107a8199a333a6688cd5982231226070c529852303a60d4c46181e1c0a36c4558189a303e227455f0bde335e66806f305e01ef2667ccce12f4⟩,
⟨6621,0x6b235379a312504001dc0e0068032413a09104381840be05b,13,0x19301a5045a883990451a601a5069e06b81c46663cccd199d⟩,
⟨6621,0xdeb6df35919d1cd1892840a16008003fc1c00d0064827412208704001c40de06d030816c0a004101d008002c00a,39,0x64c0694147520e64114698069411f4141019608b911a645b0760979d33b049a87d40ceb1be633f070d071933ba66a0ccf999c33306648cd7998f33346674c0514452cf027f8bc58f08⟩,
⟨6623,0x1baadbd899c2520f807902000fa0790340104048014,7,0x134c58c0f5b157c6074c4d181f⟩,
⟨6621,0x37adb7cd64674734624a10285c02c010007f83801a00c904e824410e08003881b40d006102d814008203a018008002c00a,2,0xcee893a⟩,
⟨1533,0x6f5b6f9ac8ce8e68c49421810608142f0160070034019209d048822010e07c03c81d00e20680308164088041018009004000a,46,0x92798dd0c8a631c2fe918a209032e06980d371aa4354ccee944e24d433acb498d060f462b647d78ebd14c4296c55b984b313c623055819af288a4bd0b3c09fe1f5066a0ccf999c333066483688abe0a565e2cc1a8bde⟩,
⟨1533,0x37adb7cd64674734624a10c08304122050bc05801c00d006482a013a09104381f00f207103401840b20410100028012005,35,0x3384b4f8ceb1e065a4c468806e1f5e22e476086bf0dca3b3858d85fd0aac66bc09f883133346674c1a85e0060401bca22967813fc5e2c7d419a8333e6670ccc1992⟩,
⟨1533,0x6eab3a212908803e01500980308164082020,67,0x33ac38610761a60632c84590a5263a5bac79385fd33be1c7cbc599dc25e815341ae806d00ce018803799d72cf015a82be85e01bcc669cbe603441ea06630cc78c67001e04fcc11181c303c6084c02181d30ee3814558189a303e227455f0bde335e66800b097fa30400038418999a333a6688cd58f79333e6670ccc1992⟩,
⟨6615,0x6df36420fd07883941c20c906082f8170091,4,0x26465e98b75965d⟩,
⟨6620,0x3755a9b0b804702000fd07b03941c20c906082f816e09804001b80d005b02c010405202000c0050012005,28,0x24d46760675892e1e50675ca2c054d12be4c981ae83fb00da0188171999f33400d107a8199c3318663cccd199d334466acb2e95dd⟩,
⟨6621,0xdd56df36422150b805b02880fd07b03841920c105f02dc12208003e01b80d006402c01500900410120050010005,15,0xe7800d88be1824250c4970f2812be675c98019ab1d8266bcb2e95dd⟩,
⟨6623,0xb801c40dc0680308104060011,2,0x2518919⟩,
⟨1533,0x37559d109484401f00a804c0184082020,81,0x9d5320a4868cbc15b92acc5610b2a15952da65bac79399df012811c821799dd33b85774b2e95e92d1a3b04380978b0ad415f07d78f591d9c2c6c27b8f5e13f027f80800bbf177a2a906e50bba10c017f4cd4198c331e319c007813f30446010c1d9881303a60d4c46181e15602a24c4d181f17bc2274cd799a0157c0584bfd1820001c20c4ccd199d334466ac7bc999f33386660cc91243⟩,
⟨6617,0x37adbaace889282f01760b803e01820a804f82741220870308160082021,37,0xf2833b2675c3af8ec128d65774bc589b91d9c27e04ff0bbf177a2a906e5086018ce003c6d88ab0113a20c4ccd199d334466ac55f0bde1ef2667ccd799a033386660cc90599⟩,
⟨6620,0x5e026c08003c81a00ce03e01c00dc052016,5,0x50813581f2452e0a5b⟩,
⟨1533,0x1baace884a42200f805402600c2041,73,0x92a1e5033ac8529189318c08387ec913622d83af476a99dc218257704ff178b0eb61d8c6f319d9208a1a502be902d03ec1ccc39606830e80166439d877b0d341e302fe81611b623814558189a31185fe8c4897f03052607cc0f182030386088be60abe17bc6630cc7889d10626668cd799a018ce003c7bc999f33386660cc9199d334466ac00a000e⟩,
⟨1667,0x3755b4ed90899c2f012807c026010006801c00c0052024,12,0x1d9c219075e87e60f261edc7bc999a333a6688cd589fe⟩,
⟨6617,0x36f9b2113385e01e20d0064830416008804382000f20680328104052005,15,0x404cb480faf14c42adcbce8ece02cc3b44cd40abe1bcc21804ff19af⟩,
⟨6621,0x7e83c41d00e507003681b00c906082c0122087,17,0x14342d3e5a8897a11682dc264f0c8e195f32b86574ad697a62b2a5a3cb2e9327⟩,
⟨1667,0x37559d113385e02500f805402600c2041,68,0x29085a4097a14451f42153450504c01f5067747ac806714b60abc75e8ec133b2644085293272dd626a4793895b0e58254042809920d0610bc1fb857c0adc17806f315dd10c03a9caee09fe33505f30cc6198f18ce003c09f80c31c0a59e00cd0ab0157c2f7844e883133346674cd119ab1ef2667ccd799a033386660cc9000e⟩,
⟨6617,0x8003c81e20e807283681b00d006483041740b00500244110087,8,0x2472558c7f2995f319642388529243⟩,
⟨6623,0x3645ac707083681b20c9,3,0x5ce0b6c96d7⟩,
⟨6617,0x4001e40f107403941b40d806803241820ba0580280122087,2,0xcec902d⟩,
⟨6617,0x3643a6e0bc03c81e20e807283841b40d806483041740b004c02440f20680308104052005,13,0xbbf2ff817800b0856e33b25e98ad6995f2dc24c00b69968a⟩,
⟨6624,0x3348178094026012008003c81a00ce06101c00a4020005,7,0x37283f285e0009215f0036842f⟩,
⟨6617,0x36f9a6ece885e02500f207883841b00c905402600f20680320184082005,42,0xac01480211627e02b70793022256a44a8195f32b258fcac58afe2dc207a4cec931d2d145bac09f8e052f443b04980167803342ac099319e01d7a667ccce1998332466bc061998c331e20c45ef0abe⟩,
⟨6625,0x1c108003f41e40e506e03681b00d006482f0110087,5,0x1652203c65d0c88190c⟩,
⟨689,0x37559d10bc04a01f00a804c01900c2041,86,0x93519d819d623441b908c226242398a4192fb33c251605a0054d0dca0d70b46165d307060107d4188f3116624048c8d551baa1d8c7ac8b1b1b902190aee87e40fca1f1c4fc056e00ce018818107b70f2a045815888501e506764993130033c03af476099a81ea05f30ccb998c331e04fc061967833be5e2c341819a001c3814558089d1062666855f0bde335e6680633800f1ef2667ccce99a233566670ccc1992⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6617,0x6081d00cc04101f80e80700360138090028006,5,0x18170400133c3e98b16⟩,
⟨6624,0x4001d008203e01e00e80700360180090040014,3,0x60d036984cf⟩,
⟨451,0x6b233a20f606e03681a00c906082f81760b8050027412208804381e40e206803281840a004402080d80600270120080028005,32,0x20903378781918924d41e7c675988b038624603ea88ae11966780cec98c93208640c4f995cf13f06660cc90abe17bc6668cce80141d8a3b3857f07e7⟩,
⟨6626,0xd3767440ee07403881a00ca04402080e8070037014809c048014,7,0x1e8426508d3119622b83ed07c5⟩,
⟨6626,0x6eab3a212807083681920c105882600f207703281840a00410148080030005,59,0x5a9ca2691d903866474c89054d3206640433809f333c0573ccec89f833c4019c03787e71e502bf815307b7263a4c686000c0213242af85ef0014027e677c7628ece1ebc0fec1fb916c0adc5e74768999f264c10bc2be198c331e6668cce99a23356030c44e99af33406670ccc1992⟩,
⟨451,0x6eab3a20f607083681920c105d82c014009d048822010e07903401940c205002080d80600270120080012005,31,0x70ca280f2820ea4294c8e98c932246414c81990113e6573caf0999f2f98677ccce199833243b44993006f00ce1f9caee89f833346674cd119ab⟩,
⟨6627,0x6eab3a224a07b03841b40c9058028013009104401e40d0065030814008203d01b00c004e0240100060012005,50,0x92789df289a431083f96a62e704764929991c32246374c6b190031c46320c6398c6230049a4aa781c311fe22b82a688cb0ce02c78570198c331e677c8b6056e2f3a3b44cd0199f33386660cc913260fce57744fc199a333a6688cd59678⟩,
⟨6628,0x6c8b58e24a11086d833c0e407083701b40d406282dc14c0a004e824410e036,13,0x124f13be49a8862107f2d4c5ce0aee94452cf0635cc6e9912⟩,
⟨6628,0xd91674449422110e86d81dc0e407083701b40c505d02c014c0a004e824410e036,20,0x2240553ca0712692676494c9b499e431c46670ccc199213f06668cce99a2288a59e0c6b98dd⟩,
⟨6629,0xd3767443200d006082e81600a004e8244110087,4,0x2a9e49a47f2903c⟩,
⟨6628,0x1b22ce889281ce0e407083681920ba058029814009d048822010e036,25,0x144d2d4e6790c899900318e5eac8ec901e3238632cc6418c633ca5f30ccd199d334459e0cef999c333066488b61326⟩,
⟨6630,0x4001c80cc05b02a010407803801b00c004e02000e8050018006,8,0x4001f4cc0b06d330060d641ae8db1⟩,
⟨451,0x6eab3a224a07b03841920b0050026012208803c81a00ca06102d81500a004101b00c004e0240100060012005,29,0x19e403861534cf319e31ea02af85ef198c331e005070296781d8a5e7476899a0333e6670ccc19920adc6668cce99a23356018803387e7⟩,
⟨6627,0x2000e804101f00f00700320180090040014,3,0x60d426486d3⟩,
⟨451,0x1baace889282500e106482600f207703281840b605402801040600290100060012005,36,0x115c232c57019e30fb41f743e281c30f6e2af85ef013f1d9c3d781fd83f70adc10bc2be198c331e6668cce99a23356030c44e99af33406670ccc199233c459e07028067⟩,
⟨6628,0x1b7cd9167444940f607383841b40c905802a01400910438164082031,29,0x127d2a9e56b481e115f32be632cb7090a52dd62b8457f0f2712b62540428199f2f9820c4ccd199d334459e0cef999c333066488b61326⟩,
⟨451,0x1baace885e02500f805402600c2041,47,0x70c15319e433c410bc1fd857c0adc3d786aa85e00ec62adc434979d1d9c3b44158978b0d0659e00cd0e0515122ac055f0bde3318663c633800f027e030c007089d10626668cce99a233563de4ccf99af33406670ccc1992⟩,
⟨689,0x179040019808203b018009c040006,7,0x80036308f4302c625cc1c189c⟩,
⟨1667,0x1b7cd3767442f20ec070832413a09103281840a004101b00c004e006,16,0x25f05bac7938918040427e0ccf999c33306648c0b1897311a6268b3c0ea6⟩,
⟨6626,0x17904001d008203801b80c0052027012008002800a,8,0xfb2132036983330f8a6260c1c189c⟩,
⟨6628,0x36f9b2107883b01c20c906082dc13a091,2,0x97c16eb⟩,
⟨689,0x37559d10bc84a01c20c9050026012208804382000e806d03401940c204101c00c00520240100060028006,47,0x65d0b2b18c726d846248bc104824d434c06758d371a0c3ca0cf2068328b05a302a68670163c1b6026799d913f0678815887b73350667ccd003441ea06670ccc19923318663cccd199d334466acc4c0ec52cf03a989930f03⟩,
⟨689,0x6eab3a217909403841920a804c021c10007403401940c204101c0080012005,44,0x25f015344fc0352134418a8b7584c81e4e25644a8085005623c0c3d083fb00da019c031006f05ca0c08ccf99a006883d40cce199833246630cc78014027e030c418999a333a6688cd5989a30086260b3c0ea6⟩,
⟨6628,0xdbe69bb3a221110484a024c0e1064830415009804381d00d006502080e0010005,39,0x657cc6515ad33ca3c0c21787a107ee0fec2be00e801cc038c26409a22d145b4cb75820015fc3c9c4ac883e12a021404c90049054c667ccce199833246630cc78014027e030c4188ec5⟩,
⟨689,0x1baace885e42500e106482a013008704001d00d00650308104070005,59,0x49a88be931d2dd65a306758f271f50234046988d4115c26883e290450d061edc26406941e061d7c39607310e801a6899307a10afa0ac4036806700de0b9418119e42cf03a98cd4199f33400d107a8199c33306648cc6198f002804fc418999a333a6688cd5989d31306268c0b1897⟩,
⟨1667,0x1a6e13385e42500c104c02000e806802080e006e030014809002800a,6,0x39884c833c41f703db9898⟩,
⟨1667,0x1a6ece885e42500e006082a013008003a01a008203801b809002800a,9,0x4c8135225644a806832f1630244189898⟩,
⟨1667,0x1a6ece885e42500e00540260100074034018408203801b8028012005,10,0x3bd86cf0ab41a0c03382e5027e20c4c1c189c⟩,
⟨6628,0xdbe6c8b3a217909403801920a804c021c10007403401940c204101c00dc014005,54,0x4af97af1bcc56ac8ef995f32386328c6419e52bb84bd09938f032f1610bca2287a10aba15681fb857c01d0039807184c82dd626a457f0f27066625404280992053a0a98341998c331e04fc061883133346674cd11898313445b0bce8ed1333e6670ccc1992⟩,
⟨410,0x1b22ce8892c28012808c02a01300790340184082005,24,0xa861a5c338010012a01c046e786210ef6066860493ff0c066670ccc1992157c2f78cc7883133346674cd11243⟩,
⟨6630,0xda769bb3a2179094038015009803c81a00c204101b80c0014005,13,0xece1d7a1a0c3c982a6333e6670ccc1992157c2f7809f8831⟩,
⟨1667,0x369da6ece885e42500f107403801a00c10540260110079034018408203700c0028012005,42,0xcf292f40a9a0d70c658e1a32c05654ad6968f2f4c59747d40ec11eb23b38341806700c466a0ccf999c3330664855f0bde313a6010c4c01612ff4626c217857c3318663c061883113241cb04b999e6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1667,0x6df36459d10bc84a01c00c905402600f20680308104014005,39,0x67907670ebd055c1a0c99396eb1e4e2140cf3042f07ee15f008a15dc13fc5e2cccf999c33306648cd78abe17bc6630cc7813f01860584418999a333a6688b3c019a30706270bfd189b⟩,
⟨689,0x6eab3a217909402a01300790328184082005,23,0xac47670abe17bc0584bfd189b0d06319c007889d10626668cce99a2335e0d107a819a033386660cc919ab⟩,
⟨6628,0xd3767444cc1360940304150079033810406e024,10,0x4d107b912b625403e48a5c0f2629e455f0831⟩,
⟨6630,0x36441f107c03c41d00e607083241820b7048821c082031,16,0x2e9a257cb6c8de629005b8484393001324657cc6598bf32206580cb0995b⟩,
⟨6631,0x4600f20610148080032005,3,0x4002f01243⟩,
⟨6630,0x37adbaad4d85f02300f807283841920c105b82600c204101880a4020005,35,0x25807ad8d001f5033acbd30f032b3856b4cf3042f0af8679cb4516d32dd63c9c39608501324669ccd419a02f986630cc7816133346674cd119ab1ef2667ccce17a2⟩,
⟨6632,0x10481d007e03c01c00d8048014,3,0x269c26784c8⟩,
⟨6633,0x37adbaad4d88242e014007283841920c105c026012207903701a00c204101e00d8060024010006002800c,33,0xce10a9a5a7c1ae0f0319d635604a1892e12743ca0ceb968c2cba3ea07ac99e816801b4ccd4199f3340667055f0bde3318663cccd199d334466acc021326⟩,
⟨353,0xdd567442500f805402600c2041,71,0x4644b45146b208a3c9ca2286940e481d0034d19e90666019c03107e40f8e0fdc1fd857d054c1edc98c811133cc57744fc19e41d7a3b041588ea70d0659e00cd016130705fe8c4698a530526270c4d989a3130625cc4e81c301860d107a80abe17bc6630cc7889d335e6680633800f1ef2667ccce1998332404fc007083133346674cd119ab⟩,
⟨353,0x6eab3a20f805402600c2041,4,0x2fda17f4c100161⟩,
⟨410,0x6d3b591a9b0bc053828c13608b03c81e20e806c032418209903c81a00c204802080a4042006,43,0xfac1e00fd9040c3b54c6810bf33b832e869e0ff32bb827f86758d300e7a5e2cb6716d0264e5b4c6b681f621e81ccc34d076d0ed41e30ccf998c331e6668cce85ef1c0a36c45580abe33382f7860493cd⟩,
⟨451,0x34dd9d107f83d81e20ee07003601820be05e0274132090,14,0xa0d1668257e56e4cbf148433a8484090893af26be4f34b481243⟩,
⟨689,0x3d81e20ee074039c1b00c905f02dc132087,9,0x136621fe483cc81913029ca44d88b61243⟩,
⟨451,0x34dd9d113385001fe0f207883a01ce0da06c032418209904001dc0c204101c00c004001c,17,0x65d0386662410b8fc005622c7836995e9167a3a9caee198c331e3d78bd71243⟩,
⟨451,0xdeb6d3b4dd9d10be05e02800f207883a01b00c906082a013207903401980c204101b80c004001c,43,0x4b28ac215732b5c1974cad9989042e3ef07dd0fc01f5043d0ced16d327783754bc581c32f5c5a407d78a62156e3b3875e8ed533506630cc78e0515602af860493cd10c020c4ccf999c333066485ef1243⟩,
⟨1533,0xd37674425204101f80dc0600290100044014005,6,0x10b02e32fc66070bf69820⟩,
⟨1667,0x1b4ed3767442520f207883a01b00c906082a013207903401840820370180080014005,60,0x2b72520cb2316591ff040c8cbc0402242810102fe8ea714f214280fb0faf2d1e59743548a1716803ea03728f5913583b043e48a5c14b63b140e1807210c066a0ccf998f106200502f7982230525fc0c0e18a5303a60d4c0f0e051b622ac0c4d181f157c6670ccc199217bc30249e69243⟩,
⟨4497,0x6d3b5379a4cbb87f02520f107083040f20750308104022005,18,0x32e945801525950b26165d1f503b047ac8ece163666a0ccf999c30446010c0e968a⟩,
⟨1667,0xda76b233a212907903c41d00d8064830415009903c81a00c20410180080014005,47,0x51349270ceb0cba01fc03e83a7049a3554434919105c610b8c6e1989042e3ee87e0197821e84850b6993bc2f1627e04ff0683333e20c4cc6198f33346674bf698201c0a2ac0c4d181f157c6670ccc199217bc30249e69243⟩,
⟨4497,0x33480f207883681b00c9060826410c010,4,0x85c085c7e01243⟩,
⟨6630,0xf107403601920c10580264122087,3,0x418c97293cd⟩,
⟨6633,0x3591a9b0b003c41a20c904001840b6020,6,0x3860ceb1a605b38b6816d3⟩,
⟨1667,0x369dac8ce884a41e40f107403601820a804c81e40d00610240104014005,46,0x25b867b01c8186c32e8694275e4ed087a19e9331410bccf3119112b211c84a809920d0606689e688313318663cccd0c67333a0050c2c18292fe060f8c0e1804303a61dcc100e0515606268c0f8abe33386660cc90bde⟩,
⟨6634,0x34dd9d10b005002200c0050826410006102d80c0052005,14,0x6998ccd094027f805a87180d9e10803c6198f1d4c18f83019678⟩,
⟨6635,0x6b2353624b0b003c41a20c904001840b6041,6,0x39f19e9264e663cccd199d⟩,
⟨1667,0x6eab3a212907c02a00c2041,54,0x39f06ee33884f2887a19eb33d43f004a819890c5c19f470313ff0c0659e03418c621c0a2ac0c4d18352fda61dcc0f981e30405f301a20f50157c2f78cc7889d10626668cd7800e2dd63c9c74901613340319c0078f79333e6670ccc1992333a6688cd59243⟩,
⟨6596,0x34dd9d112583c81e20d806482800b6010,17,0xdfe263842949938fc00c9210a421799890c3e19f47030e05331e180c9ff9243⟩,
⟨2127,0x35e9a6ece885001e40e806d03601a00c906002801320870400184082029,22,0x39f06cf231e213c6e190492e7636a48d510f613f0632cc6a93ca203c43d0cce19983324663cb3c1032⟩,
⟨6635,0x34dc140060024010006102080e0052010,6,0xce5042f0e7c2148cc79678⟩,
⟨6636,0x1a6e0a003001500860400184082038,7,0x6728cc489710ed03f00b3c1243⟩,
⟨6637,0x69bb3a214008d030015008002d0104070020,8,0xc0a1a5c33809500e021bdc3019678⟩,
⟨2127,0xda76c8b3a20f107403601920c005402801320790340184082010,27,0x213c6f8062833da67b099399eb30705ff4c4e189717946710be6199c3330664855f0bde331e20c4ccd199d3344180c9ff9678⟩,
⟨6596,0xda769bb3a20c005402841320790340184082010,14,0xc4c98351794105c210055b33386660cc90abe17bc663c2f79678⟩,
⟨2127,0x369db22ce883c41d00c906002a01320790340184082010,23,0x67b4c1c17fd3138625c5e506281c0a4f6c42799c427fe180cb3c199c3330664855f0bde331e6668cce99a2⟩,
⟨6596,0x92828011a07002000b404101c00c004001b,8,0xce0183436986d10c5819144ff178b⟩,
⟨6635,0x37adb22d36886442a20907883a01c00c105801e40e406102d0104078032012008003a005,19,0x35d438e0d9f1eb83ea067584cc098404c007219a8333e6670ccc19a2157c2f78c021877⟩,
⟨6636,0x10c81e40aa03c01c00c8048005,3,0x13306cf80e7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨6596,0x6f5b6459d110c88544122050a003c41d00e006082a00f207203081680b0041010006c020005,36,0x7c007b438b0519075c1ad82948a4a1aea67b030399eb0c54256441f095013246710316064533242af85ef0014027e20c4ccd199d334427f8bc58c0930145f8cbfe9877⟩,
⟨6637,0x1baada76c8441216009403e01e40e004001ec0d006102f01680b005401e00e006e0320148080038005,14,0x75e879f055c039803384c81c283d6c32a871d0e1a669c09f986a⟩,
⟨6638,0x37559d107c036415006102080c404001a,71,0x5808ad38ed52e425b403e496901a60142c7d78d3a0a7c36c871199ed149435d47cd19ec33d617dc4d4895912b625404c919a81ea05f3055f0bde027e37984ff15dc2f164f70604884f01861a0c00716eb1e4e3a48c4e9898313860a4c4b987731362f2870293db18ce003c0b0889d10626668cce99a233563de4ccf99af33406670ccc1992⟩,
⟨6638,0x1baace885001f00d90540184082020,49,0x6d306661f783e2879033dc67101a20f50157c2f7809f8de613fc5770bc593dc1812213c0618683001c5bac7938e92313a625cc4c189b31382f2870293db18ce003c0b0889d10626668cce99a233563de4ccf99af33406670ccc1992⟩,
⟨6638,0xdd567442800f806c82a00c2041,44,0x1d9c133075e87dc00ce1e4c3c802a60e581cc4cf7189c13fc2f28bc58e0527b84f6c55f013f1812213c0618683001c5bac7938e9202c2319c007889d10626668cce99a2335e66807bc999f33386660cc919ab⟩,
⟨6639,0x1b4ed90899c43212803c80f0070030014809c048014,6,0x7670ebd09981e4c3ee09fe⟩,
⟨6640,0x33740f2074039c1b00d006482e0140099044021c03c01c,10,0x32e0694323e3fd48ef902522d85e88ba290f4⟩,
⟨6640,0x1b4ed64674449420509403c81d00e106c03401920b804c82200f206102080c00520270120084020006,26,0x1e20d3021da07ac4fc07e40fc21f1c3c98ed533e01d983af86690d341da83c6199f33386660cc9198f33346674c2c17e3⟩,
⟨6641,0x6f5b69db22ce8885441212808003c41d00d8068032414009904401e40e406702d00fc07803801800a4048014,26,0xb9c16a21d1637108ee0fa81aea65e0c8f8f591b3e4850cf409f81d821e4c76299a8333e6670ccc199233346674cd11243⟩,
⟨6640,0x6d3b6459d10bc85002500f107403601920c104c82200f2072030816808203c01800a404e02400a0040014006,29,0x19e21d9c080075e99f10fa61b4c9de19f02d145b4cbc599ef333e6688be6199c3330664855f0bde18124f34c4e989831366270c0b1897⟩,
⟨6640,0x1b4ed91674428012807883a01b00c906082640f207203401840b404101800a4014005,46,0xb62172223be6580c8f92141e065b4c9de01512f163af476a968f13f027f83e38fa833c40ccc3988b18163667c003383020f200a98cd4199f157c2f78ccd199d3344005009f80c318126274c4c0bca33386660cc91243⟩,
⟨6641,0x34dd9d110888242000f107403601a00c90580280132074034019407803b01c0090012005,11,0x4850cb009f82b5a268878184c80f42019c0379243⟩,
⟨6641,0x1b4ed3767442f20f107403841b00c906082c0132079034019807803b01c00b8052005,25,0x15ad1e0665743d099d401cc13e826609a203ce67c47670ebd333e6670ccc1992002804fcc4c189a31384ef0b69968a⟩,
⟨6567,0x1baace885e41f00e106c02c015006102080f007602e,55,0x2f507ad8d001f5033acbd30f032b3856b4cb0121413f03b04cf20ec533e25a28b6993bc1d4e669ccd417cc157c2f7809f884f01861a0c00716eb1e4e3a480b08c67001e2274418999a333a6688cd799a01ef2667ccce1998332466acc4e9829312e6294c4c1243⟩,
⟨6567,0xdd567442800f805401840b4041,71,0x100887696d02d2034c07d784041a7436c82fa19ed1aea17dccf599ec2bb827f8ce209a92f16669c4ac895b0e5820f84a8099233e061dcc05189c31366260c4b989d1b9e2f28cd417cc06883d4055f0bde331e04fc60493cd109e030c341800e2dd63c9c7490c67001e2274418999a333a6688cd799a01ef2667ccce1998332466ac0b099ee⟩,
⟨6596,0x1b7cd9167441c00d806803241820a804c82000e406102d8104020005,61,0x154f2b26558cad704bf30065e748de89a9097c45848b5897312b2256c4a806942e7019740b9998a26c24d9827d042f241e64145fd8bfe25ca4ebc5ff93b40f18407887a19a82dd64f346cc8db1206446447028f271d24667ccc6198f33346674cd117cc33386660cc909fe2bb85e2c6049243⟩,
⟨6628,0x3591a9bcbb83c41a20c90608284132080030816c082005,13,0x1804026061d032e99e9275e1e30cc6198f3334667467596ce⟩,
⟨6635,0xdeb69bb3a21990bf05f01e20e006883381820b8054028013a09404802000f205e02e016c082031,19,0x2bc45980a621f5e4b08b478fa815d8256c4a819a8333e6670ccc199213fc5770bc58c09⟩,
⟨451,0x369dac8ce885002500f207883a01c00d806883241820a804c81e40d006102d8104040005,42,0xe1879333d64d7c32e813031326294c0218ab30ea61d0c39987933d204fc9e689fe1a7834c0b680cfc19d65b3887799e4085e4c9c5ef19983324464470280c310626630cc7999a333a5770bc58c09⟩,
⟨451,0x1b7cd91674428012807003601920a804c81e40e4068030816c082005,39,0x6158cf7838000ce01880378790054c1cb039881c319f832e86758d302d9c5b406b699c42f165f3055f0bde027e302442780c310626668cce99a22dd63c9c749199f33386660cc919af⟩,
⟨451,0x6eab3a214007c02a00c2041,36,0x21e85b4c9de01c323223814cd399ee1ea05f30cc6198f279a213c0618683001c5bac7938e9218ce003c44e883133346674cd119af33403de4ccf999c33306648cd58161⟩,
⟨14,0x37559d107c02a00c2041,50,0x9de19c421e867a40cd119118c438145581877313260f8bf8182930b060dcc1a983303864f3442780c30d065bac7938e9202c200500070c67001e2274cc60831331e6668cce8bde157c66bcbe619a21ef266807a819ab333e6670ccc1992⟩,
⟨15,0xd916b1c2500f107403681b00d006483041500a004c81a0082005,11,0x4644cc600c3331e2050ccd10f4333a5f30cd113cd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨353,0x3757b2307903c41d00e106c032415009903c81c80d006102d8104020005,42,0x7d80ae224843c206eb8afe2b5a56b83e6895b129e2648cce8049057a6668181198f23666630209195b31a0464410b8fbf1f783ee887a1822316266d09de13cd2da65a28b3c0ea6157c2f787029243⟩,
⟨410,0x334826607d03c41d00e607083601ac0c9060826410c010,18,0x7e912b92b3c46748c812eb23d66460cad991a318c10b87dd8fba1f804ef0b451243⟩,
⟨451,0x7883a01c20c90608264122087,3,0x671497593bc⟩,
⟨1667,0x10e03cc1d00d80648280132087,7,0x43148f111aa32346444c681032⟩,
⟨2127,0x69bb3a39bacbb88c42380d806483041500a004c824010e080030816c082005,17,0x19d00c2619ec4ac89500cba05cc39e89f81fea484490a18d5279a66308191243⟩,
⟨353,0x1babce883c41d00e106c032415009903c81c80d006102d8104020005,54,0xced07631be6280c7ac8a2b1f522798b8790c5226e5a988ef916832f0647cc8b084f32001a0c21781c320640668cc619902f345f34ae997ca2f925ec0bd417592e900584c04983931543a9c9e68abe17bc003c70296d3277859e0753182233686670ccc1992⟩,
⟨410,0x35379a4cbb88c02380e507083541920990308104022005,6,0x5486700cba5c20a2813d7⟩,
⟨1667,0xdd5eb273a21f008003c41d00e506802a00f206102d8104062011,7,0x3ea4bd30aed2b5a11fc4c90bde⟩,
⟨2127,0xd4ee6932ee1fc08e03f41e20e50708184082005,10,0x98065d19d85160b2616542cba5a28b3c0ea6⟩,
⟨410,0x3757b23ce8e5dc4601fe0fe07c01e20e807283841920a804c81e40d006102d8104022005,42,0xb3395fa2ea83e683fc8fb016802c3c5018f5916302f346ea06d91f522ee042786831b1e0668768999833246024c5516d32d1459e07530a8917bc627455f0460331820bccce999a1062030cc1119b4⟩,
⟨1667,0x6eaf53b9d107b03c41d00e105401f40f2065030816c082011,19,0x2d006f486d308fe3ec058c0aed179a3eb8c1c99b42d1459e07530abe17bc1180cce8ece⟩,
⟨3561,0x33499770ce03f41c20a004c804401a005,5,0x124c26be197403e83a7⟩,
⟨15,0xdd5e7441e20e807083601920a804c81e40e4068030816c082005,59,0x20acabc959115fc56b4ad7047f132409346f48fa90d063d786aa8ab715483b38761179903340c088da19891f7e3f0087a197b32ea6574c6f17d133604f64ccd999a331820c441780c308c005840078e0533386660cc917ef30446274cda13bc279a5b4cb4516781d4c2af85ef1243⟩,
⟨353,0x1a6ece888902000fd07883a01a00c105d02e01600a0,9,0x154f2af25634ad695ae29066574c86965d⟩,
⟨410,0x8941d00d80680324140099,8,0x218a477c8d510321f786470c691243⟩,
⟨353,0x37afa6ece888902000fd07883a01a00c105c02c01500a00340104070024,17,0x7c5115c1e4041d09f812a03c0caf08afe2b5a520c0b09822321a6574418965d⟩,
⟨353,0x1bd7ce888901fa0f107403841920a804c81e40e40680308168082005,41,0xdd514860d704e8065d0e7a3f003f3806700c44b28217042f0f200a98adc95662b084bac4c9016130123a9c9de13cd2da65a28b3c0ea615126274cc60deb027e030c4188ab117bc2af8c111243⟩,
⟨15,0x33a20f807883a01c20d806482a01320790340184082005,41,0x19d90fba1f940338afe0dac1e4015315b9132456b47818bd41ba81d8c55b8aa41eb23ea40b0813f10622ac40078ab6304460e4c4e98aa33680038b45195d03345b4c9de16781d4c2af85ef0014⟩,
⟨353,0x69bb3a21780a004401c20c905d82c413207d03c81a40c204101b00a404e005,34,0x6aa824d155a020c7af19d913e61b58c80842e0ed03eec7e009d005f41f9c9e68abe17bc00507ac998c331e04fc444899218044bacb3c0ea615fc573c4fc1243⟩,
⟨353,0xdebe9bb3a20e106482ec16209903e81e40d206102080d8052005,22,0x4cf8eae099a135c033829a02c26670ccc19922fde6088c1c989d157c2c607ac813f1112221c4c90afe⟩,
⟨1667,0xdebeb1f3480e806c03401920b8050026412008003e81e40d206102d00f007003701800a404c005,24,0x1afa139452397532e8a373ccd290f411283f0026b842e00ce01bc184029a30446274039813f1d72221c4449243⟩,
⟨2008,0xdeb892810007903a018407803801b80cc060027,5,0xaad0fb01f68c1c989d⟩,
⟨2512,0x5e010007d03c81980c805a02c0150070037,3,0x35bc5238aac⟩,
⟨1667,0x37afac7cd203a01c20d8068032413209004001f40f2069030816807803801b80c0052005,19,0x3d1c5878d6f1ba836bc4e8013d0fb01a0cc4e98aa27784f34b3c0ea61eb204fc4448887⟩,
⟨353,0x1bd7d3767441e20e807083601920b104c81f40f20690308104052005,34,0x10b02e30dac46443b417e421e83ab07028dfb0d060584adc92eb13245fbcc1c93bc279a59e075316d3157c2f780398b183318663c75c888733386660cc90889⟩,
⟨353,0xdd5e9bb3a20f107403841b00c905402640fa0790348184082005,46,0xbd70fb02f2e48506dc959c13f035bc67589d017823d1c6800d9a1baa2c445848bd41e0656b4ad701611d72221c444889e10626670ccc1992313a62a8cda0ea72d1465740cd16d3277859e07530abe17bc2c607ac9243⟩,
⟨353,0x6eaf3a20fc07883a01c20d806482a01320790348184082005,36,0x185c34c4b908fb019802c1c6aa8dd71b9c31087840bb81d765c887630f03161e2f50709199d333405847ac8b181f526174c5519b42d1465740cd16d3277859e07530bde⟩,
⟨534,0x34de0fd070836819209903080f0050005,43,0x4b28ab315842906674ca48933b28b04d7c32e80ab3318104841791f42368662410b8fbf1f8043d09e6968a31b06378c86994703343c387a697ce2da63ca474919a2333a66689de13dc2cba59e07531243⟩,
⟨1667,0x1a6f0fe07801fa0f1070836c1b00d005001e40c2005,18,0xb878cec2ee007106cf94911b9c3614bb68e05336866accd1199d33345a28b3c0ea6⟩,
⟨534,0x1a6f07e838419209903c81a40c2005,46,0x614001d1d8437a4427998c082420bc8fa0302236866243d804f4042e3efc7e0021621e81a0ccd8199b301266d0cd58b98279a6378ca3997503343c387a697ce2da63ca474919a2333a66689de16781d4c4f7044e1243⟩,
⟨2008,0x34de0fd070836819209903080f4050004,48,0x74e49309af82460cba0890cc600000fd21048417834023e80c088da02172fde66d0cd593cd31bc06687870f4d2f9c5b4c7948e9233446674ccd13bc27b83efc3b4001033166628cc4801115c019c04658959173059e07531243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2127,0x1a6f0fe07801fa0f1070836c1b00d005001e40c203d,28,0x19d85c3c26d9770185052447610dce1b0a2ac4bb68e8b1c0a66c0ccd99b433566688cce999a2d1459e055f0bde17303a9827a0b1b⟩,
⟨2008,0x1a6f07e838419209903c818407a004,30,0x15e889e06041f608da084f12b24f34ca3997503343c387a697ce2da63ca474919a2333a66689de167827b82af85ef0b981d4c3efc0081243⟩,
⟨2127,0x1a6f08003f41b00d006483041400990308104052004,41,0x8df15f86630ac695792f4c10b8a4195ad2b5c20f82390992057a0c088da02171c0a2ac444f0f29279a6434cae819a1e1c3a487a6965d00222af85ef0f7a27bc3efc00817ce33446674ccd1243⟩,
⟨3561,0xce887c038010007e83c41d00d006082e01500a002080c4050011,10,0x415958d2af22bf8a4195ad2b5c11fc4c9165d⟩,
⟨4531,0x88018409a0300100074022008,3,0x9341c8049e⟩,
⟨2008,0xd3783f41c20da06482640c2004,67,0x5bd466e97012f345c34b89164c19d846cc931865d25945598ac2148316801b4c6f4998c082420bc8fa03022368085cbf79839336866ac9e698bc321a6488c93995d32ea06687870f4d2cba1da0cc5998a3312004455f0bde0fb03de89ef0fbf00205f38427968a2da63ca474919a2333a66689de167817303a989ee1243⟩,
⟨2008,0x69bc1fa0e106482640c2004,42,0x3890d0219e033b0698970f2e385dc071194911b9c5db470287d817bc3de89ef07681f7e0040c3c99b433562e60b45194732ea06687870f4d2f9c5b4c7948e9233446674ccd13bc2cf03a989ee1243⟩,
⟨15,0x69bc1fa0e1064826410c061,33,0x11f4001e46d010b068333163de8cc513de33123efc7e00b98279a5a28ca3997503343c387a697ce2da63ca474919a2333a66689de16781d4c4f703ec1243⟩,
⟨15,0x34de0fd0708324132061,30,0x8b397701e805244341976d21e8003c3ec199c333266a89e6968a328e65d40cd0f0e1e9a5f38b698f291d246688cce999a277859e075313dc⟩,
⟨534,0x4001f20f207403601a00c905c0280132087,6,0x86291aa23be405087e9032⟩,
⟨353,0x34de0e1064826410e061,48,0x1562058455f0f7a042c662c0ee13b2246c5438ab31584180256b478191ed1b0a381487a01c3002062a8cda13cd2d146378cae819a1e1c3d34be716d31e523a489de167827b82f7c5cc0ea61c243ea400799ab33446674ccd1243⟩,
⟨451,0x69bc1c20c904c81e40d0061,51,0x5ce49eb97541d465e84b338fb01ebc2c1c7028ab715626274cbd8fbf02c22af87cd0b1016305c8860115ad1e062f507ac8bdf1c243ea400798aa336866acb45195d03343c387a697ce2da63ca474919a2333a66689de13dc2cf02e607531243⟩,
⟨451,0x34de0e106482640f2061,46,0x6170d312e423ec06600b071aaa375c6e70c4217703aec76301c31e105c887818bd416203d64c2e98aa33685a28cae819a1e1c3d34be716d31e523a489de167827b82f7c58c0b981d4c38487d4800f33566688cce999a⟩,
⟨15,0x1a6f0708324132061,41,0xf0323da5c886c2961d16103d000e199671f7405847090b1817be3ea4007995d03345a28b6993cd27783c38794967817303a4875313dc1e9a6670ccc97ce335462a8cda19ab33446674ccd1243⟩,
⟨353,0xd3787c41f20f10708350192099,21,0x1017203040c88b617a23238644c7df960c32ba656ccb013dc2f9c6674ccd16d32dd25e309e71243⟩,
⟨451,0xd3787c01f20f10760384192099,35,0x3a00a15176f27fe5600b3c116c2778477c8889112042c40c8ca4991d32ac3efccb5996a32ce65b0b0e95852e4456b49ee17ce333a666800796d32dd25e309e71243⟩,
⟨534,0xd3787e41e20ed0708350192099,15,0x5a98b58901c22d040c8c8e99121f7e65a8cb4196c27b85b4cb749243⟩,
⟨1667,0x1a6f08003e41d00da06c0340132048,10,0xcb5961b323c646cc8d0c5c1fa26670ccc93ce⟩,
⟨353,0x34de0f90788384192099,33,0x11df206464707df994732943a00a15142b27fe3a28b6295dc2f3457f8bae961c042c070c0b097450d064f38bc60cb627b86688cce999a001e5b4cb749243⟩,
⟨451,0x34de24b08003c41ca0e106d83601a00b8057026412c08804381e40c0030,33,0xc107fa201c37806eb2af065d091c93bc0f184548ca3194a1c903a00a15142b285c1910cc293ff0c0617bcc1119b433566688ba79753333a66680081243⟩,
⟨534,0x12504001c20db0680324132060,5,0x13b927783a28b3c13dc⟩,
⟨451,0xd3784001e20e106d8324132087,40,0x38656144c917222b5a4f28b5895dc20305bf486297152038477c8b4111120645f38b748f7a02c26688cce999a2e8a50b8ca299133238651ccaf19481d0050a8a1593ff042c4f7000796d3⟩,
⟨451,0x69bc2000f1070836c192099,12,0x1f7e070cca50e80285450ac9ff821627b8003cb699243⟩,
⟨534,0x1a6f12584001e20e106e0324132086,45,0x16942d4c5b04b8796592e9e36843780df11b0a25d4a0b9430280438049d613b027781e30a088e751d0032d8cd5800f2da65ba47bd016133446674ccd18d8328e65d49ec81c327b866247e0191132343ee89ff9243⟩,
⟨716,0xd37892c2000f107203841be0c9063026410c030,30,0xa180e6128ee0b30b538fb523e80c08b4a11df333a666800796d32dd20584ca393d903864f70cc48fc0322264687dd13ff29460858bcd1243⟩,
⟨2008,0x1ac90f807b02000f1074039c1c80e106e83681920c7,9,0x155c2e8c5c20ab997222e725b10b5d16d3⟩,
⟨716,0x34de24b08003c41c80e106f8324132086,28,0x1cb825d4b5382cc2d281f60bcd0cb62f9c6674ccd000f2da65ba4c6c195332ba4f640e193dc1f7e6444c8d0fba27fe528c10b1243⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2127,0x359224b08003c41cc0e106f83681b00c9063828010c060,14,0x70094741be23f48731174f2d825f387df99891f8064607dd9243⟩,
⟨534,0x1a6f12584001e20e106f8324132086,30,0xac295802e4456b4b8d0e712d623ed4b511694109e5e8816614a3333a666800796d32dd2651ccab995d27b2070c9ee191a1f744ffc10b1243⟩,
⟨534,0xd37892c2000f10708324132086,45,0x16952d4c5e68b8796592e9e36843780df11b0a25d4a0b9430280438049d613b527781e3073b0e59042c4ffc65b19ab001e5b4cb748f7a02c26688cce999a31b0651ccba93d903864f70cc48fc0322264687dd1243⟩,
⟨716,0x34de1f00f607803901c408003e01e20e407083681b00c90500180082037,30,0x50b8b2d1e1029907d817221f5239c4b55970d2d5c5a9cb4a07d82f346670ccc97ce335462c4cda19ab33446674ccd16e91cea388c73b16d3⟩,
⟨2008,0xd6487c03dc1e008003c41d00e507083681b00c90628304140060,12,0x2b085600b8d17222b5a39c4b9c96b12d4439d8b6997a2⟩,
⟨534,0x69bc2000f10708324132086,48,0x1e062f505f70f592e443ea4b5f97461fa45ce4b6096940fb05e881660e1a1cec39d44ff13bc1d1459e05cc021632306468c888fbb1f7462a8cda19ab001e5b4cb748f7a02c26688cce999a328e654ccab995d27b2070c9ee1243⟩,
⟨716,0x69bc4941000788384192099,13,0x10f4277839e8b3c13dc2f9c6674ccd000f2da65ba40e18216⟩,
⟨2008,0x69bc2000f10708324140099,40,0x168218d47d494001be25d186d093cd28a65d3cb9c90f421ec39d46e298aa336866ac0078f7a02c26688c6c194727b2433cc6a901e2dd2070c9ee10322f9c6674ccd16d3042c180c9ff82cc⟩,
⟨2127,0xd6487f02000fa07083541800bc05d81e4060020,7,0x1bac5a0964f1b423714cd599a2⟩,
⟨4050,0xd3788743f810007e83e81e80f107783841b00d706302f0142096,6,0x9c097af29465e68b2b9659⟩,
⟨4532,0x69bc49621d0fe07c036010007d03c41d00e106c035c1a00c605d82e414209904b01e4060005,23,0x3041fe88070de01bac7e915ae22804f1cb1905ef304466d0cd599a2333a66683c613bf27784b98a0b93ff⟩,
⟨4532,0x69bc2000f10708324152099,59,0x5c687401715286a5bf4b2c94b92f3244ccaee11c42212003cc9e994731f2646c88a9365234246d08b590c02e72213ca0b93bc0f1825d4a0113b0219e4eb09ff98d80fb00b30c8d0c5c196c0040cba995d31f84f647bd01613344635480f16e903864f7081902162f9c6674ccd16d3⟩,
⟨451,0x34de1000788384192099,54,0x6083fd100e1bc03758fd22b5c45008da111522d64300b9c884f12ea505ca0113ac27604b989de13bf0f181f609ff82cc219e6468c6a8c5c203c40c8008021632ea6574c7e18d827b2070c65b05ef27b85f38c1119b433565b4cb748f7a02c26688cce999a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<104 then (if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x82010001f803e007a00f001d803a007200e001b8036006a00d00198032006200c0017802e005a00b0ced802b005400a40140027004c0094012002300440084010001f003c007400e001b0034006400c0017002c005400a001300240044008000d0018002c00500090010001c0030005000600080008000 else (if page<2 then 0xfe01f803e807c00f601e803c807800ee01d803a807400e6353c03900710bfa01c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a01100218042 else 0x17a02f005d80ba017202e005b80b6016a02d005980b2016202c042380af015c02b405600ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c021404219bc010602080408080)) else (if page<4 then 0x1f803ec07d00f901f003dc07b00f501e8325807980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c20182030005f80be else (if page<5 then 0x27404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a4094012733a004980928124024604880908120023e047808e811c0236046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e041808281040206040808099e7020003fc07f00fd else 0x2f005dc0ba817402e605c80b8817002de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0015f02bc05740ae015b33d405680ac815802ae05580aa815402a6054898c815102a0053c0a7014d029837e40a5814a029205200a38146028a05100a181420282050009f813e027a67b009e013b))) else (if page<9 then (if page<7 then 0x37206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd81990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c10181030005fc0bf017d02f805ec0bd0179 else (if page<8 then 0x3f007dc0fb01f503e867640f981f203e207c00f781ee03da07b00f581ea03d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e719bd039a66fc0e601cb039407240e401c7038c07140e201c2038207000df81be037a06f00dd81ba else 0x47408e411c0236046a08d01199426046408c4118022f045c08b4116022b045408a41140227044c089411202230444088010f821e043a087010d821a04320860cea82150428084c10902110420083c107020d0418082c10502090410081c10302050408080c1010201040007fc0ff01fd03f807ec0fd01f9)) else (if page<11 then (if page<10 then 0x4f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a2366096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b else 0x5740ae415c029b056e0ad815a82b405660ac815802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a) else (if page<12 then 0x5f00bdc17b02f505e80bcc17902f105e00bbc17702ed00080bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b408a982cf059c0b3416582ca05920b2016399d6058c0b1416202c305840b0416002bf057c0af415e02bb else 0x6680ccc199033106600cbc197032d06580cac195032917ac0ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c4018799e2061c0c3411b830c06160c281848308060e24c4183030506080c0c181030106000bfc17f02fd05f80bec17d02f9)))) else (if page<19 then (if page<16 then (if page<14 then 0x6e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e4b1819b0335 else (if page<15 then 0x7660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba8374 else 0x7e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b4)) else (if page<17 then 0x86210c0217842e085a10b0215842a085210a0cdf0427084c10948c88424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f4 else (if page<18 then 0x8de11b8236846c08d637a4235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c22719d2089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432 else 0x95e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c82388470))) else (if page<22 then (if page<20 then 0x9d213a02738e1b09cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426819e8099e133826684cc0996132826484c8098e131826284c433de130ccf019e30984130426004bf097c12f425e04bb097412e425c04b71d5012d825a84b4096612c825884b0 else (if page<21 then 0xa50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c289051133b81440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea else 0xad0159c33985660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a9a15302a5854a0a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac2950529)) else (if page<24 then (if page<23 then 0xb4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af659402bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b50569 else 0xbca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b62dc016d42da05b30b6416c42d805af0b5c16b49d005ac0b5616a82d485a8) else (if page<25 then 0xc4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e6 else 0xcca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a193032586ee0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a43140627))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xd4c1a9435206a30d441a84350069f0d3c1a7434e19c30d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06720ce219c0337866e0cda19b0335866a0cd219a03338666 else (if page<28 then 0xdc81b8cce506e20dc266d837006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a7 else 0xe4a1c90391872233d21c84390071f0e3c1c7438e071b0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ed0dd81bac37506e90dd01b9c37306e5)) else (if page<30 then 0xed01d9c3b307650ec81d8c3b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca43940726 else (if page<31 then 0xf4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c88e8e0f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b50769 else 0xfce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb443387ac0f561ea83d499b7))) else (if page<35 then (if page<33 then 0x104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b101420244040807100c201440207271006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e8 else (if page<34 then 0x10d03a30433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a02138426884c109621284248848108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827 else 0x1150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac4350869)) else (if page<37 then (if page<36 then 0x11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a9 else 0x125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea) else (if page<38 then 0x12d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c0bb0b3f128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c0497892e125a24b0495892a else 0x134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be873912f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b50969)))) else (if page<45 then (if page<42 then (if page<40 then 0x13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a2273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4da89b4136626c84d889b0135e26b84d689ac135626a84d489a8 else (if page<41 then 0x1450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4e809fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea else 0x14d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a29)) else (if page<43 then 0x15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a69 else (if page<44 then 0x15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa else 0x16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea))) else (if page<48 then (if page<46 then 0x16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d385a68b4c16962d285a48b48168e2d185a28b4416842d045a00b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a else (if page<47 then 0x17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e28cda8b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d else 0x17d42fa45f40be717cc2f945f20be317c400385f08be017be2f785ee8bdc17b42f645ec0bd517a82f4c5e90bd117a02f3c5e70bcd339a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb2119c47b45d88bb0175e2eb85d68bac)) else (if page<50 then (if page<49 then 0x185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb else 0x18d231a06338c6618ca31906318c6218c231803418c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b) else (if page<51 then 0x195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a else 0x19ce33986728bdb19c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b19d819aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a67246560cab)))))) else (if page<78 then (if page<65 then (if page<58 then (if page<55 then (if page<53 then 0x1a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce8 else (if page<54 then 0x1ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa035386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d28 else 0x1b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d78338435dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d69)) else (if page<56 then 0x1bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba43744ce70dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da8 else (if page<57 then 0x1c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386870c8e181c2e385870a8e140f50384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f40de7 else 0x1cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e29))) else (if page<61 then (if page<59 then 0x1d5208847538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d32003c74c0e971d2c3a5474a0e930e343a487488e901d1e15247450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e69 else (if page<60 then 0x1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa else 0x1e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb33903be877c8ef8338c3bdc77b19cb1dea3bd07798ef21de23bc07778eee1dda3bb07758eea)) else (if page<63 then (if page<62 then 0x1ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f27 else 0x1f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f7628463dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f67) else (if page<64 then 0x1fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f447e819c71f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc4042e3f4c7e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f683ecc7d90fb11f603ebc7d70fad1f582f5c7d58faa1f523ea07d38fa6 else 0x2042408080f901e203a407080d901a2032406080b901633c2405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f619de1fd63fa87f48fe81fce3f987f299e5)))) else (if page<71 then (if page<68 then (if page<66 then 0x20c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a40908119022 else (if page<67 then 0x33ba427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419ccf3106620ca41908319062 else 0x21be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0)) else (if page<69 then 0x223c447488e111b2234446488c1117222c445488a111322244444888110f221c0ac4886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e0 else (if page<70 then 0x22c0457c8af115d22b8456c8ad115922b0455c8ab115522a845488a89150229e45388a6914c229645288a49148228e45188a29144228645088a0913f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f else 0x234246808cf919e233a46708cd919a233246608cb9196232a46508c991922320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b11161))) else (if page<74 then (if page<72 then 0x23c247808ef91de23ba47708ed91da23b24760cdc91d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48d911b1236046bc8d711ad235846acce791aa235246a08d391a6234a46908d191a2 else (if page<73 then 0x24444884910121f243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b08f591ea23d247a08f391e623ca47908f191e2 else 0x24c44984930125f24bc497492e125b24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c48949121223)) else (if page<76 then (if page<75 then 0x25444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc49949321263 else 0x25c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b388a012cd25984b2c96512c925904b1c96292c425864b0896092c0257e4af895e92bc25764ae895c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a3) else (if page<77 then 0x26444c84990131f263c4c7498e131b26344c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa5b840f492fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e4 else 0x26be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d2853f934926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d19d426724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90ceb9323))))) else (if page<91 then (if page<84 then (if page<81 then (if page<79 then 0x27424e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b09360 else (if page<80 then 0x38605849ee93dc27b64f689ec93d827ae4f589ea93d427a667009e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd019a27704edc9db19d1276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a2 else 0x28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de67049f719ba27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de)) else (if page<82 then 0x28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5094a120fb52844674ca109420283e5078a0e941c else (if page<83 then 0x29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c else 0x29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e05a794b7296c52d4a5a14b3296452c4a5814af295c3a34a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c))) else (if page<87 then (if page<85 then 0x2a30545ca8b15152a282d0ca8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da else (if page<86 then 0x2aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e89b62a38546ca8d1519 else 0x2b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b26fe55a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac9558)) else (if page<89 then (if page<88 then 0x2bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc1597 else 0x2c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d7) else (if page<90 then 0x2caa5950b2996522ca2593cb27164d2c98592cb2516492c90591cce616462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b99bb else 0x2d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ec3b1167a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b9656)))) else (if page<97 then (if page<94 then (if page<92 then 0x2da85b4ccdc16d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b1695 else (if page<93 then 0x2e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dbe5b78b6e96dc2db6677cb6d16d92db05b5cb6b16d5 else 0x2eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b9716)) else (if page<95 then 0x2f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917711d165dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab9756 else (if page<96 then 0x2fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb1795 else 0x3028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d5))) else (if page<100 then (if page<98 then 0x30a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b1815 else (if page<99 then 0x3128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b1855 else 0x31a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b1895)) else (if page<102 then (if page<101 then 0x3228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d5 else 0x32aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a3232645cc8b1915) else (if page<103 then 0x332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab9956 else 0xcda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 30, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6622) : wantedMask i=outRhs i := by
  by_cases hh52 : i<3328
  · by_cases hh26 : i<1664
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
      · by_cases hh45 : i<2880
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
        · by_cases hh48 : i<3072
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
          · by_cases hh50 : i<3200
            · by_cases hh49 : i<3136
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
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
  · by_cases hh78 : i<4992
    · by_cases hh65 : i<4160
      · by_cases hh58 : i<3712
        · by_cases hh55 : i<3520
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
        · by_cases hh61 : i<3904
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
          · by_cases hh63 : i<4032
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
              · have h := outPg4096 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
      · by_cases hh71 : i<4544
        · by_cases hh68 : i<4352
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
          · by_cases hh76 : i<4864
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
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
    · by_cases hh91 : i<5824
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
          · by_cases hh89 : i<5696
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
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
      · by_cases hh97 : i<6208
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
          · by_cases hh95 : i<6080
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
        · by_cases hh100 : i<6400
          · by_cases hh98 : i<6272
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
          · by_cases hh102 : i<6528
            · by_cases hh101 : i<6464
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases hh103 : i<6592
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6581, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank58298) j)) : ∀ i<6622, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
