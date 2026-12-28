import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<106 then (if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x36e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c060201b331a101fc0321204311100807380c032f8501eb04400c307f090107201f0c03019d5b2eab02bb552b4020080501c3041910040430a302bb6858200808070401f630e601c0160a09070f0803019d5b30e6018040160a10080531c1684711160a0808010e0a0336f21c25030503c520020518031d0704042a03061201020c07032d01cb2f8502bb2f091721074920140c041b02a201d920010f040b0803048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020535ad01971c0d04060e070501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,591) else (if page<2 then (0x19d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b601410710060302ea33a54b1c072317070f0902019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e050202a531ab18083d0c2a0c220904318a018040200404318a0180411f1805032eea1b02bb166a40200704028f01cc31d21d192a06082f201110180d02070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c02019061103050800,577) else (0x3c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c04455729070301b42eef02bb68100840201008070b0201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c0901028e028f31f920400702211e090b0b0101c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010231c6041721070188060333e5091728030185060333e50642030e7706033c01031c01030c010331c1090b0c21077d0b08032f8502b301e11e080408070136e6052b1421050203db2fb103a3105420180702110e050c140b0d070230a40482120e15050333ad01cf111c03090807021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010103ac328a081f0907180811260a0233d973450107071f070230da38780828071107190904049d329c0204081f10200a07101605050e00,542))) else (if page<4 then (0x1a70a0707020f060334b30198020535b219010e04032d30eb01e8480e010938481007080c0301e0100b0404032d32cf018060220138070232d10180700c0606060301d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270a023192743b18040432c51b03cd0214100807191f0a0236e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e08210903019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a17080302905930a302db481828180709052f8502bb01c1030636ff01080619050401b401cd31a907110702172101070b0901b4019f31d70711070217210206082f110f0f0531d0018c351f012228280811100b036001900f091820010f080333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c10619030502e9019d32d11f110f07030710010e0c02019f1c440303019f300c24040334e825020432ff506b20051f0c0c050900,600) else (if page<5 then (0x1c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a0404019b1c0c19040105120803028e33e9630c10230201030106110c0302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e80722180504028e34e82303030612030803028e34e82021010204070237820c2c0202050236ff201803030114070102a5328804082f202907022f9002f8041f14240f1a0802028e02a53288045a02010306120107130d0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a040109021809020f038507211c050509150902623707071a1a02040121020f0c010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe090e020f380c050800,597) else (0x20010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a022ed302a7287a0204183708110a03019d5b30e672020c2f180f0a0a0302eb33ec03300c0a0604049d329c0204081f28110107100b02318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c171107091b0901318a01801f221622060230fa2837202011103f0a07111a0c0136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c0441060e07060236da250335040303ad0403082d050301c708111c0318060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080131b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e060236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435ab06022b15050436a05f210707050301c039020401f1070106040301b22317041014050700,551)))) else (if page<9 then (if page<7 then (0x2d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e050201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f070230a302a36710190720280803019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0234970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a0807120e080230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0811040330fc019008292f050402850804032d050403860d01021906071108090302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f008072420050800,587) else (if page<8 then (0x3941d07030335ca040201830404338602a507070a0e2257080536da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050101b432f6050b0809174d030b220b0236e3080403040333d9770d060121060203a4180403113f060131ca2907107005022ebb02a7287c0408100f30090233d23037030301cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b3018040040431b22830081e18020f083c0a01432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f04035a31952020210f30070333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf018010313706022f853f02fc03053192740c2f04040c0c0418192b050700,561) else (0x2c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e01930601338e080302035478070133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c05032ef102954420180703190803318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db16422819060202f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd1453240502028e31a1028318204d030903100a022d32ab01f80711101760080436da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f10150338060333a34f0c1018050202e833f21c070403028e33d1019c0211050232d567104029010f070301b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de1d070c44050600,605))) else (if page<11 then (if page<10 then (0x1c0200717010e0a07013801021801020801023e01031e01030e020803010401011e0102300103101002020e0102380103180802030133fe1903050741060233fb42027c30080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e0109060600,495) else (0x1c038020501e0180703020c060131d903ca07210f3806025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160a10080336d7010803910f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c0211707040301c01722030401c0201801060f020808001e01030e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d070700,541)) else (if page<12 then (0x33c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c14210602049d2f9d02ff02040834041c05170b022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a0134880180570a18170601328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060204b52ef102d9011f1f12432306070b0231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f03020c080700,624) else (0x80701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c12f0807051c080700,541))))) else (if page<19 then (if page<16 then (if page<14 then (0x30bd02b81e01402841070401af30081107051a070102e930a302ea201907393808033192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201c0012e030432f004b7020536ef380709040301c0330507040235af019b09030536fb041724040f060102bf01af30200a080d07012f8602b27709404406024330df7a064f110117080301f90c33090107070203040c0b0201c12e0907050a060133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e0807060132a2382012020b090806090131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050210100202180840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180701090400,469) else (if page<15 then (0x1c01b21030433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a7019102042d33f901df0305339f3801a7030535b129020501c01f020536ef1008071207071f080101af121e120e051a0a0800,467) else (0x1001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c020230a302b31f180306010703071e081927380f0804120101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120a020109070232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b0309080c0600,470))) else (if page<17 then (0x1001020220020108010201bd410118040101b533b80e280f210f0908040408110d01201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a0711060310010302010331910198283f0a070808010e020f0c000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060140200d0300,460) else (if page<18 then (0x1e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a2705011a02d917090111060703061f3b260d0132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140200f0300,461) else (0x2f8502bb17070a0707021707211227300e036e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b394744040201c00f020601c10e3003061b0602338b01802011040430df03d10408070c060236eb3c03090705022004020202a5328a480f05040810030902379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a080301b430f301fc07080910173a26072a10070e02019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c100700,548)))) else (if page<22 then (if page<20 then (0x32ef0408301070060232c51b02ce7c10201030080132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0f110d00,448) else (if page<21 then (0x36e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507022d31ba4e01f101af3d0408070203100c0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903032f32fb0a0e0220180712160a031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438110400,535) else (0x4201b60711012906010e0902754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288018302023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a137020432fc7d033404045e019101f807050c2c070407061b1c040401c3040218041410140800,444))) else (if page<24 then (if page<23 then (0x30fa5f2020213f0a0718090130a303a317086110060118050203161f09070130fa01a20204183f0a0710080a0131e120018503023288010431db047c030201f7319f38060e70060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f090810070202bd32f518091719080107180f111f11080809110120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c160800,449) else (0x400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f2106905022eef02d21107060317614809012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a2909012f30ff01c03f0908100858090233cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f10120607420718180900,517)) else (if page<25 then (0x20e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232c40180402707050232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00206190600,532) else (0x4331dc020431df40020431bc207d0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b1c02011130060134d4350321040136dd0105039f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e03040434c9033f02011b03031a090033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f30190900,433)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x4331b62001830402309001c0013e0908100182080230a3039f1b02710502019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e011b0600,430) else (if page<28 then (0x33ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801032d33ad01fc0c03444c07031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202020e0202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f070136d703221d031e0601028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f091506015930bd028928101602170702100807123e0910141201039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d021c0500,470) else (0x1c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e09070103db2ee902e707211728080a460a0401b532f518091719090e0a16111f1108080f01308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ad01840c171907060201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080101e01e01050438060101e01f020501fe01050408301e0700,528))) else (if page<30 then (0x18901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090132e102c908018841050230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060301ef3801c007111017070301b430d22101fc070712170d05301610030e0f11110230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f30040402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f0a0710200800,596) else (if page<31 then (0x2d32ee902e7070718021a0204180709090e0332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03032020020231ba1f06031721080809271f0b0201e331ba1f0917091f090916110f0808200f010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c02020808100301133810700402338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d0603090926200b00,550) else (0x18b01c0182718050427041418096706014302a50915202202090d0902270414180a66060131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c40103383b0203254002010180023e03010180010320043c030101800802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c030331d028170901071007090903328a01042eef03b30204329c06020432880105020408030331f5031c0407110703064f0a0231ef200a1b031206032f8602ca2029040631d01f200a1e050504080f200a1b03080a4620210c00,396)))) else (if page<35 then (if page<33 then (0x36e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c06022ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d210b00,450) else (if page<34 then (0x2ed4038620072a0a4618080131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710303370920510612060107051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180260400,416) else (0x100206030133d9018a2e0b04024001031004020236eb042711030429070035b1102001a1040130a102da40030230a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090132f52002070f030717010e0302050d023288380401050203190c015f0b0133c6225e030134aa07311918091649080101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c060134aa071a17192116113809015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a13070458070234aa18081819170a16111f190b0132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5118280a00,513))) else (if page<37 then (if page<36 then (0x34af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c060335aa08091017180601319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af30190502019d2fac01fd282820081002020b0a1f28100f022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a06035b019d31a9382830302e0307070b014330e570503807051b1424120b02400206290400,483) else (0x1f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711050433cf0870100807073108012d31d701d201f906212f290800,417)) else (if page<38 then (0x18001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321202c0600,366) else (0x2d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e2807022ef102a138080f210738080332f37c010e1018060231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201b432f61809170a170109080e0f220d0301e332d701f00f0a18061908011b01db762b4f0f030621090231ff01f00f0918030617080101811e210303432e903601f15f060317091f12073f0d0232c402ee071109173010080432c41d02d11809380109080d10300c0234a5021b682117060201ff030607040401ff030904110f060202e833f60810180811070103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080201f731e1091b0420283019090235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00,632))))) else (if page<46 then (if page<42 then (if page<40 then (0x2023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e780401018858338e104011500701339f1d1040110f09070201f00f03020438060132ac0180471831050132e102d10711090404301f1011300c012d32ab01ff1809170a370f210a025b35a30708040435a30906031e050201f00f03021c20300700,468) else (if page<41 then (0xe2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c6221540040110043c310400,491) else (0x338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b0603019d2fb42501f80703150722090431b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c0709070201941c01c0220111080305090207051a0201160703110b0203600d0131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a090318019f06182307170118090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090504019d2fd901f807180702011f01110607120e0201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e210151360a00,591))) else (if page<44 then (if page<43 then (0x32f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070234a20f31482105032d33a901ff080404348821780e0119060334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080331d94e0201fa020518071e021d2b0c0435901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c060020634881810306920060201f8030413020a02041c01370b0004b1010133b60180360300,521) else (0x40010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d09012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f300a370a00,510)) else (if page<45 then (0x31d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050234a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e110a0132a4200180410f0f050c08010230fd02cc06085719070303f17130cd3c1818103f080201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180370a00,543) else (0x31b001d9070907030c0a4c0901020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030135aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c30380700,512)))) else (if page<49 then (if page<47 then (0x30a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050231d17c7c071110172819240a0301fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010563b0600,514) else (if page<48 then (0x2f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f09040557090111070702173006022f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207110e021721060307029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e48080134aa0731192105022f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301041c200301019d329b096c023f0600,575) else (0x33cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf01860277210116080134cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af018912030335af0197020401ff180414040201ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0131fa1937091f050234a506780718050333d85101930418050233ef070204019e32a929061f050333d10197071104022f8502b3018040040334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070203041e1a11050301c03f030e04035d01c0112e040502a4261909081060400800,520))) else (if page<51 then (if page<50 then (0x33d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db275019060233cd0c2f410711081f080101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d001050008018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e17410700,497) else (0x2d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c020208180202101060030132f93d180657050101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840410800,382)) else (if page<52 then (0x200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f020332f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103100404030110100202100e0202180103080802470400,409) else (0x2d35a8020333f6010331e17710030232f508780f040233cf06027e040335aa0104038c010433d50277030432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002022d339b1f09170a181808052d339b1f200a18021616110f0b02100103080808490400,374))))))) else (if page<79 then (if page<66 then (if page<59 then (if page<56 then (if page<54 then (0x181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e030231bd46019a1f091e06065b31bb46019a1f020502040b0f1a053b12024c110001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d701870302019d31d9503f04025b01b333c6030434aa50221d040235d31020490400,560) else (if page<55 then (0x1e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e010905032d31cd01ed060e050401ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400,463) else (0x397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d101890303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd01804e0400,323))) else (if page<57 then (0x401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b180402540500,401) else (if page<58 then (0x349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070906012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e0208570400,402) else (0x33950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c020460060001800101040418030108081003016020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc010301f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c0102319f01fe070833075607031e020403011e01021c04020202025b0300,429)))) else (if page<62 then (if page<60 then (0x18601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e11030604072d080302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a090201f91f06031a1e010936090102b0090511070238030206350b0101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301b432f60711090f080a26090301a001901f090f19100f08031f05010b0f0a180e0803011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d3186818600600,662) else (if page<61 then (0x39f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301043c0202083802021030400301338e183038040120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c0202080810030131c201890f6104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e0012704043040600900,377) else (0x2020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020235aa010403940701080401100402020202046904006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20c02640400,375))) else (if page<64 then (if page<63 then (0x358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e030108040c690400,399) else (0x31a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e1008013395201110120f78070001800101020602770400018001012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400,460)) else (if page<65 then (0x31d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de20040230fc02ea07011051780700,490) else (0x33ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e02203207012eef039d022604012eef02da400823050101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f07020117020f0828060309030418081117070301e9070907080b060101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e010080703018606000180018102003081018001800300,502))))) else (if page<72 then (if page<69 then (if page<67 then (0x101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a0502110101870c00,492) else (if page<68 then (0x2ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac2237030402cb0e1802170918070402d90820030509100f110810060402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10060418020b15081007080803200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e0116050230100201870400,472) else (0x185019f07183a050401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10050a0a01870a00,521))) else (if page<70 then (0x2b00106071a1a07070434a307070a0e021a0601170a0301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b050d01870800,426) else (if page<71 then (0x5b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f0104170503266401c0071110170703071001180d010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e030401bd061a0a17010513080101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c142805021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c9010760019807111038060301c801070185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f0524050302cb07070a0e020f082109030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a201370717071201870900,511) else (0x1e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d0803041108022901f807071a01100f3109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b07012d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201f709190f0818060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807032d32f901df030501af30020502ab1802080a0e0208071907031f01870a00,482)))) else (if page<75 then (if page<73 then (0x1001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e050502c42807030d050301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070231fe02a5070701190f1127090230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c08044206011010020218010308084001870400,550) else (if page<74 then (0x4004020202020c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e06020233c707050c0e060b050c300b0130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b410280709071101880800,506) else (0x1c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c0303063807010402a606022e0504032b01ff060c0f1502052e0a01030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c0301103002022010020238081001890400,415))) else (if page<77 then (if page<76 then (0x1fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e060402ca0711101a011d0704019f1e2a17010906022d02bf043a04051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c0440030120023e03012001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010018d0400,431) else (0x1c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d92117030302d90818081005031001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310010302043c03014001021001020220020101c01f110f051d06010818018f0300,495)) else (if page<78 then (0x200103100802020206020204043803015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c030907050240010320040c01910400,414) else (0x380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d129083801910600,414)))))) else (if page<92 then (if page<85 then (if page<82 then (if page<80 then (0x1f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030103c00102081010030133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d09020705160601110f1e080201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0401950300,429) else (if page<81 then (0x2af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e0308080102bc1d020301e1071110380502338e18020302bd10080729050201e1030c1504030d28080202cd1b1d030202d90f12030302a8071110190701170802018b01c02602171110070202d9210e030302d928020430d60a0e021e0a0709070901400103200206030134a6041844040201bb061f011e0502018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f03020c3001980700,471) else (0x3e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b0030407290502338e010332fe10180302338e0612030231f302b007071811060220010308010301b5339301103001990600,380))) else (if page<83 then (0x200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c030809270601019c040709110b0c24080140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d0602018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c04019b0400,437) else (if page<84 then (0x4f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e2005050710070121171803024e01fd3f051305021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208020201fe01060b0d2307180801018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc03032538019d0600,462) else (0x14010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f0302040830070102cb07110e0217061b0801018b01c31c2003060602018b01c03f06031801a00700,393)))) else (if page<88 then (if page<86 then (0x1e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a070707090101f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f804032004011801a50200,410) else (if page<87 then (0x1fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090f060102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f080701a90900,427) else (0x81820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b102f01a90600,397))) else (if page<90 then (if page<89 then (0x105040503060a0e080206080a0f0820060101f00f0504191f060101f00f03061b0502030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c11070132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b070432b301f0070701190b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304202001ad0400,474) else (0x1fe01051c0719060201f901050107110d16080201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502050103040103100e2001b00a00,430)) else (if page<91 then (0x1ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a07070220080101f807050c11050202b0071110040332ab01f807070a0709011f090102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d0701b70800,499) else (0x1ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f807050c102001b80700,502))))) else (if page<99 then (if page<95 then (if page<93 then (0x1e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040234a3030301081504070201a007011704035b31cf01f906110504042501ff03062c01f808090e0217070131cd01ff040d0b0b15070101ff0301180c050201fc0311130414060101ff0c1c080c050131cd0401f80304121e070231d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c0401bd0300,433) else (if page<94 then (0x2ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c02021801030808020218010308010304040401c50400,317) else (0x2081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b70718011001c90600,345))) else (if page<97 then (if page<96 then (0x1f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110081801cf0400,342) else (0x2d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302b7010502ac010502a40711070101d90600,356)) else (if page<98 then (0x2060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e1020233890201e40300,299) else (0x1ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d02000288010102840289020002020401f9040002040401f70400,284)))) else (if page<102 then (if page<100 then (0x1c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed02a70200,280) else (if page<101 then (0x197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c602cf0200,280) else (0x196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a40101019c010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b02f90200,280))) else (if page<104 then (if page<103 then (0x5c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d0200,237) else (0x2f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016003c90200,218)) else (if page<105 then (0x2b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013303f10200,252) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d0200,104)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6743 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6743, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2198,0x36a1b23d6469b83b01cc07c83801b20c105f02dc1500a004f8274130091047021c1000720388124060028,31,0x59a49cf88a42a686610cc110c61ad24cf89e497e42e9e4ffc44b12b31af633f46fd032700e208406a296ce001e68ec45a0e750bde68b845914b3⟩,
⟨2198,0xd9184001f20f206082a010e07103000c0050021,75,0x2eec7f6097e2d52219c9e581b7273440d881e902730245b9c8da14a9114835ec4061215336665b4cc0998a3312661ca3a110f2f0042f4679889633ba673440011032966454ca6f07be132207383e116ce001e6288c6f99562cec2a2073a9a3a34803c60d17047911643c58d2b1a4d15023c7064b051734a43f4475e0886111c224cd1f9a3b11681ef43d58bd8⟩,
⟨2437,0x1b23d6469b81fc0fc07c836417c0b7054026412208704001c80e206002080dc060028,42,0x4bf88662c2425586de10d72f2827187580dc01af63db055d8f7219fe33f46fd0f421378083869699fd33a633cc4c294421dc6003cc6f993532ac69587e51a3f347622d04591a40152240f481b1a4d⟩,
⟨6743,0x1b23d63899c1f80e004001fc0e206002c012408203e0180078032005,30,0x2a58ea21c5c07c0c8b0bbb138c37ec3800f6c15762ae467f8f420b5e26f0107011302a234b4c51193532ac69585440a811d7840d8d26810b⟩,
⟨6744,0x6b23536170068832412208003f81f40e2030,6,0x6e909aa1b8035ec9be937c⟩,
⟨2198,0x6c8c1f20f206082a010e07103000c0050021,50,0x88797d4330c65a890e1a582ef85de885e8cf334ae1cc83df05ef039c261481e90362e6a3254b309734112c1eac3de800f314464d4b3b0e751d7868fcd1d88b434803c60d17047911643c58443088e34ac69345408f1c192c2f6028b8893⟩,
⟨2437,0xdd5eb1f3a010007c83801b20c1048821c0e206002080c0040018,39,0x5cb0b401a17343866c091b181729ea5a10b80103d206c31cc639074a0dd01c7836b070b21d243b88a88ee308be17bcb6718df2cec11e428b87753144695873a8a8815023c7064b1a2e⟩,
⟨6743,0x6eac4ce1f807c83a01820810388104060020,10,0xc3e873b206c2e846398c72192c59d85440a81⟩,
⟨2198,0x36460f907903041500870388180060028,66,0xb73972c11483aa081b14f40a9e2e805d30ba30e94695ccd99a0c342e6628cc41987221e39dc7138e0b2fba5df0bbd178f29bc01dc67985940b54073802101340a32042c33309850e8e2258b67000f3144637cd1f9a3b116859d85440e751e34690078c047911643c58443088e34ac69345408f1c192c2f6028b8893⟩,
⟨6743,0x6f5f58f9d012504001e00e005b824410e06802d016009204101e00ec06e020,26,0x665066a1c0a05e019805220134027403506820772043036b070b21d243b8c5798b531de2a2051505ef026862880079a2e⟩,
⟨6744,0xd9184041f20c103901c4076037,6,0x548903d206c5cd4b9a1a4d⟩,
⟨6743,0x1b23d63e74049410007c83801b209104381c40c004902080f0076020,17,0xe921dc6695c2f78d2d0268003cc511a56349a3f2854096761e3839d475e1a2e⟩,
⟨2182,0x1b2307c83c81820a804381c40c0028,47,0x661888799af2f0053d088194b320de53780e7144219e6695cd2c077513a01e904ef09ec1426225823c9a2e348022c875e0f181e2c221873a888e151059d85408f1c2d9c003cc511a56349a32585ec1a3f347622d028b8893⟩,
⟨2190,0x3647a6f07c83841a00c104e824411c08003881840b005002480f0060005,25,0x196f34364820b9592b329762e606be0cce133c3e481b081f813460c9c4d20d3431de64d4d2b1a4d26a03f6cd201a3d⟩,
⟨2198,0x1b23d3784001f20f207083681b00d006482e0110087,7,0x6838ce096b1215e6900d1e978f⟩,
⟨6743,0xd91e9bc1f20f207083601a00c9060828013e09d044021c0c2058,18,0xd0619ea0440540c70e94c229d05fd4bf388962d9c003cb971a40347a6948d1f178f⟩,
⟨6743,0x6c8f4de0f907903841a00c9060828013e09d044021c0c2058,2,0xbc11a57⟩,
⟨2190,0x6c8c1f20f2070830415008703880c0050021,29,0x1a57217a33d044710d40e1227202f788b20fc21f783dc87a90c1a1c3c3fd000f349668bc4581a3f347622d07908c66110c2f609a80893⟩,
⟨6743,0xd9183e41c20d806082a0138071030816409204101800a0040005,61,0x180e03da5a7c5a5172b2f5c3d6881e874917303d284bb8976199c219419786b40d0e026004e8d7c0a440ef803901660dd016e808818af31be63bccab1a2f11603ce0b970d3413486900d1e8f92134664d46820c6604206948d1f0fdb1cc639987490d17116468b82f7815431446958d268f21⟩,
⟨6745,0x37579d108003841b00d0054028013e09d04881c40da04101f80e806e028,16,0x2534540c95994c61af840d84a8895629d6219481e8971153a68f44590f92⟩,
⟨6745,0x1b23ce883e41e40e106d03601820b6054027c13a09103881bc0da06102080c0050020,32,0x1ec25ad0d06097c34302194b9594c612981d443a49a590e782d2843a96ce31be6958d268f3826a05cb84e41a3f347622d06331a4b34a468f84590f92⟩,
⟨2465,0x36460f907903841b00c1054027c10e07102c8124060028,36,0x21a6538ccc58dc1341e26848a989c334b243509a80893347a26904d18fdb326a34106331a52347c3a4868b88b2345c17bc0aa18a234ac69347909a57111c22185ec000f⟩,
⟨6745,0xd91e7441f20f207083681b00c105b02a013a07103781b40c204101800a004001f,26,0x7b096b4341825f0d0c08652e5653184a607510e921c7839e0b4a10ea5b38c6f9a56349a319879c172e34a468f84590f92⟩,
⟨6746,0x1babd3783841ba09d0388184092005,4,0x41040d8a5d94c6⟩,
⟨2465,0x1b2307c83c81c20d806082a010e07102c8124060028,53,0x17e0267c40f410409a5206c540cb959a5a33d8685ccc29a0e3416683c4e19a590e122684a599a571d24345c45813502e5c22384e40893347e68ec45a1a4b13486948d1f0f9213463f6c4591a2e0bde0550c51000f1e4264d4d2b1a4d1a0831984430bd8⟩,
⟨493,0xd9183e41e40e106c03041500870388124060028,42,0xd0b9a0b2e565b00bd701ed136a3d687a50d7c199c267803b81f8064e2684b6718ef2e5c68f469a09a41f24268cc9a8d0418cc0840d291a3e1fb622c8d1705ef02a82f60c511a56349a3c84443000f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨493,0x6c8c1f20f207083041500870388124060028,56,0x256616e895401672e7e3d687b019cb336e3d286be1a19343033384cf17211c3a08a80fc18032fe65f9473a81ed1f24268cd2009a41a6827207ed9a3d116468b82f78d0402a835140079a4b314463bcc9a9a56349a3258d1788b0347e68ec45a08931e4231984430bd8⟩,
⟨2465,0x6c8f4de10007c83c81b00d00648304110087038818408201d,22,0x5cc171d1ee46838d0b983e338266f88fc10ab1af8059837416ce001e62bcd2b1a4d18cc6900d1e978f⟩,
⟨2469,0x4001f20f207403841b60d806803241700a004f8274122087,16,0x21505a9890a9a0c337e66dccb799ea33d067b4a8194e821a842f4bf394c2⟩,
⟨5917,0x6b1c1fa0f907083701b60d806803241820a0,8,0x30285cb0a819a1833d43ffc808172e⟩,
⟨6743,0xda86c8f58fa9dcd203e41d00e106d83601a00c9060828010e071030816408201c,23,0x47e06be0f511b322e4461b8ba0206c5c74a6105ba0c8e398cb67194f34ac69347908c662e5c384c7491a40⟩,
⟨2465,0xd91eb1f4df9a407c83c81c20d8060824410e0710308120082030,39,0x40d8b9085522ea632e485411fb21566700d0b99b6341a682cd05022034ae26840878e132fea3a48bf388962f1e42f4d291a4019e82720d1f1a3d2d9c003cd259a56349a31989a8172e⟩,
⟨6743,0x1b2307c83c81c20d806082a01380870388164060028,53,0x198b341e4b684e190d4207a21d8d29070b12ea25c47e885960b6021982a302be0130026803506a30a440efc37409910dac6288c5798df34ac69346331350111c18a808585ef345c22c84d081ed112668fcd1d88b4345e22c05ec0f21001e398c6f20886⟩,
⟨6745,0xdebea744941fc07e83e41b80cc06081780b805b02c8140094005,6,0x33b015e204e3e48b96172b⟩,
⟨6747,0x6c8f4da24a07c83c81c20da06c034418209104001c40c205902400c0032005,29,0x9b61e843664743903634b26860b5a0f8b1a9226a07448dc11af869003260cf326fc3cb89c213862d9c64d4d2b1a4d2e5c398c7330de4⟩,
⟨6748,0x37ae071026810405a005,3,0xf7004d817d⟩,
⟨6749,0xdebea744941fc07e83e41c20dc06d03601a00cc060828013e08003881780b805b02c8140060005,14,0xb5c95031f16538c4dc8dc11f243524b959a592d9c64d4b970d7c⟩,
⟨6749,0xd91ea744940fd07c83c81c20dc06d03601a00cc060828013e08003881780b805b02c8140060005,22,0x4e1967129d65fdcc2a15032e5067b0b5a1a0c34086868d0c1a1634ba5b38d2b1a4d2e5c69487e88e89⟩,
⟨1083,0x6c8f4dc0b605402000e205e028010406002c014008003e019,7,0x104421d8876316a6958d26862a⟩,
⟨1083,0xd9183f41f20f207083681b00cc06403041500870388164060028,57,0x15562d38473466a8f971ec63e2c4e009b613723e486a4972b34b2685cd059a0a138610ec3859a5d34b835f0c9a9a56349a4d404470e631ccc3790d2d8c66192c003ca631a57348033ccd290fd11d1219302f79a2e116426840f68893347e68ecd1788b017b03c8444308b4⟩,
⟨6749,0x1ac908003e41e40e807083701b40d806803341780b8050027c13a091,7,0x5f6ca73133e2a066614b5c96b5⟩,
⟨6750,0x6b242e00fd07c83c81c20da06c034019a0c104f82741220800388140098030,16,0x29c635b8a819a1a25345cac7c909b91f166974b6713502e5c52cca6312b3⟩,
⟨6751,0x1ac907e83e41d80e106d03601a00cd060827412204c,15,0x5f6cbdd133e1adc6614a819a1a34364a68b9593502e5c52cca6312b3⟩,
⟨1083,0x6c8c1fa0f907903841b40d806403041500870388164060028,47,0x521c452129521946860cc2996f2d685ad47c589b91f24697c9598da40876690067996ce326a6958d2693502e5c3790a599a5b0bde68b845909a1347e68ecd1788b01e4207b46330886112622d064b0bd8001e61f4a631a57⟩,
⟨1083,0x36460fd07c83c81c20da06c03041500870388164060028,36,0x307c47fcba9926d23f66700b959a0d34305c9c7ff978f217a10eca6310102e5c695cd2d85ef345c22c84d09a3f347668bc4580f2103da31984430893116832585ec000f⟩,
⟨6752,0xd2105c02000ec07483941b80d006683041780b80500244118071030814009804101f80c0058028,10,0xa7a19b410ce67344bb0d6913305d487c58bc7⟩,
⟨6749,0x3647a9dd2167401f20f207083681b00d0060827412207d03881900c205002080fc060028,33,0x17e0267c2654d059503330a6974b6016b92d6a698095994bb1af861404ab0d991f2460f84db0f721e966900b67193534ac69347908c6626a05cb8a598ba0⟩,
⟨6752,0x1b23d4d84001f80f907903841ba0d8068032417009d044021c0e20640308140082030,21,0x126d23fc6700a609a0d1af65a986cc8f51136c69487a10fd118ce52ecc9a9a5618cc40d8d26978f⟩,
⟨6753,0x3647a9bd2107b01f80f907903841be0dc06c03401980c906082c412208803881900c205002080fc060028,25,0x103d12ea5f80d05886724e45a984ab0f51136c69487a10fd12bd6319cb67193534ac3f28633172e206c6934bc79366⟩,
⟨1083,0x1b2307c83c81c20da06c03041500870388164060028,63,0x5e586b690d72bdc485495991f81b486984a819a6026cc67d8ce519c529e865bcb5a16b92d7042b8bc790bd19e669745e38b9117401d4481b043b34b65b38007994f34ac693464b0fca18cc4d40b97088e347418a82f79a2e116426840f68893347e68ec45a1a2f11603c845ec0e631bc82218a599a57⟩,
⟨1083,0xd9183e41e40e106c03041500870388164060028,36,0x2a065af8c09903d0e4c1d44385971d134a4df8bc7864c29843a4821d9a572d9c69349a8172e111c18a82f79a2e116426840f68893347e68ec45a1a2f11603c844430bd8⟩,
⟨6743,0x1b23d3683e41e40e106d03601a20c104882000e2061024011006000c,21,0x172b343040d8b5a0d991f243e2c1f489a81af83704d200cf326fc3cb89c213861bf45b38d26972e⟩,
⟨6747,0x1bd7cd103f41c20dd02c010403200a,4,0xdac0dc8a630ea8⟩,
⟨6752,0xdebeb240c2058020807403200a,2,0x1b906f8⟩,
⟨6753,0x37afa9d07e83e41c20dc06c03401980c105002000e206102c011004000c,15,0x67b0d0d15032e563ac07c9078c07ce364c6c30d7c31f86478b971a40⟩,
⟨2657,0x6c8f53a0fd07c83c81c20da06c03041500870388140060028,59,0x4a54530998532fe66a48e696b510ec3e2c0e709b934bc5b38c9a972e0b6014641e4010b25663e48c1f17b234be369064b06d634c06900d309a5b0108695c03b806a0084628831505ef345c22c84d081ed347e68ec45a1a2f11603c84007843b111c4d404498c6617b02218d2b1a4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2657,0x3647a9d07e83e41e40e106d03601820a804381c4060028,58,0xbfc93e42f745f509e1996d32d4481090410d719aa37046e38a61307c5ec8d2f92b31b48698436b1a60348032589a807750b6014641e4010b34ae01dc0350042111c62883150c6634b610ec2f78f21345c22c84d081ed110c224cd1f9a3b116868bc4580bd834ac6934042000f⟩,
⟨2657,0x1b2307e83e41e40e106d03601820a804381c4060028,57,0x14cd23fc46b8b74926d226c52204520c8f33805cb09a51a0d2a066860cf2998b2e4e5ae47ff90ae2f1e33cc5309a5b20205b3804213502e5c1dd4d2b807700d4010821d888e31446958d26862a0bde68b845909a1347e68ecd1788b01e42003c0f68c6617b0221844988b4⟩,
⟨6749,0x6c8f53ba42ce803e41e40e106d03601a00c105e027412208804381f40e206102080fc060028,27,0x540cbdd19eb2fac4f0ccb6996c2408482086b92b3297637046be0dc71b0c69745c88e9f3480653cd2b1a4d18cc4d40b970ba0⟩,
⟨2657,0xd9183e41e40e106d03601820a804381c4060028,58,0x52b103d10ec1c2c4ba89710e28219ca7a19a933165ae0857178f19e669745e386d607b41d441b9903614c2695cb670c6626a05cb8d1d077506e8021003b83c800d4010821d98a234ac18a8d26888e021617bcd1708b2134207b44499a3f347622d0d1788b017b03c84443000f⟩,
⟨6743,0x6a741fa0f907083701b00d10608244100071030811006000c,14,0xd0b9a0b2e565c9c7c90f8b07d226a06be0dc127084e186fd1a40⟩,
⟨6749,0x7e83e41d80e106d83601a00c105e028013a08c,9,0x129529326614a819a1b25345cacb971811⟩,
⟨6750,0x3f210007e83e41b80db05e028013a08c,6,0xa449295342e6614d059a0f⟩,
⟨6754,0x1b23d4ee6881fa0f907903841b60d806082f01220710308160088041018008001800a,23,0x6150b60172834bc60f8bd91a5d25666984d2b86d634c06900b671a56349a31989a8172e0bde3c84c3e9811⟩,
⟨6754,0x3647a6dcd103f41f20f2070836c1b00c105e02440e206102c0120088041018008001800a,8,0x2e3a4df86799a62302268fcd1d9350⟩,
⟨1083,0x6c8c1f20f207083601820a804381c4060028,49,0x8660e281c8438589a526fc5e3c6799a400dac14841ed075106e640d8d310e9214c20f2003b806a06e8010821d810b0c5417bcd1708b213425b38042000f31446958d268bd8345e22c0d1f9a3b11683c84443135011265cb844701ed⟩,
⟨2657,0xdebea774859d007e83e41c20db06c83301820bc048821c0e206102080c0050020,41,0x8670e28589438219b433162f1cd0d874a2e562e8c7c9054807ce69706c98d861af85b38c6f98fc18cc3ce0b970f3100d401dc17905b00a3239d40878e1334803a48007862a0bde68b879098a2⟩,
⟨6754,0x1ac9d3708c41c20d6068030417809d048823010e028,6,0x452129721946614cb79350⟩,
⟨493,0x36460f907903841820a804381c4060028,52,0x2e7e5bc06b3979a2e58686cce699ba34c44acc6d20a61206c1b581e4052134c001dc03505ef05e4043cd170e13116468e8d200e9219e833cc67b97821e623cb4bf997e51cea10ec0f6888e0108003cc511a56349a32585ec08b411263c84443172e⟩,
⟨1083,0x6f5f4de0e106882440e205c02d8140092005,16,0x6623d280350d9707c432640f78d491af837049c2138631de63f0d1e8d34⟩,
⟨2190,0x6a7734811c07e83841ba0980308104030005,5,0x1661af816e8bd714c6⟩,
⟨2657,0x6eaf3a20fd07c83841b80cc06082a014008003881780b805b028013408803e01d80c405000c,20,0x336853c443a9a1b207a288cb958bb60ce427fc7c90d4f0d5a0f9c1f118fc32ac69585099700⟩,
⟨2657,0x37560fd07c83841b00cc06082a012208703881840b204902080c4050018,46,0xa48150329e84a54cf599b3330265e8cb6996e32d665a8865040914c216e80f781661af85b3864b0c6626a05cb850989e01ccc5c004329a2e0bde25204b5888e347a3c84d1788b0315e10ec68b85c31bc8398cd2b000f⟩,
⟨6755,0x669023809c04c01700b603c01d8080030005,4,0xd0e14882dd0110⟩,
⟨2657,0x6c8c1fa0f907903841b40d806082a010e07102c8124050018,46,0xb9417f934185f54c1f13c332d865acbd910c62194697c9599a631b48298421d8d17192c4d404498a1313bc1e907318de42e0069004329a2e0bde25204b5888e347a170c0f68f21110c68bc4580bd8315e6958d26800f⟩,
⟨2657,0x36460fd07c83c81c20da06c03041500870388164050018,12,0x112c4df885e8cf414c2170cb670bd811262218b9701ed⟩,
⟨6745,0x3647a9d07e83e41e40e106d03601a20c105802a0122071030816c0b204802080f8050005,44,0x2fb652dcbfe17122ea440f4c1f0baa30a83fb0b9414f42d686830cda06d63430686cd171a59116405986a48cf41af837049bf0f2e27084e18b6718af32ac6958d268c9618cc4d40b970e631ccc3790b801a40⟩,
⟨6756,0x1b23d3784001f20f207083681b00d005c024410e048,3,0x225885e8cf4⟩,
⟨6757,0x1a9dcd104701fa0e106e8184082005,5,0x1661af81b58bd714c6⟩,
⟨6758,0x375624a0fe03f41f20e507083701b40d806803041600a0040019c0bc03e,14,0x81e970d2a062ec8a7f16b9204e5bd4b9616ce32ac6958b971700⟩,
⟨6758,0xda86c8f593a6e12503f41f20e106e03681b00d006082e81600a804e824410e080032017807c028,26,0xb0d88ad2fee4ac8a81972829e84328cf61a0c340866d0cb79a1a34306858d0d9a661ee43d447a596ce349a4d40b971700⟩,
⟨6758,0x6c8f53a0fd07c83c81c20da06c03301820a804381c40b2028,53,0xf8b2d682088cb60a2d219419c82048d4f0d5a0f9c64c81f41b2e0608d3306d602cc35f0c7e0c9618cc4d404f60e631ccc3790d290fd11fbe2740d329a2e11646990d2c864e3480278050981ed02a82984c51172e11265b384430bd8315e6958d26800f⟩,
⟨6759,0x8e01700b603c01d808003a014,2,0x3438522⟩,
⟨6745,0x3647a9d07e83e41e40e106d03601820a804381c40b2028,47,0x5ca0bfc9a0c2faa60f89e1996c32d65ec886310ca34be4acc36b1a671b486998d329a2e13a022c8d321a590c9c6900b6718af192c4d40449972e142627804ef07a403da398cb80015417b02218c511a56349a042c530800f⟩,
⟨6758,0x36460fd07c83c81c20d80648304160091,4,0x2e4e4d28bc79350⟩,
⟨2657,0x1b2307e83e41e40e106c03041500870388164050018,11,0x345c7490cf414c2170c5ec088634cc284c0f68893⟩,
⟨2657,0xd9183f41f20f207083601820a804381c40b2028,17,0x1a591d2433cc326015414c2699800798a234ac69345ec08b41126221850981ed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨520,0xdd5e9bf3740f2070830416009104381f40e206102c812408203e01e00ec040018,43,0x4b548aa10d42fc05f54cc306bb0e124f0ccb5996a0ce41c6c86310ca145a4acca598c5a207a52ecd318b78175010ec74902081a2e003cc57994f34ac3258d178c6626a0398c7330de40bde3c84d201a3d⟩,
⟨520,0xd9183e41e40e106c03041500870388164050018,35,0x5a989a5178f19e808207a8886534a468b8d1f05ef0b865b384580f2126a0224cb970a13129025ac4f007a4172240d85308e6318cc22184ef01ed17b0653cd2b1a4d⟩,
⟨6745,0xd91e9bc2000f907903841b40d805c024410e048,3,0x4df8d320cf4⟩,
⟨6756,0x3757a9dce804001f80e106082e016009104381c40c205902080f8076019,26,0xcd9196d0d7c432838d92b3270828b46be0c5a1b2c1b585bc06e6207a2ea03271a40329e695863313501cc6399881b1a2e⟩,
⟨2657,0xd9183e41e40e106d03601820a804381c40b2028,38,0x81e9858175460f87f60dc02d625a98bff911b26945e3c6799a6413a022c8d2c96ce32ac68ec45a0c6626a0224cb970a1313c007b47330a6102a808205ec088631446958d26800f⟩,
⟨520,0x6c8c1f20f207083601820a804381c40b2028,32,0x207a61605d5183e1fd83700b5317ff22364d28bc7864e0c983a4853082081ccc5b38cab1a56349a68ec45a0c66110c4d40449972e142627800f68bd8⟩,
⟨517,0x37afa6f07083441220710308160092005,15,0xf9c6cb81ef1b263d286be0205270863f0d201a3d013c34d0c778d04⟩,
⟨2657,0x6f5f53a0fd07c83841b80d806803301820a004001c40c20580248080018005,3,0x7bcd308d7c⟩,
⟨6756,0x6b2734811c04e02600c203c0100060018005,3,0xef82dd0110⟩,
⟨6760,0x6c8f53b9a407e83e41e40e106d03601a00c1058027412208703881840b0049020808003000c,26,0xb9417f934185f549e1996c32d660f886310ca2f644accd2f8da414c22238b80000f315e6958d268c961e4231989a81a40⟩,
⟨6761,0x1bd7d3782000fa06102c014009204101f00ec040005,11,0x28b462d0a1816f01e301038e9f323c653cd201a3d⟩,
⟨517,0x1b23d37e6901f20f207083601820b0048821c0e206102c012408203e01e00ec040018,35,0x6150c1f16c02e505ec8d2f1a5d25662984d34103634d26968a599a64040a02781080d341a085b3800798af31de6958d268f2118cc4d40b970fdb348068f4d291a3e⟩,
⟨517,0x6c8c1f20f207083601820a804381c4050018,34,0x70982201d244d28bc79a5919e808144329a52348068b8d1f1a3d0bde170cb67000f345e22c0790888626a0224cb970a13129025ac4f009de0f4807b45ec0208⟩,
⟨2657,0x36a1b23d3783e41e40e106c030416009104381840b0048,13,0xe1304403a489a5178f3480696467a1a3d2d9c003c9a8172e⟩,
⟨6746,0x3757a9dce803f41f20e106e03441820b004882000c2058022008003800c,22,0x35f19b4207a686c3948dce2e561e307c90d9307d235f06e09384270c37e8b67191e34ac4d40b971a40⟩,
⟨6751,0x1b23d4ee7401fa0f907903841b40d806082c012208703881840b0044020808003200c,30,0xb9417f934185f50c1f13c332d865a8bd910c62194697c9598da434c26968d2d8c9618cc4d401e4010b0dac6980d201a56349a02100079a2e⟩,
⟨6760,0x3757ac907e01c40c2058022010407c03b0188080032014,14,0x50c078c145a27d862d0e9816f0148474f9036323c653cd2b0c66⟩,
⟨6746,0x1b23d4ee7401f20f2070836018209104381c40c205802080ec062019,36,0x30a860f8b6017282f646978d2e92b334c26968d2f9a5b30fa69a036b1a6034805b380420c6626a05cb850989e000ee0f20d17006a00846288d2b1a4d139e1e90085800f⟩,
⟨517,0x36460f907903841b00c1054021c0e2028,37,0x53f1fd421d8b60168826945e3c6799a5a13a022c85309a521fa215181ba010b02a8081410416ce0108003cc511a56349a22d0443135011265cb850989de0f48273c0f68bd8⟩,
⟨520,0x37afa9d070836c1980b0050024411008704001840b0050023811004000c,11,0x36a86620d510f180f886c98d7c31f86478d200cd0⟩,
⟨520,0x37af9a407c83841b20c1054024410e0710308104062018,42,0xa449295342e6604cb590ca256608201b0829c34c807c074901f8013c3874c0197001a683410d20022a19e868f42e18084001e62bcc778f2118cc4d40b970a1313bc1e9073a97e52fe63cb47989782⟩,
⟨2657,0x6b274dc23107083581a00c105e02e815009d048822010e028,6,0x45692b220e46988cb79350⟩,
⟨3268,0xd4e8530198071036018408800c,5,0x3e71b2636186be1a40⟩,
⟨493,0x1b2307c83c81c20c1054021c0e2028,59,0x5cfc6b396f025663690662179a1f245cb0b959a1b339a66e853083c80dac69a0d1703be34802740459007700d40d846798cf419ee0108085815404105e087988f2d2fe65f9473a8205139e1e904ef09e013d807b4b97000f314462bcc7e1a56349a32585ec08b4345e22c04498886⟩,
⟨517,0x1babcdd668c1fa0f907a03b01c00d806082601220870308164082021,20,0x1574409cb4f8fec2dfa5ca0d0d9a0f22061c243f007b90e1e68bc540967630603258b9a1700⟩,
⟨520,0xdebea741c00cc04001840b60500248080018005,9,0xd4e0f260f880f78d931af863f0c8f1a40⟩,
⟨2657,0x37af9d105401c40de04f02080e805000c,6,0x1ef8f4a10ca37404bd08b2⟩,
⟨3268,0x19a408e027013005b0100060018005,3,0xf002dd0110⟩,
⟨520,0x37afa9dcd203f41f20ec07003601820b70500260122080030816c0a00490100060018005,16,0x2d285f6cb94133e34186614d0c1a1b2e5652f06620208315e69007491700⟩,
⟨6746,0x33a21700a4050015008003881b40a004902080dc060028010004001a005,24,0x7de622037418e80e9409784bd0971199c2678432832f0800027403500121510394cd201a3d1a682690459073c⟩,
⟨517,0x6eac1fa0f907a03801b00c1054024410e07103681840b204902080c0050018,27,0x4d001040cc434b4081400798af31be63bcc9a9a56345e22c028b8c66150259d8c180c96347a341068b88b2345c17bc7908f92⟩,
⟨517,0xd9183e41c00d806082a012208703881840b204902080c0050018,46,0x40619b41146683c39e0b852d8a2194b4f968412f82b8481e8f4a12ac3a7c4de09b5206c08144d189a42d9c637cc9a9a56349a3198540967630603258d201a3d1a08345c69a02101fb6003cd291a3e116468b82f78f21⟩,
⟨520,0x37ae05f02d80f8076032,3,0x19c874286b2⟩,
⟨517,0x6c8c1f20e006c030415009104381c40c20590248104050018,24,0xce43a0834d0793041028a843287a413c025ac4a402051a2e3410c8f1a56349a3198d201a3d116468b82f78f21⟩,
⟨6746,0x7e83e41d00d806082dc13e09d04b024411c021,4,0x10005c9cb9a0809⟩,
⟨2016,0xda86c8f53b9bacd183e41d00d8064830416e09104381c40c205902080dc060021,30,0x8fc137c2e6a35f081e8d991ea22aec4db0c50173040d8d2d115321a81c243f007da0f721ea438796ce326a6558d2b1a4d345e3c846331a40⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1892,0x3647a6fcdd668c46221d0fe03f41f20f2070032418209104381c40c20500278104060020,20,0x25b2440c8a990d4268a5a28384903d0e52373875807642e006934b3b178f0e8e2a04c180c96⟩,
⟨2016,0xd9183e41e40d806082a010e07102c80c0050018,49,0x956136c21945cc097117401d4481b07641b8237b489b19c0342e6834d059a0a341e5a6439e07470fc0637cc9a9a56349a22c0633167615102a04c180c96348068f4d291a3e217a5e3c67a020503da224c5ec08b2345c17bc7908886⟩,
⟨6749,0x37afac9cdd092843a0ba05b827013009104380f807803b01c00c8040018,6,0x384811a2204003cd1785ef⟩,
⟨517,0x6c8c1f20f206c03041500870388164050018,54,0x39487931b2635f0384911922064d00d2e8dc11bda44d8ce0196f341a6828d07969934b028a843287a413bc27804b589ec1290284c3f0178f217a33d01029a401fb668f44591a2e0bde6478d2b1a4d1160224c7908c66110c59d85440a81306007b464b0bd8⟩,
⟨2016,0x1a6f0e405801d00e006c032412208704001840b6020,9,0xd7c0f0a4df06e090af226c68f485e8e92⟩,
⟨2016,0xd91e9bc4940f907903801b00c1048821c10006102c8120040019,19,0x3a7c57090362d325c9cd0719c10fc01938bc79a4019e868f4c8f1a56349a2a04b3b1830⟩,
⟨6751,0x6b2734414008e030413809804001840820380180080034014,5,0x5220df02e7836b0991⟩,
⟨6754,0x1b50d9187e01fa0f906c030416e0710308140082030,12,0x1ed840f47b289982d3e61507c597282e4e64d4d2b1a4d⟩,
⟨6751,0x36a1b23d64e7401fa0f9070036018209104381c40c205b0280104060019,26,0x39685f40e16440cd079a6234be17d8c5798b531be6478d2b1a4d1e423198b3b0a880216003cd170747150260c064b060d⟩,
⟨6760,0x35939a213385002300c104e026010006102080c0032005,10,0x15f00720b542e7836b099115102a04306810b⟩,
⟨6761,0x6d436462670fc03f41f20d806081c40bc041,12,0x157640f47b2969f30a85ca0b93995634ac69345409676⟩,
⟨6762,0x1b50d91ea773a00fd07c83801b00c1048821c0e206102c8104060019,33,0x6bb0be84a548819985341e69a495994bc1af837886c31a5f2e0062d423c85170c9c1d1c540860d34d06900d171830192c319879098df31446958d26800f⟩,
⟨6762,0x36a1b23d4ee9b81f20e006c030415009104381c40c205902080c0050019,24,0x7b401cc0350866057c25c42d50751206c69a839e18a231be6958d268c6615102a04c180c960c1a042c00788b2⟩,
⟨288,0x6c8f53a0f907903601820a804381c40b2028,42,0x34805f40e16440cd079a690dac40d8104012034b004c451509d013bc2780d351a521fa219387ef9a40316a2a205409830345c22c83f0015431446958d26800f0c1a08140f68c66110c224c64b0bd8⟩,
⟨305,0x6c8f593a9bce803f41f20f207003601920c1048821c0e206102c8104060019,42,0x90a844d1aa810406e38d860e5a164038f1a5f0e1669488818fd134d019387ef800f314462d4c6f8f2118cc68b823c9a56349a145c85e996f341e44d8ce01a0d2d321d1c540860d2cec60c064b178f⟩,
⟨6751,0x37af9a2133830413809804001580a80410180080032005,18,0x2a303b700e601a815f071e0b542e7836b0991314462bc64b0a8802161cf054098df⟩,
⟨305,0x6c8c1f20f206c03041500870388164060028,49,0xdc0026215b83a8886612981d282c8071e0e16440cd2f913633806834d0796990e781d1cc5a98df34763c84b3b0a88150260c03250647345c22c83f0060d03da31984498c962f1e33cc0900154040a2f6044318a234ac693400788b4⟩,
⟨6760,0x364624a07e83e41e40f006c03381920c105b82c0140087,15,0x47d4c1f16112c0c685cd0819f92c2e5a10af19a0b341453f8b93978f⟩,
⟨6762,0xd91e7401f20c105d02dc16009c048822010e07d038818408203c01d80dc040014,20,0x20de6960385854605a6026803503c10dac003cc5118af1e422a20d17047934ac693464b0517⟩,
⟨6763,0x6c8f53610007e03e41d00e006c03241820bc0580280122087038818408203b,18,0x5488c67207a4464a7a99c0336865bcd069a0f2d325b3854096763060325881b1a4d⟩,
⟨288,0x36460f907903601820a804381c40b2028,43,0x313c81e9a582e6a69aca599a6a206c69a088d89d013bc27b050981312f1e42f4679812008f222c83f0010b02a81834102800f31446958d268fca347622d028b889318cc22185409676306007b464b0bd8⟩,
⟨305,0x3647a6f07e83e41e40d806082dc13e09d04b024411c0710308104060021,10,0x6820cf434c45e3c4001a5a2e686948d1f0809⟩,
⟨517,0x37afa6f04001c40ce06102c0124060005,7,0x33380fc09a41a683410c779935⟩,
⟨2016,0x1b2308003e41d00d806082dc13e09d04b024411c021,3,0x2000b4c8809⟩,
⟨305,0x3647a6fcdd668c1f20f206c030416e09104381c40c205802080dc060021,30,0x55d8dce1b8240f488d97352cc21f80bc78cf4040a2e60098915321a81c243dc87a90e1e2024007995634ac693464b1a2f1e423198d201a3d⟩,
⟨6746,0x1b2307c83801b00c1054024410e071030816009204101800a0040018,58,0xd2f0dae26806858d3112b321ae16e8b9589b51af8370475806f81d503d284cf0cd014c20ed00378f921f2e1e403c7020503f0027819389a3134834d0682000f31de6478c9a9a2f116059d87ed9a40347a6948d1f08b2345c17bc79087470e782a04c180c9618cc637cd2b1a4d⟩,
⟨305,0x6c8c1f20f206c030415008703880c0050018,40,0x206c3a7c3b2078e1b8237b489b19c0342e6834d059a0a341e5a64bc790bd19e869683a38131323c6958d2688b0112631985409676306007b464b0bd802406900d1e88b2345c17bc7908886⟩,
⟨1892,0x6f5f4de24a07002000e206102c012407803801900c4040005,12,0x2f001cc709806113e81e3869a0d0431de6478d201a3d⟩,
⟨305,0x36460f907903601820a804381c4050018,49,0x1a6834d644d89a014b333806974d069a0a2d325e3c67a076434b028a843287a413bc27804b589ec1290284c0989a401fb668f44591a2e0bde003cd2b1a4d1f9422c0d1d88b411263c8463308862cec2a20540983003da32585ec0120⟩,
⟨6746,0x6c8f53a0f907903801b00c9060828012208804381c40c205802080f8060020,30,0xb749682207a3ac09b68c8f1b9c1e40d340dc11bda44d8ce01a1c341a6828b4c87510e8e6478d2b1a4d1f943198b3b0a88150260c064b178f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨6746,0x6c8f4df9ba07c83c81c00d8060824410e0710308160082019,37,0xe9f0f1c40d86e39a681b82446c5099a5a08ca6980bc79a4019e868f4042191e1f94145c633167602a816a82c8051902160d84021060d31446958d268a88150260c064b000f⟩,
⟨6754,0x6c8f4db9a207c83c81c00d806082f013e09104381c40c204802080f8060020,35,0x530c73f8ab92dea5fc481e8f63307c6900b4a169f30a833ccb9417272d46686cd07910330fa26443a887472d9c637ccab1a56349a3c84633167615102a04c180c96⟩,
⟨288,0x1b2307c83c81b00c1054021c0e2028,59,0x3ac055d910b207a3d94cc3169f2d3866bca7e1a5229e83fa87e89a580a7615184e809de14266988a6f03c8039c11e4d1708b234b401a82d285aa06e8010828c810b02a8183409881202d9c021000798a232ac6958d2688b41160145c4498f21110c59d85440a81306007b464b0bd8⟩,
⟨305,0xd91e9bc1f20c105b827412c08e04382000e206102c0124078030,27,0x686cb958265297847346be0b981ec6267866803611f2408140fc0327134634d06820012001e63bcc9a9a56349a3f6cd201a3d⟩,
⟨305,0x3647a6fcdd668c1f20d906082dc1220870388184082021,44,0x1f245cac4db14c31e9440d871585520a9007c86c30d7c242a65b4d0b810f3312661c70e90bd221e5fd4bf38cf419f004c48a990d40e121ee43d207a90e1e2024007993534ac6934d178f2118cc39d4d201a3d⟩,
⟨517,0x1b23d3783e41c00c1054024410e071030816009204101800a0040018,48,0x32de48209a01a1b25664e0c86b85ba2e5626d46be0dc10df03aa07a5099e06c23e48530878e040a07e004f03271346269069a0d04001e63bcc8f1935345e22c07ed9a40347a68b82f78f210e782a04c180c9618cc637cd2b1a4d⟩,
⟨6746,0x1b23d4ee6901fa0f9079036c1920c105b826012208003081600820370180080030005,34,0x6b897b22e8460f8b4e16cb34bc4acc9be14c3268035f02dd02130dd02e8c3a50a9d207a5a28b80187d2d9c637cd2b1a4d15101d1c64b178f1c3a5f9cbfa9a40⟩,
⟨517,0x6c8f4de0f9079030415008703880c0050018,40,0x10ca25584b88c371d3e1d4481b1a5a1c3a5fd4bf38cf419f0081439e000f31be653cd2b1a4d345e31985440a811cea6900d1e9a2e026217bc79081202cec60c00f68c96110c224c4580bd8⟩,
⟨6754,0x33759a30bf04001c00db06082e81700b0048822010e07f038819c0c2041,13,0x145d28e841bca6f13450e121cbc7580abb150259d8c180c96⟩,
⟨517,0x3647a6f07c83c81820a804381c4050018,54,0x4fb078e186e3a7c81b168a207a69887a501c81c3a5e3c85e97f52fce33d067c076434b028a843289de12d627b04a40a13040a04c4d1705ef2d9c003cc8f194f32ac6958d2688b011263c8463308862cec2a20540983003da32585ec0e7502403f6cd201a3d⟩,
⟨1892,0x19d012504602000e006d834019e0ca063026012208702c013808201c,11,0x36ccce994e222061b580e71a2e001e2a04c1810d7⟩,
⟨1892,0x1bd7d4e89282000e006d834018c0a8048821c0fe07c03b01c40c205802080f8060028013008003c01c,35,0x6510c450b5f204e09045dd841e12fc21943b217941af8084c4a60ba30e941cf0009000f3144637c28b8f2118cc2a2054098301d243874bf397f5348037045d61956⟩,
⟨517,0x1b23d3783e41e40c1054021c0e2028,53,0x111c29fa284c3b211fd26fa37045d6103d2d145c00b9a187d206c1484232978f1d2401dc2c805af0b54168867a0cf834c0010828c810b02a818341029a40347a021000798a232ac6958d2688b00a2e224c443167615102a04c1801ed192c2f6073a8120⟩,
⟨1892,0x6f5f59207f03b01d00e2068030816008804101f00c005e014,10,0x2a78de51c2626605da8bb012fc64d4cab0c66⟩,
⟨5346,0x37ae1fc07e83e41c00c104001c40d006102c0140060020,7,0x5cac7c90ea813721e38c8f1935⟩,
⟨1892,0xdd5ea743f80f9070030414009f04e824411008703b01c40d006102c011008203e01800bc040014,23,0x6618cb511b8242c37046be0dc71b0c538881e876421a81d445d1874a31be69586330a88150260c064b1a40⟩,
⟨1892,0xd91ea741f20f207003041780a004f827412208804381d80e206102c011008203e01800bc040014,35,0x384c2a78ab91d4240f47b2983e2d3e5a70b658f8b0ec869487e88fdf34805b38cab167617461d28c6f9a5618cc61f43a89a4d1510683cd0d91030e8e2a04c180c96⟩,
⟨1892,0x1b2307c83c81820a804381c4060028,58,0x5dd902712fc5cb081e94c32d145e00bc78cf30ec8686c4331103129826443a8874a0e781d1cc6f995611683198b3b04790a2e07383ba889302a801dc2d505af0a320f20035004e15102a04c1801ed192c2f6073a812031446958d2687fa021617bcd1708b2040a3c84443000f⟩,
⟨288,0xd9183e41e40c1054021c0e2028,62,0xbaf97b404c04870885870415f85a7cbfa196e330c27c0cf399b3335e440ca7a106f34b015184e809de13d8284c3b203c800d40dd0085915329bc4350399004e0eea17bc0e707fa08f268b845902051cea04805441676150260c00f68f21110c145c44996ce0024021000798a234ac693464b0bd8⟩,
⟨493,0x6c8f4de0f907903601820870388180082029,49,0x9b81eb437e829f926d1f2e24b8ce01556345e6834d05169c23fe210843180752d1001bc1b088be1ec6203476614462f1e0a58d200f4a1e2c24480c90fdb347a0210c9a8fca11cc2344b3b081315023c7064b017c001e6320d2b1a4d⟩,
⟨517,0x3647ac908003e41e80f006c02e016e0a004c82580cc03801b80c005200a,9,0x1979341e48e4b6283612d380a587b18fdf⟩,
⟨1892,0xd91e6e81fa0f907903c01c20d806082dc132090043819809004101b80c0052021,17,0x1447101033ccd200205346a1f2c3e1941230fa5b38042000f11cc5cb84049151⟩,
⟨1983,0x1b23ce8099c2000f90790360182099048021c082021,10,0x3df87c4191c53683e507cd2d9c20248a89676⟩,
⟨1892,0x36479ba13383e41e40f00708360182099048021c0cc04802080c0052021,20,0x21464618860178f19e668d43df9a40010440d83b216ce0108003cd2688e6150259d8b970809⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1892,0x1b2307c83c81c20d8060824010e0710300104052021,56,0x18623aa081b1291252435ec957880c32c666147778cf32d705ac85800568348068ec7c585461fbe3f4ca6d14b3346a0c5414b07b30f8e1f1840280750ec81ea440496ce0108653c7e508e611a20680b3b081315023c7064b017c001e6320d2b1a4d345e68c80f6972e⟩,
⟨2182,0x334420908e044013809003e01800b204101800a4040005,16,0x1aae32a065782a706800ef41e000bf01200430374048f0dac68b4042190f⟩,
⟨2195,0x1b2310484001fa0f907903c01c20d805c02dc14009904b02400cc06002c812008203701800a4040005,17,0x1447283433ccd1a9a2e110c6900102941230fa40ec0421895315e6958d2688e6⟩,
⟨3788,0x4ce1590a004a00fa07102080a4040005,18,0x3b095605ec0e4c42d09710e941cf05d00c72010823980be08d1150259d8c859909⟩,
⟨2195,0xd9188241fa0f907903c01c20d8060826412008703301800b204802080c0052020,10,0x449942322a25b380078a812cec3c7064b172e⟩,
⟨5346,0xd646a6f2ec11007083441920900180080010005,6,0x490d7b05585db86fd048f⟩,
⟨2195,0x1b2307c83c81c20d8060824010e0710300164082029,55,0x16e805f94ad19723c108fd94e233806834b430cf334765a20d2000aa346a3e2c7ef848f345c0c5414b05ee0bde01d444990361d9864242e9101001086254c5798df1f94239846881a02cec204c540817c319068bcd1901ed2e5c04b03b20f1c192c003cd2b1a4d⟩,
⟨3788,0xd91e6881380900388104052005,13,0x90e0a8c039c08606e8091e1b58d1698c834ac6934473017c⟩,
⟨517,0x1b2313384001fa0f907903841b00b8050026412c0900388104052005,22,0xa23941a19e668d4d170ecc34800814a09187d01083f2847308d1034059d84098a8102f86320d2b1a4d⟩,
⟨517,0x364626707c83c81c20d806082641200870388104052020,27,0xd8491c82f632f221688bf874a2d082e806390744206c0814a1191512d9c6320c6f9a56349a23980be000f11a22a04b3b172e⟩,
⟨6744,0x1bd7d3767441c20c10508260120071034810406e0300100060010005,15,0xd42548df50b741c242df94ad29a66254c6f85ef091e17b8d179a32⟩,
⟨517,0xd9183e41e40e106c03041200870388180082029,52,0x206c31784e200aa1d503b4c7821a5833d85388d070cf32d1069007c58fdf1faa3f4cd1d848f062a0a5862701b30bdc01d4102889302581d90b670084312a6288c57994f1f94239846881a0001e6320d2b1a4d150259d878e0c96345e68c80f6972e⟩,
⟨1892,0x1b2313383e41e40e106c03041320910438104060029,29,0xba00a7640d842c006f1fd450dc406831528b82c047c59a0f21ea48dc9979151266e42ecc641a56349a23980be000f150259d8b971350⟩,
⟨2195,0xd9181c407803801800a4032005,8,0xa8c01f0085808431906958d26817c⟩,
⟨2500,0xd91eb1f3740fd07c83c81c20d806483041300910438180082021,21,0x7d0221c5318bec1a0e1e083b4c78119ea33105a209bf0fff2f1e4040b6716761e383258b971350⟩,
⟨2500,0x1b2307e83e41e40e106c030410e0710300104052021,55,0x1f4054994da2d083a48d0b9a1029f8384cd059a0a26dc0720b940b8510b05a7046108341e963d8c4898fdf348033cc4e21a3f347668d4d1705ef11261ea47e508e6034059d84098a8102f8003cc641a56349a68c80f6972e26a01d901028f1c192c2344c3e9700⟩,
⟨6744,0xd64e9bb3a212804c01c40cc03a01c00dc060029,6,0x421092f106822f84898fca⟩,
⟨2459,0xd9183f41f20f207083601820870388180082029,48,0xb784438a6317d8341c3c107698f0233d46620b44137e1ffe5e3c6799a4034b068fcd1d9a35345c17bc39e012c13884040b6718df11cc0680b3b0813150205f000798c834ac68c80f6972e133669349a80764040a3c7064b08d1⟩,
⟨517,0x6c8c1f20f207083601820870388180082029,45,0x17d823fc3c0891619ec33806838d068ed32d104df822c178f19e668d4d1705ef3480224c0410ba0206c266c3b213500a2e0814b9716ce01083f2847308d10340003cc641a56349a2a04b3b0f1c192c68bcd1901ed⟩,
⟨1892,0x1b23cd104001f20d806082dc1320900388104052005,13,0x16991f16683c073940d281c123c7661a2d2d9c6320d2b1a4d⟩,
⟨1892,0x1b2308003e41e40d806082641200870388180082029,32,0x1eca452cd290c8a278a3f4491b91411d784300bc79a3f19e668ecd1a9a2e0ec806804098a8102f8003cc641a56349a690078c020522a259d878e0c96⟩,
⟨2459,0x1b2304001fc0fa07103480f8078029,10,0x7bb0b9917743f547e9890e329e6558d2b1a4d⟩,
⟨2500,0x1b2313384041f20c10388104052005,25,0xf420210151842c006f101a0c544cd903d0f561ea481b17350ed45cd08208c9611cc23444098a8102f86320d2b1a4d⟩,
⟨1892,0x6c8c1f20f206c03041200870388180082029,23,0x68ecd1f9a351d7868b814b05ef00ea1d900420fca11cc234454089c41e3832580079a2f346407b431b8205⟩,
⟨3788,0xd91ea702000f907903801b00c105b8264122087024010406e030,20,0xf8468d43a20cf32e505e3c5809684341e48dc87a932f22a24cdc85d933131be6958d268c96⟩,
⟨493,0x36460f907903601820870388180082029,60,0x1eb426e06fd053f1f2e49b449791f523fe21087b299c007be01bc035083434a46834d050f42052c24387e896991d781160bc79a3f19e668ecd1a9a2e0bde3b3028b8764348018dc78c0205345e68c80f68084326a3f2847308d1034059d84098a8102f86320d2b1a4d13883c7064b000f⟩,
⟨517,0x36460f906c82641200710300104052005,18,0x2479a2d01ce68b84871a351d7833ccd1f9a4019ea3c60a21145603406320d2b1a4d⟩,
⟨1892,0x1b23d3683c01900a804c024009004101b80c0052005,9,0x2961fbe01d4d201a2f19e606f004208e6⟩,
⟨517,0x6c8c1f20d905402400e206002080dc052005,20,0xea0a58d178ebc305e5e083b21a3f3476313810280841f94239846881a031906958d268e75⟩,
⟨2437,0x375610007c8364182099048821c0e20600240104060018,13,0x7c2130a68d46799a3f348033d478c144228ac59d878e0c96⟩,
⟨3788,0x37af9d107c83841b2098038819809003801b80c0052005,15,0x7205118b681c3a69607a59a4019e60e18bc117f32fca0210c641a35⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨493,0xd9183e41e40c1054021c0e2060,70,0x81e8c732d142718bea0f973414554c7ad168c30fa14fc81b092f23fe5a70412084210c63d94bbe177a2f1e0f7c7b0007700de01a841a1a5219e63d0814b090e1fa2690075e0f181e2c3b30d1f9a3b346a68b82f78985040a050c73a81ed1388204cb3b0a811e385b380421935192c3f28473017c11a206800900bd8001e6320d2b1a4d⟩,
⟨517,0x1b23ce803841200710330184082036014809c040005,21,0x23f087a25305b400a21126123c6f205ef345a06c8d17001201086254c511a56349a23984688f21⟩,
⟨2437,0x6f5f4dd9d1cbb02400e607103080e00600270120080010005,11,0x2da02a3092f0122025821e82ac014414302479895⟩,
⟨517,0xd9183e41c20d806082400e206102080d8052005,42,0x81e8a6b176e16c05cf0e66057c224c021010b0bdc2614cd49a0f2d3229f010298a232ac31980c7076a0f6c325843181841f1624487ea0fd5121c0c0403a8f21345e3ce40be08d131906958d2688e6⟩,
⟨1892,0x1b23d64674049410007c83c81e00e106c02e015009804802000f407603a018409004101b80c0052005,40,0x2a065318a7114eb2d7c40d83b21a3b1574317801b048f1bc839987318177345a06c80ea8237345c6254c5118af329e06107c5830100ea05f0c6408e61e701cf03db1a2f1e72637cd2b1a4d⟩,
⟨517,0x1b2307c83c81c20d806082a01200710308104052005,35,0x224c4a605ee125e26143b202f80e780814b6718df1f94068063301840ed41ed864b091212263f4c7ea0fd5121c0c0403a8f21345e3ce40be08d131906958d2688e6⟩,
⟨1892,0x6f5f4dd9a404801cc0e206101c00c004e0240100060010005,5,0x985345c17b82f78f21⟩,
⟨517,0x6c8c1f20f206082a01200710308104052005,23,0x81473a9830008404ac3b2090e12240c040c200750f6c6288c641a56349a3258473017c11a23c84d178f39⟩,
⟨1892,0x1b23ce803e41e40e106c03041220710308104052005,51,0x19304981a6605f24db44e016e91f245cb0b7a1a173416682881e94c62e4e2edc81b06d6173c2e80374094c174c2da07c58fd51fa83a24449837500f80d086f20e660bde06c83fd1a2e01086288c64193532ac6958d2688e602f823447908c66⟩,
⟨2437,0x3647a6d07c83c81c20d806082dc13e09d048821c1000710280120060021,13,0xfdf34803f446799a522f1e270c3f0080022a65cb89a810d4⟩,
⟨6754,0xd91e9bb3a209804001c80e205002080dc052005,22,0x497853f10843d681ef806f00d426e441a0f42052c243804219351f942398468881302f86320d2b1a4d⟩,
⟨2437,0x1b2307c83c81c20d8060824410e0710308104052021,52,0x33165a8cc3e92dd19e616c081b14dd29d669002c00c5e15743f7c5160fd51fa83f4cd310a7c130a435038485ef0fc81f8c3ef07b90f56183438796ce31aa653c4730f2118cc5cb89a809a1347e68ecd1a876411a2068000798c834ac6934d178f39⟩,
⟨6760,0x36a1b2307e83e41c20dc06c030416e08003881a00a0030,9,0x1a172e56682c7c909c3137264d4d2b1a4d⟩,
⟨6743,0x36a1b23d4e83f41f20e106c030416e091044021c0e20680308110082030010006002800c,31,0x48109e192b32fb616e8bdd17bc21ae0efc6e09a611bce371c6f21a682a06695cb43088e001e62bcd2b0c662e5c4d401da0f21349a68bc79c9a40⟩,
⟨6743,0x36a1b23d4ee9bb3a20f907083601820b7048822010e071034018408804101c00c004e024010006002800c,29,0x169f29f840f49b70b6e170a61404978f5110a02f1c1ed0b911d3e2e803a8903634ae6900ca79a5618cc5cb89a803b41e426934d178f39⟩,
⟨6743,0x36460f907903841b00c1048821c0e4071030810406c029,48,0x14ce455cb34922c26dc323cce019a926946834d0796992f1e33ccd2b886300ee01bc035036110680c04d29007c121c3f44b67008411cc05f0790972e26a0261453e09a1347e68ecd1a88d103406320d2b1a4d345e3ce43b2000f⟩,
⟨6743,0x1b2307c83c81c20d8060824410e071030810406c029,36,0x14ce47388ab966924584db864799c033524d28d069a0f2d3242f4bc78cf334803f7cd2b8a7c2d9c5cb89a809a1347e68ecd1a876411a2068000798c834ac6934d178f39⟩,
⟨6753,0x6c8f4dd9d104c01c80e204101d00dc052005,17,0x92f10840f7c03508341e840a5848700841f942398468881302f86320d2b1a4d⟩,
⟨6760,0xdd5eb235379bacd189982000f907903a01c20d806802e014009803981c408203701680a4040005,20,0x2a065af8a7587092976044081e871e1af6151839b074934b82530c6f9a5611cc05f04689a2f⟩,
⟨6762,0x34dd9d109b02d80e604101d00dc058029,5,0x842107024bc49d08e6⟩,
⟨1892,0xd9183e41e40e106c03041220870388184082029,39,0x17bc4499a68129869a8d30937e2f1e33ccd201a580e782c084099a57130a2684d1f9a3b346a1d90b6718d531be23980be08d10340003cc641a56349a3c846331a2f1e723ce0b971350⟩,
⟨2019,0x6f5f59224a07082000e206102c0154088030014809c042014,9,0xf5a1e96153c4dc879d0fc61f78c9a8913⟩,
⟨2437,0xda86c8f53b9ba12504001fc0fd07083781b80db05e01c40ce06102080a404e024010006002800c,32,0x28ce68582db97942de01c9881383bf1af82ed47558de71bd236187a8886010c220547aa18af32ac69584730f21207a37044d99a4d1226690063308d1⟩,
⟨545,0x36a1b23d4e83f81f20e106f03701b60c1048821c0e206102c0104052027,44,0x32de4858d0d85ba1af808840b382141c563d2c4c290d71b8226cc7909a2f1e725cb89a8007c1fbe02101b0806a2e0040d82a907e300ee0c04489817c31902398087800f1c263a48d200c6611a23258d2b1a4d⟩,
⟨545,0x6c8c1f20f207083041220870388184082029,38,0x766081314f85a2411090360aa401dcd29083406023f4408789131fbe384cd200e9219e633dcd1a8cf403645e087990f311cea1d90c5108e602f823440d0000f31906958d268f21⟩,
⟨1892,0xdebe7404ce0710308104052005,5,0x12c0bde1fe8d170f21⟩,
⟨2016,0xd91e9b42000f907903801b00c1048821c0e20660308120082021,26,0xb94169c17303d8cd200cf32f1e1f80d0791532206435038485ef0f721ea4306870f349a3c846331a2f1e7259d8c180c96⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2019,0x1b23ce884001f20f206c02dc13008704001c80e204101d00dc052020,33,0x10a71af8670010a9a0d17465a643a511ff2f1e21687b28192347a0d844069a521e84698414b090e1fa20210c6f8fca11cc2344409817c001e6320d2b1a4d⟩,
⟨2437,0x34dd9d10a004a016e08002080e806e0300148090040008,7,0x25303a5092f10b40be017b08e6⟩,
⟨2016,0x6c8c1f20f206c03041220870388184082029,53,0x43a0e121074881897a108416e84978b9e0dd025302a3006f130a370089b19c0341a683cb4c978f19e669007ef8fdb0fc617bc09607480fc0637c47308d103403c846331a2f1e7259d84e20813150205f0c641a3b346a1d90c180221192c6958d26800f⟩,
⟨2019,0xd91e9bb3a20f2060828012c091047021c0e4071030810406e029,31,0x97c66a936e10c63d946e38dfa170a0d844069a5234c4698414b090e1fa200480420fca11cc23440d00f2118cc204c0be000f31906958d269a35⟩,
⟨305,0x6c8c1f20f2060824410e0710308104052021,50,0x63394c327324e68cc09987221e16dcbc00cf30ad069002a30fdf0fc6454c88190d429661c2409887b90f521b84387880911cc05f00d018c8345e3ce44e21a3b346a1d902f781431cea1f80b3b08d1001e2a04c180221192c6958d268f21⟩,
⟨2019,0x1b23ce883e41e40d906082dc122072038818408203a01b80a4040005,27,0x40d8d2d082419f00648d1e80771e84698414b090e01083f2847301a01e423198d178f39102605f0c6401431cea2344d2b1a4d⟩,
⟨288,0x6c8c1f20f206082a010e071,50,0x4bf0bba207a5a2873f9036125e3f5c5cf0ba012985df0bbd178f0a8c33cc0379a40130a3f7c7ed8e890fc61d2009887e0347e68ecd1a87642cec2a04c180221040a31980f681a011a205f04730120001e6320c6f995634ac693464b0bd8⟩,
⟨305,0x674046222110e878023811008003c81e20e8070836018c0c105c02981320900438180082008,33,0x129b1602578ca7a0a13255a0ab0bd30dfa1e083aa01de80900dd0123c36a1a2d0f8668b80078a812cec3c7064b1963336850348b199790ad04f1c9ca9423⟩,
⟨493,0xd9184001f20f207403841b00c105b827c132087,12,0x22fc53a086994da2d9c662cd079699217448dca119151⟩,
⟨517,0xdb03fc1f20c105b82c814c096,4,0x27b45a7cb4216ce⟩,
⟨545,0x1b2312503f41f20f207883941b00c105b8280132087,20,0x2bc645f8b03181534206828d0b9a0b040a4f149ca96ce218448dc8a899a9341e5a64c2e9731⟩,
⟨545,0xd9189281fa0f907903c41b00c105b8280132087,23,0x5820b6e95e32cf6452cc1f022134206828d0b9a0b040a4f149ca96ce218448dc8a899a9341e5a64c2e9731⟩,
⟨2016,0x7e41f20f607883941c20c105802b4138090,9,0x12ad2f4c4a8caf816ce2e62682ccb19a0f⟩,
⟨2019,0xd9183e41e40e106c0304150099048021c0c0028,74,0x782929b1d6010245da8a2700383e5c08401f1030455547a887e01602578ca7a0a1318f82e803a2103604422a7481e82050f9607b4d290cf4347c22c809893c7278a15a086210c206c246188b1940d272a48dca1191512d9c003cc4a98af31be6558d2b1a4d11602a205409a0a341665e4cd499b4341e67b0d0716992cec3c7064b0bd830ba5cc47dd0120⟩,
⟨2465,0x66e84622240fd03e41e20e106c03041300900438180082021,26,0xc07820521b65194a39966910024c50b2895f42c2a20308a994da29661f1c3e307b310125cc4d1796761e383258cd499b4⟩,
⟨2500,0x1ac7cd10780238100070836014009c04c02400c004101c00c0040005,12,0x1e083aa06fd03bd01201ba03aa06d6091e68b408585ef⟩,
⟨6743,0x6b1f3a01f908e04602000f207883841b00c105c02601200870300104060020,30,0xa7311af2fb051cc94c9651255e53d077894b313883b788a994da03aa072cd17000f2cec2a205408f1c192c662ccc299633368683ccf61a0e⟩,
⟨5921,0x1b23d6483f41f20f207883841b00c105b828013e087,21,0x14e6235e5c84a44184d2df860f88a596692ca253f88a994da3316683cd0b9a0b2d326174b989700⟩,
⟨6744,0xd4ee6e83c011c08c04402000fd07883841b00a004f0260120060024810406e030010007c028005,11,0x3c10bd300aa1af802b03b4048f06de0210d178a88⟩,
⟨5921,0x6c8f4df9bacd183f41f20f207883841b00c105002601200870300104060014,42,0x9ed16692cf65a5086110be2db65f608fd08961e043bf8769977519e8696038497212d9c003cc4a98a2315e6958d268a81335267b0d0709a134206828d061a0f2d3259d878e0c9630ba5cc4d201a3d⟩,
⟨6746,0x4ce1f907f83f01ec0e1060828013e087,11,0x52788d794df29d6662cd079a1034386828b421676⟩,
⟨6760,0x6a773741e008c04402000ff07883841b00a004f026012006002480e006e030010007c028005,10,0x78297be2f4c37046be00c50ed0123c1b78084⟩,
⟨5921,0x3647ac7d37e6e81f20f207883841b00c105002701300900438180082030,38,0x7800ed32eea33d0d34070934b45a7c3a2172113880440b67000f312a6288c5798df34ac6934d178a88150267b0d0709a134206828d061a0f2d3259d878e0c9630ba5cc4d201a3d⟩,
⟨6760,0x36462210f007001fa0f907883841b00c105b828013a060,14,0xa7a16832cb26050b7a17261e103c10a63187d2d9c5cc4d0b94b3⟩,
⟨5921,0x1b23d63e9bf3740f907903c41c20d806082801300900438180082030,38,0xb83965a2fc03c0094c92af29e25a7cb42074434d03bc4a59972131be6958d268a8134166614cb199b4343867b0d0709a134206828d061a0f2d3259d878e0c9630ba5cc4d201a3d⟩,
⟨6763,0x7f01fa0f9078838419a0c1,3,0x5cacbd717b3⟩,
⟨6764,0x1bd7cdd02781300900268124070037018008002800a,4,0xed00dbcc4a98a2⟩,
⟨6765,0x6c8f4df9ba10e87f03e01e00e407101fa0f907903c41c20d806082c013c098048021c0c003801b80c0040014,27,0x5334bf397e31e225d20c10184d2c6459248fd11f223f65dd467a1a6c1af869acc3e8084001e6958d26973130ba678cd1e9a3e⟩,
⟨6766,0x36461f008003fc1e40f1074038419a0b0,5,0x17b1308e5914b1e17a6⟩,
⟨6765,0xd9183e41e40e106c03041500900438180060028,59,0x57a4ba996452be447ecbba8cf434d835f0d37074434da0440a5694d3190e5c84d1e88b234ae5b38042000f314462bcc6f9a56349a68bcd1f9a3b11682a2054099b633ea685cd0599c034026834cf61a0e13421f8cd081a0a3418683cb4c96761e383258c2e973111603ee80900bd8⟩,
⟨6767,0x12508843f41c007e83e41e20e106082dc1600a0,10,0xb0416dd2bc659eca7894f42d9c5cc4d0b9700⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨6768,0x1bd7d64e7473740a804f0270130090026812408203c01b80c4040005,18,0x38481250dac16e804488311446024805384e8091e0dbc04218a2315e2a200881a2f⟩,
⟨6769,0x1b23d37e6e81fa0f907883a01c20d806082a01300900438180082031,49,0xeb01d583c447cb903d3040409cb2316452c9247e8bba8cf434e035f0d201a3e347a6558d009a0d33d868384d09a0c13bc27b8d359a1703ae6958d26800f15102a04a6994ad34de284cd081a0a3368683cd0596992e6259d878e0c96⟩,
⟨6769,0xd9183f41f20f107403841b00c105402601200870300104062028,21,0x8b234e2075cd37800f34ac69344580a881502682ccda1a0f34206828b4c96761e383258b988a13⟩,
⟨6770,0x24a11207002000f907403601820b7058028013e087,5,0x16e229e846cca6d16ce⟩,
⟨6768,0x3647a9dcdd08743e010007903c41d00e10540278138098048012408203c01b80c4040005,21,0x183e2f6258a4b228b852f4c13a06be048f34e00dbc0420a88142669000ea98a234ac69340881a2f⟩,
⟨6771,0x1b23d37e6e843a1f00f0077039010007e03e41e40f107083601700a80500278138098048021c0c004101e00dc062020,14,0xba694a42c8a3c1078111fb1da65dd467a1a70001e61745099a3d⟩,
⟨3470,0x1ac90be02000fe07d02680f002a005,5,0xd8e171c384c0878565⟩,
⟨6772,0x37579ba07e02a013c09804802000fe04d02481040780370188080028005,16,0x1b2831785cd083116fc029c274048f06de0210ca78a88206c0754c511a56⟩,
⟨3470,0xd91e9bf3740fc07c83c81c20d806082a0140098048021c0c0031,52,0x2e9057c48fd8ed32eea33d0d3a0d8e207a578c6be14f129e83bc4a599a7334e45b38007994f34ac2a04cda19b633be682cce01a01341a67b0d0709a134206828d061a0f2d3259d878e0c9630ba5cc47dd0120142627784f70bd8206c6934d201a3d⟩,
⟨3470,0x6c8f4df9ba07e03e41e40e106c0304150098048021c0c0031,53,0x46709d01b9c29f903d1ebc0608c238f511f245d4cb23164523f65dd467a1a70022052b4a6981d71b1c6948d201a3e347a003cd2b1a2f15102a04ce01a01341a2684d081a0a3418683cb4c96761e383258c2e97311f74048050989de13dc2f6081b1a4d⟩,
⟨2019,0x6c8c1f20f207083601820a8048021c0c0028,28,0x34e407540e588b21b1c69c45099a6d0fc666d0d061a0f2d32003cc511a56349a5cc4c2e8fba024022c0b3b0a8815023c7064b0bd8⟩,
⟨6765,0x33a39ba0e004a02000fd07883841b60c806082dc140098048021c082021,12,0x2dce52a4cc50c8d235a2030a3a14da0f8e1f18d179700⟩,
⟨6765,0xd4ee6e825011808803f41f20f107403841b80db0640304140098048021c0c00580248104060008,32,0x2cc4323457f8b011e0e2be0b4619ec34186868d0c1a1634d65e986be07680bdc0a48d36967c2e0061f4042000f2e6268bc54096761e383258d170c4d⟩,
⟨6768,0x337410007083701b60d006082801300900438180082021,12,0x331667b48d68f0728e853a03e387c6345e59d878e0c96⟩,
⟨565,0xdd5e9bf3740f907883a01c20d906082801200870300104060008,51,0x5194a3d16e82cd23234cf694f11e0e5a80a5998132d3e5a102dd0744052469c037881fb1c5c08d481b1a6d2d9c0210c4a98c831be5cc4d178a812cec3c7064b1a2e189a6288d2b145603fc3874d201a3d2fe65f9473a8cf42f043afc808000f⟩,
⟨79,0x6c8f4df9ba07c83c41d00e106c83041200870300104060008,42,0xb1610361ea205847aa0d7c0b74013cd360292295a534c6448c87101208d404218a234ac6934b989a2f15102a0478e0c961cea515867a178234a468f87490ebf2020043c70e9a40347a5fccbf2800f⟩,
⟨79,0x36460f907903841820a8048021c0c0028,63,0x52b4783811a33d81c24d0117bc1da458e46e08d7c0a0214006fd03331e94072051184e8091e17b814907a413bc2780509804f03fc07c070e8345348033d075f9a3d116468b862694562f045fccbf28e750fc64040042000f314463bcd2b1a4d2e6261747dd0120345e22c0b3b0a8815023c7064b0bd8⟩,
⟨565,0x1b23d3767404ce0f907903601820a80500264120087,39,0xf14d3909d314261d141028090278a15a086106d4281a4e5411092392d9c003cc579a56349a3258540848f345a68b8d061979335266d0d07969930ba4544b3b07bf2e623ee80900bd8⟩,
⟨2019,0xda86c8f4dc0fd07c83c81b80d806082f81780b7054025810e03a01800a003a011,23,0x68dc5b2886e2cd212b00c1114b2c103e487a8983e2e565bdc0079a56349a685cd05969930ba5cc47dd0120⟩,
⟨1983,0x36460f907903601820a8048021c0c0028,64,0x82610e86e008662c7205906bd8dfb1d46030837890360fc626184e984a90e3c0f00048010c1d501c2c2dd81e2282632246450c87046a1efc8a89a010bde683431b9699001e62bcc5a98df34ac6934b98985d1f74048054096761e3832585ec0f1834a43f4475e1a3f347622d02479a2d345c22c878b004f⟩,
⟨2019,0x1fa0f907883a01b60c105f02dc14009f04e825010e021,11,0x59408dd9984330020309cd167c29865cc4a3a14b3⟩,
⟨6765,0x69b81e20db06082f816e0b1054028013e09d04a024010e028,10,0x8d799862cc459a498488ad2be85854a3a14b3⟩,
⟨6769,0xd3704001e20e006d83041700b705402801320900438104050021,16,0x27346604c0819b028ba2030d3693be296651d0a6f07cc0f9a3258d1708b2⟩,
⟨6771,0x7e83e41e20e806d83341820be05b828013e087,12,0x23765944d0b1a1b29e85cacb3e17b32f585c00b671731⟩,
⟨6772,0x1a6e07f83c41b60c105b82c41500a004f821c082028,5,0x8ad236857d0b0a8c8e⟩,
⟨3504,0x1ac8d4de5d822010007f83c41d00db06682c013e0900180080018008,9,0xdb02f2811346fd0dc0053e0ab0153048f⟩,
⟨3504,0x1babd6469b84ce0f907883a01c00db06683041500a004f826412008702080c0050008,25,0x6d6297402401fb8db034e81d10d3994de001e6254c6f9a56192c68ec45a0a81091e68b4d1708b234e259d8b9896ce⟩,
⟨6773,0x4ce0fd07c83c41d00db06803341940c10500240098041,27,0x5180a3d16e725582bfcb2895f4191e35b4b460af833966830cb19a1934306858d0d972b2cf85eccbd6170030fa5cc45409676⟩,
⟨3504,0xdd5eb234dc26707c83c41d00e006d83041500a004c824010e04902080c0050008,42,0x39d9180341866a4cbc9a1e34425c1cbe097bd2d3e5a1039f8ba00e8840d8d3a97942f423700062870b1b6035ec3b4000f312a637cd2b0c96347622d05440a81091e68b4d1708b234e259d8b9896ce⟩,
⟨6774,0x24a07e83e41e20e8070036c1820b7058028013e087,11,0x46bcc081498330c59f0cd794f429bc5b38b989700⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨6774,0x1bd7d37099c4940fd07c83c41d00e006d83041740b0054028013208701d80a0040011,24,0x25824e884569a5e341e2bf8b0b8af829e859f0a6193be0dac12a43859a762e0061f4b671731150259d8d1708b2⟩,
⟨6775,0x12507042000f907a03c81e20ec074039819a0be05d02dc1600a004f827012c087,13,0x16102c985a7886c963a3402683096b99f9336866c8cd899af⟩,
⟨6775,0x1b23d6469b84ce0f9079030417c0ba05802a014009f04e025810e07d039016009203c01900a0022008,44,0x66637e865c96452a50680c96c10d9115a57ecaa014f434ee5ec4c280f721ea23d086bd81080184043036b16ce001e62bcc779a56349a3258b98985d1f740480d1d88b42cec2a205408bd8345c22c8d290fd1⟩,
⟨6775,0x1b23d6469b84ce0f907903801b60c105d02c01500a004f826410e07d039016009203c01900a0022008,19,0x4e68cc0981033605174a7a1474277c52ccd3b94de2d9c32585ec17311f7404808a89676⟩,
⟨6776,0xd9182000fa07a039016009a04901e0044010005,11,0x2e646cc0f5e1e840ccc28001ef31de653cd2b1a4d⟩,
⟨6776,0x1b23d6469b84ce24a07c83c41d00c105f82e81600a8050027412808003e81c80b004901f00f00760320140044010005,28,0x33662be0aa39a0c253e6610cc199822c004b009cc8d7b34f01aec3390b7e115a40f4b0b968434ac6934b989a3b11682a04b3b14b3⟩,
⟨3504,0xd91eb234dc26707c83c81c00db06c83041500a0048021c0e4028,60,0x1f2e59305dd8b7e2a6640f49cf0aff2d3e602c7f609f0340266d0cd919b029e869e09df14b30dac12a43859a77206c69d851509d313dc27784f009f1142636c0d3896ce32ac3258b98985d1f740480540967619e622d00371442189a39d45ec18a234ac69340079a40091e68b4d1708b2⟩,
⟨79,0x1b2307c83c81820a8048021c0c0028,68,0x1ada3e4895619c907ac05f44ac996333fe2198b1d16392f2810b46fd0dc01af60a7c15200c50ed0274c25480900dd03aa038585bb03c4504ca070c87101236c00370cf328843b8c3330c4d1cea1efc2479a2d345c69004590ebc1e303c58027800f312a6288c579a56349a5cc4c2e8fba024068fcd1d88b415023c7064b0bd8⟩,
⟨1983,0x4001f20f207403841a00b70500264122060,5,0xf02283e50c49979456⟩,
⟨6769,0x6c8c1f20f107403841b00c105b824410e060,24,0x29664afca7a12ce2bc63c10b229116219667b0d0099b432c665bcd071a0d3416683cb4c96ce2e624dd09c51350⟩,
⟨6774,0x67441fa0f907883b41d00dc06082f016e0a80500244050021,8,0x115859ec9a4080c2c1059f0b989374⟩,
⟨6774,0xdd5ea744ce0f907883a01c20dc06082a013c098048821c0b00550248104050021,26,0x9e590c629fa4acc8830d7c1b1407ec717103634ec4d1040587d0192c5cc4458167626e84e289a801ce001e2a04c511a56⟩,
⟨6775,0x4ce0fd07c83c41d00e106e0304122087,18,0xd0b92c6341668288658af829e84d20a7e967c2e0061f4b671731150259d89ba1350⟩,
⟨5792,0x6b241fe0f907883841b60c105e02dc1600a0,6,0xa7896a030265a7cb4216ce⟩,
⟨510,0x6eaf4de0f907883a01c20d906082a01300910438180082028,41,0x13cb218c53f495991061af852cc6c505ba03f60584717103634ee04d0d3b0eca03fc3874d200cf41d7e68f4808000f31446958b989a2f11602a04b3b0f1c192c4dd09c513501cea5f94bf99782⟩,
⟨6774,0x43a0f907903841b20c105b827c122087,3,0x443cc001986⟩,
⟨510,0x1b2307c83c81c20c1054021c0c0028,33,0x77510184874cd7996a34ec536886a01ce345c22c80ff0e7534e21efc9a8138a001e6288d2b1a4d2e626174b3b0a8815023c7064b0bd826e8013c7dd0120⟩,
⟨6775,0x1b23cd104001f20e8070036016e0a0048821c0c0041,5,0x132f0bde683c31b9699⟩,
⟨6776,0x1a6e12503f81fa0f907883a01820bf05b82a006e028,11,0x5b74d0b9a1034166828b04168c115a2c04b0b967b⟩,
⟨6776,0x1a6e12503f41f20f1074036c1820b70540280132096048822006e028,13,0x18152d34685cd0619b0336248d899c1a782d145c00b989374⟩,
⟨6777,0x3757a6e07e030417e0b7054015c082037014008003e01d,17,0x43e082021984ac872c0db222b43a2903d2c2e5a10b3d98b534ac1c7881b0598⟩,
⟨6778,0x1b50d91889443a10007c83c81e20b805b828013209604401f40b005702080f803e016,19,0x33387b2858d176a1cb063e169c1fd840f4b65969e279648bcd06197632ac6958d26985d⟩,
⟨6776,0x1b2307c83c81820a804c821c0c0028,52,0x267041d0cd8996032d869e891b1a790b3037ec0b0903634f01c7874906d60e163b8c3e110e921dc454485d96ce001e4dd0d290fd11d7868fcd1d88b41cea69dc23c9a56349a2a0428b9a2e11643c580ff004f2cec3c7064b185d2e623ee80900bd8⟩,
⟨6777,0x1fa0f907903c41d00e006d03641820be05b82c0140098,13,0x16af27fe5f90bbf9a0c33b459f0cd894f42e0061f4b671731⟩,
⟨6779,0x6eaf4db9a207c83c81e20e006d03641820a004f826012208703e8180082021,45,0xe8a176e40f4b4f0e772fd638dc9ff85af2fe43ac00a88113221633cccc3178033ba66bc400110310181f483d587bd001e6288cab1a562e6268fcd1d8a8815024dd0d200f181cea17bc86a14de22a659d878e0c96⟩,
⟨6779,0x3757a6dcd103e41e40f107403801b40d9060828013e098048821c0c0041,33,0xe0b02f45df0bbd05a50b2833cc28c8374026869ec5d0103634f20210c511a56347e68ecb3b0a8815023c709ba0f1a34803c6073a810b0bde003ca6f0c96⟩,
⟨79,0xd9183e41e40c1054021c0c0028,37,0x121e217a4ffccb699da3312662088797f52fce69ec86a01ce34f039d4d3b8479345c22c878b01fe0a2e013cb3b0a811e38003cc511a56349a32585ec173130ba3ee809008b4⟩,
⟨510,0x6b2734423106c02e01400990480184082005,5,0xc10dd0123c36a1a2d⟩,
⟨6776,0x3757a9dcd207f01fc0f9078838418209c048020009204101c00dc060020,12,0xed035f036a9a6b0dd01d103a5189531be695854e903d⟩,
⟨6779,0x6f5f34809c048018409a0490208090028005,5,0x48f0daa029c0b318af⟩,
⟨6776,0x3647a6f07c83c81c20da06082d81500a004c824010e028,58,0x5d482071f2e370481b163c2c7269ac6be1a7b142669e054e8b4a10ea68b80ff0c6a207a4f6486210c20f6e4f1c9e28568211045480c19a18340050349ca94202fb65ac0b5a14582d9c003ccab1a56349a32585ec1a2f1160013ca2b118e2e62617467a14451f740480d201a3d⟩,
⟨6776,0x1b23d3783e41e40e106082d81500a004c824010e028,37,0x1a7b030435f07a89a6b302a3fe8a09187d021e08a87098d172fea3a48d3c1a52348033d0a229a3e347a4040b67000f34ac69345ec1a2f1160013ca2b118e2e6261747dd0120⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6780,0x1b23d4de6881fa0f907883841820990308104022005,14,0x6006e834d61b587fd141230fa4040b6718af34ac6934b989456⟩,
⟨6776,0xd9183e41e40e106082d81500a004c824010e028,43,0x2db04e9872f0e3c40f47f609810e165b04bff940b32e8683c2f0940d174031a4118103634f8123cd169a2e10ec22c8d3c16ce001e637ccab1a56349a32585ec173130ba3ee80901a3b1168013c3331456⟩,
⟨6776,0x6c8c1f20f207083041500a004c824010e028,34,0x749020719e846404591694345c2940117197921806828d079036246e5a641109151160469e0a2b16ce001e62bcd2b1a4d192c2f60b98985d1f74048079c004f⟩,
⟨6781,0x6c8f4df9a20fe03f41f20f107083041300900308104040005,26,0x1f381f41f243d44049172b298a37902479a65189a05dcd1698a2315e63f0d2b1a4d2e626948d1f0d931af869acd201a3d⟩,
⟨6782,0xd37e7443e01c008c04402000fd07883a01c20c105c02a014009c04c02400c204d02080a0038005,16,0x9a40ab0bba806b0124141c67a048f02a81b5408e07b6345e22c0d201a3d⟩,
⟨6783,0x87433410007d83e41e80f207383681b00d406082f01740b0050026c0f401a,7,0x5374a7e10160cf05fe4bea1a10⟩,
⟨6781,0x1b23d3783f41f20f207883841b00c105402801300900308104050005,47,0x6978d3f9651290e1aec94a9299255c5820c1f10272e565314b9314c634fc68b8d3e81661af86804cda1963330a65fcd359a0d3414683c7fd17272e0061f480816ce312a6288c579a56349a3258b98985d0f6c68bc4581a3d⟩,
⟨209,0x1b23d37e7401f20f207083681b00c1050026012006102080c0040005,10,0x6900d1091e68b46f20c4d345c6288d2b1a4d⟩,
⟨209,0x3647a6fce803e41e40f107083681b00c1050026012008703e8184082020,34,0x81e98472ea62ea0b23164513c0284c06891fb2eea33d00aa064e1ccc17bc6269a2e001e6288d2b1a4d18d23a7cd0016b433806834b58985d2e626900d1e96ce⟩,
⟨210,0xdebe744150080022010407803801b80c005002000a0044010005,5,0x2d12e21cf03a518df⟩,
⟨210,0x3647a6fce8e6883e01c80e004001e40f107403841b00c105c02a0140098048021c0fa06102080e006e028,39,0x404c5bc087d2be469b8a7a04e81426034865c91fb2eea40f467a0ab800d6042c0aa064e1ccc123c2f78c4d046268b400798a234ac6934d130c960f6c68bc4580c6917403a7cd201a3d⟩,
⟨4115,0x6eaf4df9d1cd188c43900fc07883a01c20d806082c41500a004c024010e06102080e006e028,33,0x15419e8047085614731af846bc86081b729d6219438489710e3c1cf03a2074a2ca2323c509800f3144637cd2b07b6345e22c0d201a3d18d22e8081b198b⟩,
⟨6782,0x1b23d6487c039010007e03c81e20e807083601920b004382000b803c,10,0x81e9847172a5d4c7c916462c8a47ecbba9a4d⟩,
⟨209,0x3647a6f07c83c81c20da06c030416c0a8050024010e028,53,0x103d29ba2ae03848a180e36288c2740751178e53d0a59848f023817b8103815419e869f880980d2169421d406899c0341a6800b5896b42d705accb6718a234ac5cc4c2e87b6345e22c06348ba01d3e40d8d3e9a781f7404805ec000f349a013cd201a3d⟩,
⟨210,0x668823009804801840aa041,3,0x191c2f78c4d⟩,
⟨4115,0xdd5eb273460fc07c83c41d00e106d83601820b1054028010004101c00dc050020,21,0x14d1341c1c24c0996c20e3c22b03a2074a2be858546478a132d9c637cd2b173111602e8081b1a2e⟩,
⟨209,0x1b23d3783e41e40e106c030416c0a8050024010e028,53,0x4e808b02df83238745207a49b4110163e23fe6830cdf96a7340059148098b4a10ea68b80690f922eea30e061b8cf41c26081c74900d12d9c6288ca79a562e6261743db1a2f11606948d1f0c691d3e40d8d3e9a781f7404805ec000f349a013cd201a3d⟩,
⟨544,0x3647a6fcd103f01f20f207883841b40d806082dc1300900438184082020,39,0x59a453390c22ca2323c44b05b034fc5dd415f0cf400d6042c0aa062a091e17bcd1696ce001e6288d2b0c6917403a7c81b1a4d348068f45810f383352683cce01a01341a5a64c2e9731⟩,
⟨4115,0x1babd4e88c43fc1f007e03e41e20e807083681820b7058821c0c2041,34,0xbdc0dc12f8637447cb8eab1d143a107c90e7f172a5fc481e8f632d285a7cb4e0fec14b259a4b288c8f2d9c6558d2b173118d22e8074f903634802c0879c19a9⟩,
⟨544,0x3647a6fcdd03f01f20f207883841b40d806082dc140098048021c0c2041,41,0xba8178e40f4a7a14f129661cb408e020702a833d03849a7e34e4404c11016ce001e6288d2b0c960f6c68bc6348ba01d3e40d8d269a40347a6830cda1a0f34386828ce01a01341a5a64c2e9731⟩,
⟨209,0xd91e9bc1f20f207083601820a8050024010e028,47,0x51e808e14600a4259a465c9651191c323c8fd902734fc5dd461c010f19e8384c1038e9204406804ce01a0d3414683cb4c80d11d3e2e80634903634fa6900d1e800f34ac693464b0bd82e6261747dd0120345e22c00279a78⟩,
⟨544,0x6c8c4940fd07c83c81e20e106d03601820bc050027412c090,26,0x33c13d829101aecbea129525324ab8b04183e2e565314b931a0a34d65318b93997f330a658cb591a182d685cc4c2e96ce⟩,
⟨4115,0x34dc2310a004401e20c105882a012008002801040780380140080010005,13,0x866087e02445c2874a01440ab0b288a13091e68b4d1708b2⟩,
⟨6781,0x36479d007e030417e09804802000c205e02080ec06e005,21,0xf421764313c5bf103d0210537451181d532ac3134c511a560c54042c2f79a2e174040d8d268bc7⟩,
⟨4115,0x1b23d3703e41e40f107083681b00c105402801300900308104050005,51,0x3d085d90c59189e2df881e94f110ec69f44e98751178e53d08098ba0206c0880b5c16b22d9c6254c6f994f32ac3258b98985d046205dcc578e631ccc37907358c4d0b600af8035848f345a1ed8d1788b0021618a8c511a56349a17bcd1708b2⟩,
⟨6784,0x1a42cbb05002200f106082c412008002801040780380140080010005,8,0x10d210fc048874a01440ab0509848f⟩,
⟨6781,0x6c8f4dd9d008003f01f20f207403841b60d806803041600a8050026012006102080dc040005,20,0x13a61d14d3e96be28ba540ca3a14e803aa5b387330e6b189a53080bb9a2e315e6288d2b1a4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨209,0x6c8c1f20f207083601820a8050024010e028,62,0xba416002ea6578cb2291fb29e86804ce019b633686834d059a0f2d3221d8d3e9a80174040d8b8e97750c98530874917e7202601ac3150e6b1bc8123c2f78c4d02ee08c4d169a2e116468e806896ce001e6254c5118af31be6958d26973130ba3ee80901a3f347622d03db1a78009e2f60d1788b0⟩,
⟨209,0x36460f907903841820a8050024010e028,60,0x30905b2cbe19a1634bc3594bd99a6b081235f000e00a703043d807a503330a04123c0f8010f023817b870e98032e0061f41a28154348008a867a1a3d116468b862697821e625fccbf297c71cea0344d3c16ce0108003cc5118ef34ac693464b0bd82e6261747dd0120345e22c079c004f⟩,
⟨209,0x1b2307c83c81c20c1054024010e028,63,0x4eccb3713c52d285a7053396453416682852110c2340066a4b5888962d685acc2d808751d240af805600af00d6119c67a011f02a818a808e1a40347a1c244590177022008dca568f2a29a6508c79615131914321c40480d12d9c003cc5118af34ac693464b0bd82e6261747dd0120345e22c079c004f⟩,
⟨4115,0x4001f20f107403841700b00500264122087,11,0x6120cba16bc2ffe4648b231a0f340643c8a2b138a⟩,
⟨6776,0xd4ee69043a1fc08e03f41f20ef07403841b00c1058028013008d0308104030005,5,0x161d258c2238a7f1700⟩,
⟨6745,0x3647a6fcd203e41e40f107083681b00c1048821c0c2041,45,0x3ea1af837c8d37103d1a9e2e5474b82071d3e2e80634903634f03e4820496462c8a432cd0501541a8a6860d00196f2d626964b5a16b3001e6288c5798fc329e6958d26938a20264d409ba185d2e625b38d201a3d⟩,
⟨6776,0x6c8c1fa0f907883a01c20db06c03401820a0,8,0x2a066050cf61726341c6044b939731⟩,
⟨6745,0x1b23d37e6901f20f207883841b00c1048821c0c2041,25,0x1a022c8a4d307c90cf41716081c74f8ba0206c69e07098e9234b26900d1e800f329e6958d26973130ba4dd09c51350⟩,
⟨6781,0x36460f907903841b40d806082a010e028,50,0x90e044d06c21044169872f0e1621d881e94dc2cf65b8caed161d29e80f202049646222c432cd00196f2d685ae0b5918a2316a6958d26938a0ff4042c2f79a2e116469640279a2f11602f60809935026e80344c2e97311f740480b67000f⟩,
⟨6785,0xdebe9b833810007c83a01c20dc06c030417e0bc05d82c015009d04881f40c205a0140080032005,12,0x26945b0003d93cb10ec4e68b3d94862d9c021045a1350⟩,
⟨123,0xdd5e9b84620f907883a01c20db06c030415009104381f40c2028,34,0x3d887621a04d2086a88ad35024420a6106d629e80f041e40409219666d0cc2996f010862bcd2b08b40ff4042c2f79a2e1164404c9a813742e625b380078e92⟩,
⟨123,0x1b2307c83c81c20d806082a010e028,26,0xc1f18562d785ffcb231a0f340601ec81b1a7834fa6964b671a4d17b05cc4c2e9a2f1160013c9ba138a1f7404809a800d1⟩,
⟨6781,0x3647a6fcd204001e20e807083701ac0d406403041300910308160082005,26,0x6b292b326d616e86be01670a9038ac0f8010f1ea23874b16970002a86948d20022a19e868f8d1e98a234ac69349ba138a⟩,
⟨123,0xd9183e41e40e106082a010e028,57,0xd6525664dac6be05481c563d44b169a52206c3f4436b05211fbe048470983c834803a4803b806a19e633dc021010b02a818a82f787fa345c22c8d3e97821e625fccbf28e7500f6404c9a8138a26e80344b67000f31446958d268bd82e6261747dd0120116868bc458004f⟩,
⟨209,0x6a773741f90b004601fa0f907883801a20c1058828013009004381fc0c2041,32,0x1a41c2470991af0e5e3a10758079329103aa0b7e972b2cb237e8b98967630603258cc59a1c3414685cd059a4030fa5c003db1a2f191e5944d078c6a⟩,
⟨6785,0xd91e9bf34426707f03f41f20f107403601a00c105f02601200870308104040014,28,0x1574409c2d791fa057c3a1067a006b0c9c055024785ef189a68b400798a234ac693464b0a8815026870d0516992cec5cc4d201a3d⟩,
⟨52,0x334619e08802f81760b7054028013a098048021c0c204901800a0040011,14,0x96a147322a6113438480a2006814081a28084001e22c05c29a2e⟩,
⟨6786,0x3647a6fcd183f41f20f107403681b00d006082dc1620a805002601200870308104050018,38,0xbed969427864f6898510c2217c522085791fa19e800d0247811c0bdc5b38007989534ac6934d06198b33526700d069a40347a5c003db1a2f1160284c64796692ca2683cb4c9731⟩,
⟨6786,0x6c8f4de0fd07c83c41d00e006d03601820b105402801300900438184082028,46,0x384859025a80af885f10ba06c2522085791fa19e80550d411a8101a215883a50a9d18d440f4b271651191e284c00798a231be6478d2b1a4d15102a04cc59a0f33806834b4c967630603258b989a3d2e001ed8d1788b0⟩,
⟨6786,0x1b23d3783f41f20f206d03601820a8050024010e028,27,0x5b74b04167b2bc653d4a7f1a8204425c00b67004f3368683cd081a0a342e682cb4c9676306001ec64b0bd830ba5cc47dd0120⟩,
⟨6787,0x3fc16008003fc1ec0f1070034417c0b104001840b8020,5,0xeb02e0e1e4cb2d0dfa⟩,
⟨6788,0xcd1046013009001c008002c005,6,0x3582be0216123c2f79a2d⟩,
⟨6787,0x3647a9d07e03e41e40da06c03041620a8050024010e028,70,0x6b417b12e984ab0c1f0d7c2f2c51cc8a581b723704b5096e115310da1c24d171a84350643744b3969f0e3c25c42d507440ec61ed8b34917e2ca257d0b0a8c8f14265b3800798a231be6478d2b1a2f11602a20540998b3352658cd0799c334386828ce49a0b2d3259d8c18007b192c6174b988fba024031a45ec0e9f206c69340279a40⟩,
⟨6789,0x1b23d3784001f20f207403681b00c105b828013208703e8184082037,26,0x55c0eb0207a081c9f090c42d082c0467a1190248645f8a0d11512d9c003cd2b1a4d341465e4d07969918d23a7cd201a3d⟩,
⟨6790,0x3757a9d0f804001f80f1074038016008003f8184078020,13,0x7931b9c37e86e096452c7a3e485ca991e34ac3a7c81b1a40⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6786,0xd91e9bc1f20f206d03601820a8050024010e028,48,0x25cc472cb1188ac21ba5b88afd966b2d3e5a10a7a903d350c07543db1a8534e46a0c5d00c69206c6a08b67000f31446958d269a2f1160013c5409a0c335266d0d079a01341a5a64b3b183000f632585ec185d2e623ee80901a3d⟩,
⟨6787,0x1f907e83c41b60c105b82c4134041,8,0x28c059a4b739651191e683cd051700⟩,
⟨6787,0x7e41fa0f907883a01b60d806082dc140041,15,0x5b74b04167b2bc653f8d4194892d145c0064b173134206828d0b9a0b⟩,
⟨6789,0xdd5899c3f20fc07d03e41e20db06082c4082020,15,0x5a2cb3116690e8859446470c8f1426637cd2b0a812cec683cd0e1a0a⟩,
⟨4482,0x6c8f4de0f907903601820a8050024010e028,54,0x3c987291bf43704384964523e469c8d4280d20f6c46087c9102719e82e2c61c02071d3e2e8063490363506384c7491a82348068f400798a2323c653cd2b1a4d345e22c00279a0a341866d0d0799c034026834b4c9676306001ec64b0bd830ba5cc47dd0120⟩,
⟨2032,0x36460f907903601820a8050024010e028,55,0x3ac055d13d3204e51ccb7e1a5f307c31a88a5903d2cd259383a89651142669c8a6f05af0b5416c00ea80d235081dd02f787f0046208d4d1708b22304685ccda198b3418682cd079699001e6288d2b1a4d2e6261747dd0120009e59d85440a81306001ec64b0bd8⟩,
⟨2019,0xcdd03f41f20f1074036c1820b705882801320900438184082021,10,0x3f18709277c117c3db84c70e1e68bc6478666⟩,
⟨2019,0x1babd37e6e84ce0fd07c83c41d00d906082c4140099048021c0c2041,48,0xe121c3836b1a7528f45250a3016e72cd25944d0b1a1b2e5669ccbd98ea81af807ec2a406e817461d283f18a9d18d440f408781f02d14387467a145528965124a21000f31be6478d2b167615102a0473a9700348068f45098c8f⟩,
⟨52,0x1a9dcd184602200fd07c83c41820be05d82dc1500a004c024010e0610248104060028,17,0x172b342e5ecca5e19871af800d03b4048f023817b80aa000f34801ed8d1788b0⟩,
⟨52,0x1babd37899c1fa0f907883a01b20c105882a01400900438184082028,47,0x5194a4a1a1b34ea5eb4bb797ac1af8084c70e96e72ef85de867c0cf400682e8c3a50a9d18d440f4b34964e115868b862687b60fc657d0b0a8c8f1426003cc4a98a231be6958b989a2f116059d85440a811cea5c00d201a3d⟩,
⟨4482,0x26712503f81fa0f907883a01820bf,14,0xb6e9608342e6840aed1a0b3414683cb4616172cf62c045409676⟩,
⟨6771,0x4ce24a07e83e41e20e806d83041600a0,14,0xc0a969a342e6830cd819b1335e53d08c1168a2d9c5cc4b3b1700⟩,
⟨4482,0x13389281fa0f907883a01820bf,3,0x4608b421676⟩,
⟨2019,0xd9183f41f20f206082c41500a004c824010e028,52,0x2dfa5220a9a130a34304e88bec145228a64c2c9df06d60dd01d282638a9d18d4117c81e9a2e2cd2593845908ad0fc657d0b0a8a132d9c637cd2b1a4d2e6222c0027967615102a04c3e9700230460c003d985d1f74048064b0bd80ccc5124a2587f0⟩,
⟨2019,0x6c8c1fa0f907903041500a004c824010e028,16,0x232853d0d3987e32d9c5cc43f81700230460c003d985d1f74048064b0bd8⟩,
⟨52,0x36460fd07c83c81820a8050024010e028,22,0xd3c9a73006822c8d170c4d0fc64608c511a56349a61747dd0120009e59d8c18007b192c2f6073a87f0⟩,
⟨2019,0x3757a6e07e03c81e20d606a03041780b705882a014009d04a024010e08002080dc050020,15,0x4c24bea147334e822b44c087442be8585450998df34ac2e8081b08b2⟩,
⟨6772,0xdd5e9b73a024a08003e41e40e006d03641820bc058028013208703e8184040011,14,0x397870b0f1e537881e850229e853d467691942d9c6478d2b0e75⟩,
⟨3504,0x6c8c1f20f206082fc1500a004c824010e028,49,0xdb01d3e3f503cb0b6c0e5e274c81e870b0ea25a10a6f0bc7323c6558d2b0a8834e81f8c9df023018d259d85409830098e123cd168231345c22c8115144b001e510873a9449206c00d03f8007b009e22d0b988fba024032585ec1a4d⟩,
⟨6772,0x3757a6ece804001fc0fc07c83801820be05e02c01500a004e82400c2041,29,0x145d1d601aec3858aba0ce41c807f60b7e145427c04e98a9d0e8a40f4d2b0a812cec60c064b0c69206c131c2479a2d345c66d0a7a16ce⟩,
⟨3504,0x36460f907903041500a004c824010e028,42,0x8c0169e2d3e69d0d061976334866c4cd794f41b601f8c26393be091e08c01189a2d345c22c8115144b28925108b67000f2e623ee80900a812cec60c003d8c961cea1fc06349036006869340278bd8⟩,
⟨6772,0xdd5e6eb3460fc07c83c41c00de06783041620a00438184082020,20,0x331668848dc17070e125f04b4f871e0e881d446478a1331be6958b98967615102a04c180c96⟩,
⟨6786,0x1babcdd668c4940e006082fc0c205f,7,0x1cbc81e87092d085378b3b1830⟩,
⟨6791,0x19a408c02601200610288124082005,4,0x91e17b82810154⟩,
⟨52,0x1b2307c83c81820a8050024010e028,56,0x336853d0b1d162f1af83e487a882131716087c7170e1d2ef85de867a1a87350469d06e08dc41d601e583c70e9f34a46900d1f1a3d116468b862687b61b602e806349036006839d43f816ce001e6288c8f194f34ac693464b0bd82e6261747dd0120345e22c0027807b⟩,
⟨2032,0x1ac9cd104701820a104c8184082005,4,0xdf016ec0f10666⟩,
⟨3504,0x6eaf59226707f03800c2059024810404001f,15,0x2ae82d78e820ae41e4c6800d19316a6478d2b071e150231a8397903d⟩,
⟨6772,0x358fa6f10e87c039010007f03e41e80f207883a01c00da06c02e016e0b004f026410e048,15,0x5ce89e797db24ca533c9e010c023e445046758cf433c64544d201a3d⟩,
⟨6772,0x6eaf58fa6f10e87f03e01c807f03f41f20f207883a01c00da06c0304142099043818408201f,24,0x2f665cac6be0ea80f0c1e586d81a740e5e31a881e96ce323c6958b989676306032584048c87282661f4d201a3d⟩,
⟨6792,0x4700c205b01e007c03a005,2,0x294810c⟩,
⟨6793,0x6c8f53b9a40f804001e40f107402c0138090030816409203c018008003e005,14,0xb1c8dc11af803143b4048f0daa6a2068c9895315e6958d269a40⟩,
⟨4709,0x6b2758e22108003f41f20f207883a01c00da06883241780b805b8270132087,12,0x2dee5d20a51926527805dbc8601141336c677cd0b987d⟩,
⟨6793,0xd91ea773481f008003c81e20e806082c013809004081840b2049020808003e005,3,0x6a244f70ba1⟩,
⟨6793,0xd91e9bf3a21f907c83c81e20e006082f81600a804f027012006102c8140092041014008003e005,30,0x39104e81d0410ac2478793082c1e0cd448e841a3262d4c6f991e34ac6934b98985d345e22c0540967630603258d0e1a0a34026834d201a3d⟩,
⟨6794,0x1a9d0fe03f41f20f106883040c205d,6,0xbd38d7c2e56364c7541a40⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6772,0x1b23d3783f41f20f206d03601820a804c824010e028,54,0xbdc8dc12e0e1ca4758078d35146a2467a12651bf45a7cb241a742d9c6478d1f9a3b116820246438c8a19126870d051a1734166700d009a0d2d3259d8c18007b192c6174b988fba02405038d1707090fe06900d1e804f17b062bcd2b1a4d001e504c01a08b0⟩,
⟨6772,0xd91e9bc1fa0f907903601820a804c824010e028,50,0x6f91629273037e8b3493c50f10452c3978c6a307c40f470998152d143a48d3a07090fe06900d1e800f315e6478d2b1a4d1160013c4048c871914683cd051a1734166804d06969930ba5cc47dd0120282600d08a89676306001ec64b0bd8⟩,
⟨6772,0x6c8c1fa0f907903601820a804c824010e028,33,0x17b32e5603003740ea80b76078823c9a2e116469d000798af34ac6934d1d88b4009e2a0401a1a1734165a64b3b183000f632585ec185d2e623ee80900666⟩,
⟨6793,0x6c8f4df9d10fc83e41e40f1070030417c0b005402781380900308164092041014008003e005,2,0x6801a89⟩,
⟨6795,0x34de21d0f807202c010007c83c81e20e807003681b00b004c821c10006102e012004001f,8,0xe521e4c6e08dfa23e433ac67a1a3d⟩,
⟨6793,0x36479d10fc83e41e40f1070030417c0b0054027813809003e8184092041014008003e005,18,0x3cb0e843512081cc8f1a56349a5cc4b3b1830192c6870d050c691d3e6900d1e88b2⟩,
⟨5670,0x36460f907903601820a804c824010e028,53,0x7881b001ca47098d7c1b823a48b1311f2351633d0d448e9f13e269003a89a3d0e3c22c83849a2e18d208c081b1a7428265038007991e34ac6934458004f15102a044048c87191400d0d0519c034026834b4c9676306001ec64b0bd830ba5cc47dd0120⟩,
⟨6772,0x35920610208074022005,2,0x6086e8⟩,
⟨6793,0x1babd4e88a41fa0f207883a01920c105082040c20500208044010005,12,0x1af85dbc0491648054e40f44f70c6a312a69584048c87⟩,
⟨6785,0xd91e9bf3440fd07c83c81e20e006c0304142098048021c0c2041,41,0x1a812c906a283c99a891d0833d028703510c9c042c0aa048f350817bc6269a2d001e6288c8f1a56349a2a205408809190e3228d0e1a0a342e682cd009a0d2d3259d8c180c9630ba5cc4d201a3d⟩,
⟨3504,0x3757a9dcdd668c4521fe0fe03f41f20f207883a01c00c1050826012006102c8124082005,32,0x2f4235f06e08768018a27b83c99a8a2c9036c038494a8091e3a1008e05ee1a326a1c0aa189531446478d2b1731345e59d8c180c961012321c6451a40⟩,
⟨6793,0x6eaf4df9ba11483f41e40f107403601920c1050821c10206102d816408201e,17,0x465351205981b00d7c2ede592081e8e621bc631a800798af34ac321cce01a3d⟩,
⟨6795,0xfd07c83c41d00d806683241820b0,4,0x2c645dbcbd9987d⟩,
⟨1181,0x1b23d37e6e84521fc07e83e41e40f106c03241820a104f826012008704081840b2041,21,0x49d02386a2423294a80e645cc4d178809348005986be1a8b190e6174d1e800f315e6958d2689ee⟩,
⟨6793,0x88014009e030010007c022005,2,0x21780a2⟩,
⟨1181,0x6c8f4df9bacd188a43f80fd07c83c81e20d80648304142098048021c10206102c813c082037,28,0x6c00af8327010b0b5017b82479a890e1212744f7000f312a6288d2b1a4d345e2a2040499c01b2669006c00d7c3516321cc2e9a3d⟩,
⟨1181,0x1b23d37e6e81fa0f907903c41c00d8060828413009004381840b2041,40,0x29501c2408e07290c9c1e4c3c2849d1b00364c6be1a8b1b8247c867a0db0001e6478d2b1a4d345e2a044048c8734386828d0b9a0b33806804d0696992cec60c064b185d2e626900d1e9a81⟩,
⟨3504,0x3647a9dce883fc1fa0f907903601820a8050821c0b0028,54,0xb9e92cc23fc549894f93e122ac22b0a9d972b2fe238bcb1198472fa05ba473f8e132e0e5c147420eb00f1a6a286fd169f2d145920c8f1a56349a013c4048c8719143224d069a1c341466d8d0b9a0b2d3259d8c18007b192c2f60c2e97311f740480d20187d⟩,
⟨6796,0x6b273759a30b004601c00a104c02400fe06102c0124082005,10,0x384872f29501e4008e1a8702a868bc4048c6a⟩,
⟨3504,0x6c8f4de0fd07c83c81b00c1054024010e028,41,0x7861b9c35f06e09a8b23e433d0d460c6a207a36c024e9a2e3502003cc51191e34ac6934458004f1012321c01a1a0a33806804d0696992cec60c003d8c9617b06174b988fba02405898d201a3d⟩,
⟨6785,0x37afa6fcd207f82000f9078838017c0b704c02400fa0610248104040005,10,0x3c98e84350e081cc51191e18d23a7cd201a3d⟩,
⟨6797,0x6a744941fe08003fc1f20f1074036017c0b703e81840be041,8,0x1870409c70997051d083ac0d20169f⟩,
⟨3504,0x3647a6f07c83c81b00c1054024010e028,49,0x1742308e35f08fd96461b0037e83c99a8d1b8247c867a1a81207a6a1874f8ba018d240d86d81a40347a003cc8f1a56349a68bc458004f1012321c645003434386828ce01a01341a5a64b3b183000f632585ec185d2e623ee80901626⟩,
⟨3504,0x1b2307c83c81b00c1054024010e028,37,0x64c35160f0006000900dd01b5808594a80bde31340e981d508f268b84590db02c4c003cc5118af34ac6934c2e8fba024068ec45a004f150260c003d8c961012321c01a0bd8⟩,
⟨5670,0x3757a6fcdd03e41d00e006c83041420990480184082005,31,0x123c36a85020df01e403cb072f18d440f4b450709045433d03f8145528265038a259449288462bcc8f1a56345e59d8c180c96101239d4d201a3d⟩,
⟨6785,0x6c8f4df9a407e83e41e40f107003641820be05802601200810308104040005,42,0xc2394bd2e0e35f075807680f1a04702f71a8a350e0550b241a17343833e0d069a0b34145a7cb45073b207a27b85d08c6a312a6288c8f1a56349a5cc4c2e967615102a04c180c961cea6900d1e987d⟩,
⟨6796,0x3757a9dcdd03f41f20f107403801820a104c024010006102c0124082005,32,0x2e08370438717b32fe21ca46be0e7f0e125a7cb450d931d0052a081e878e0f200470d461a8702a86478d179676306032584048c8a34803134c511a56⟩,
⟨6797,0xd64e6e82c0118070030414209804802000fe06102c0140082005,16,0x23802b8a5404650e121be0397878e0f2068bc5440a81306032584048c4d⟩,
⟨6798,0x6a742c00fd07c83c41d00e0068030416008003081780b0020,10,0xd0b99ff2e565914bd98d7c1d501e183cb1731⟩,
⟨6785,0x6c8f4df9ba07e83e41e40f107003641820a10480184082005,34,0x5180ae023852a0384872f351c37e8d46903d2d143a4867c1a8c35026478d17967615102a04c180c961012321c6451a40347a3134b13185d31446958d268e75⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6785,0x3647a6fcdd03e41e40f107003641820a1048021c0c2041,49,0x12681b5666fcce71a0033fc5e50b1b8d7c19723d441098552043e38b80878e1d23fa5df0bbd0dc119f033d06e20eb0350e37e83cb078e1d3e31a481b1a812c4c6948d201a3e347a003cc51191e34ac6934b98985d345e20246438e75⟩,
⟨2032,0xd9183e41e40c1054024010e028,38,0xe089d319e612a4d20070b0b761fc0a09940e288402b86268479345c22c8d408e751b60202401a000f312a6288c579a56349a3ee809008b41160013c5440a81306001ec64b0bd8⟩,
⟨3504,0x4ce24a07e83e41e20e806c03041600a0,2,0xa7f1182⟩,
⟨6796,0x3647a6fcdd03e41e20e807003601820a0048821c0c2041,34,0x68007930f2c1cb41038e9f18d240d86d8070f0e1217bc0aa0cf434e4447899799b434186838d079699001e6288c8f1a56349a5cc4b3b1830192c4dd0d201a3d⟩,
⟨6797,0x1a6f13389281f20f107403641820b005002640c2005,9,0x1a7304545154a25944928846900d1e8e75⟩,
⟨6777,0x12503f41f20f207883a01c00d906082c0140098,5,0x1a7934e64608b3b1830⟩,
⟨6799,0x1a6fcdd05801f20f107003641820a004c024410e0800308170082021,29,0xdde1be45e047581106221e442ccb71986336666bca7a14de0e1217bc40587b90c1a1c3cb671731345e59d8c180c9626e86900d1e8e75⟩,
⟨6800,0xdebe9bf3440f906c82600fa06102080e0040005,12,0x1d24148467c00770216055002705ef31446900d1e8e75⟩,
⟨3716,0x6c8f4de10007c83c81e20c805f02dc16007d030817c0a2005,13,0x1a1c33fc3a10b1c82071be433d0d2b1a4d30ba37046e21a3d⟩,
⟨3500,0x1b23d37e6e81f20f207883801820a0048821c0c2041,39,0x84c6be0e2e2f2838746d617812ef85de87421a82352037046e20eb00f2c1e38d478e9f18d240d8d3c9a8d1cea6a30007991e34ac6934b98985d2cec2a205409830192c4dd0d201a3d⟩,
⟨3716,0x69bf3741c808c03c41d00d80608284122087030810406e01c,19,0x42bc74910bd26fe15a467a059002a811942dd000f345e2a2028b9a40347a20249a01331⟩,
⟨3716,0x6c8f4df9ba07c83c41d00d806082dc1420910438184082037,31,0x3d787a88b9418d25ec47c910362c8a4db09c28d7c0df005983740e8434026700d069699001e6288c57994f34ac6934b989374348068f4d291a3e⟩,
⟨6796,0xdd583f41f20f107403801b20c105e02701220870408184082020,25,0x14a32fc858309b611303402685ccef9a0d34166828b45073b207a27b85d08c6a2e6259d85440a81306032589ba187d⟩,
⟨6799,0x6f5f5939a2060828413006102c010402000a,3,0x698023405ef⟩,
⟨509,0x6eaf4df9ba07e83e41e40f107403801900c105e027813809804882000c2058020808003e005,34,0xbd601fd1aca6800b18136c1c2610246be138735100ef80b30dc113bc16e8386817102a833d0b6718a2315e637cc8f1a562e6260c064b1374348068f40881a2f⟩,
⟨509,0x1babd37e6e81fa0f907903c41d00e006c830417809e04e0260122087030810404001f,18,0x81e872f2d146a38bc0937f03fa6a30007991e34ac59d8c180c9626e86900d1e8e75⟩,
⟨163,0xd91e9bf3740f907903c41c00c1048821c0c2041,37,0x5ba02c2028c709872d0f2c3a7c4f710360ea207f438f0709351e39d4742133126804d1464488091b586900d1e8084001e6478d2b1a4d30ba68bcb3b0a88150260c064b0517⟩,
⟨509,0x1b23d36e7401f20f107403801b00c1048821c0c2041,44,0x243837e8226879306c2103c3968e8105a61c782c8064c02161c2c0e705ef0ff469c8634911e265e66d0cb7903634186838d078db02d32003cc5118b5323c5cc4b3b1374345c11e4d2b1a4d150260c064b0517⟩,
⟨3500,0x26712503f41f20f207883a01b20c10500264122087,7,0x465099c1a7323045c00b989374⟩,
⟨3500,0x6eaf5379d007c83c81e20e80700364182099048821c0c2041,42,0xcb7963a1b8043286bd8dc41bf4384c20487960f1c05841e08e9e18d240d86d61a8802cc043037406d60e161f08874915121dc42ec00798af323c5cc4b3b1374345c11e4d2b0a813060325828b8e75⟩,
⟨79,0x6c8c1f20f206082a010e028,67,0x4e1cbda121c221e4b74b4f16af32dc66187f51a0f33ce66cccd7853b220653d01e40ba00b4a1b588a994de21a801a881b03740a320dcc0858775039c0138d3c85ef0ff436b073a81fd08f268b845900a326e8145c3f80a882cec2a04c18007b009e68ec45808b42d9c021000798a234ac693464b0bd82e6261747dd0120⟩,
⟨123,0x1b23d37899c1f20f207883601820a004c821c082029,29,0x10810b03d28028019d17400d842b4092319e840d891b9395283408848a896ce001e6320d2b1a4d192c23985409a0f2d3259d8c2e9731⟩,
⟨509,0x3647a6f13383f41f20f207883841b00c1050021c082029,27,0x232044b17752cd20e18b288a1335064608d3796ce0108003c64b08e61502682ccda1a0f34206828b4c967630ba5cc4d291a3e⟩,
⟨2032,0x1b23d3783e41e20e806c03041620a00438180082029,26,0x78110af11905dd4b3483862ca2323c5098084001e23985409a0f33806834cf61a0e2d3259d878e0c962e623c58d291a3e⟩,
⟨2198,0xd91e9bf3740f907903601820a8050024010e060,13,0xd8e2e4268fcd1e007b03fa3c5878e0c96009e3ee80900bd8⟩,
⟨3470,0x6c8f4de1f00f007202000fc07903c41d00d806082c01400870300104052021,18,0x7540f0434fc5dd41c307a40f7a02100078a811e38325878b1a40347a2e8081b1a4d⟩,
⟨3716,0x3757a6f0f004001f80f907883a01b00b8050021c0c004101b80c0052020,12,0x1e003b4cbba8744070c021000798df34ac3c58d201a3d⟩,
⟨509,0x6c8f4de0f907903601820a8050024010e060,46,0xd3f0cf40d6207483390f5e16f0286c709817a144627504f709e01d08363844b07f0174040d80fe9a401e2c68f4b671a56349a23980be004f001e2a04ce01a01341a67b0d0716992cec3c7064b0bd830ba5cc47dd0120⟩,
⟨2032,0x6c8f4dc0fd07c83c81e20e106c03041400900438180082029,39,0x151807106e8091e68b82dd05ee0bde2e1409581102ca2284c4d09a6834de0884d2b1a4d11cc05f00078a8134166830cda1a0f34206828cf61a0e2d3259d878e0c9630ba5cc4d179a32⟩,
⟨2198,0xd91e6e84ce0fc07c83c81e20e106c03041620a004c824010e041,20,0x2dd01d10d4287cb22fc50340f696ce31be6958d268a811426323cb289a0f2d3259d8c2e9731⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2198,0x6c8f4dc0f907903c41c20d806082c41400900438180082029,50,0x77881101af615187ef9a3b036e0388d1a8943091e68b84b305ee0bde0be00958075134222585c296512be8585450998c834ac23980be000f1502683cd061a10341467b0d0716992cec3c7064b185d2e6268e8d179a32174040d83f81a4d⟩,
⟨3470,0x1b23d37099c1f80f907903c41c20d806082c01400990480104052005,36,0x2103d445119a520fc023307e895e316021d142a314f429e215a04031312281a4e54a0d16ce34ac3258473017c1502682ccda1a0f2d3259d8c2e973134642e8081b1a4d⟩,
⟨3716,0x1babd64e6903fc1fa0e003f01e20e106082dc1600a004c024008203701800a4040005,11,0x59e4b710f6329e206383a218c831be695864b08e6⟩,
⟨3716,0x1babd64e9b83fc1fa0e003f01e20e106082dc1600a004f026012004101b80a4040005,19,0x15c43848e130b5068b40bd048f1446136846609e01d086958473017c345e68c85d01036⟩,
⟨3742,0x6c8f591a9bcd2099c3e01c008003f01e40f107403841820b0050026012004101800a4040005,17,0x5ba0184123ca598d7b0bdc53c4d37012b0e8862bcc6f9a56150259d881b1a4d⟩,
⟨2032,0x3647a6e07c83c81e20e106c03041400900438180082029,38,0x15f010b0bdc16a024784da1d3c3a10d1d81d100ea26846c71a72112c1fc000798a234ac69344730a81341866d0d079a1034386828d009a0d2d3259d878e0c9630ba5cc4d179a32⟩,
⟨2198,0xd91e9b84940fd07c83c81e20e006c03041400900438180052018,24,0x347e3af0d1d80e2346a2e142479a2e2ca217b82f794fe230408840078a81341e5a64b3b0f1c30ba5cc4d179a32⟩,
⟨3470,0x1b2308003e41e40e806c02f81700b7059028013208701e00e0060029,14,0x7e89a520a8c23202b41237272a4544d2b1a4d02f8003cd079699⟩,
⟨3716,0x3647a6e07c83c81e20d806082c41400900438180082029,34,0xd1f8ebc34760388d1a848f345c17b82f78d8e2cd22e14b288c8f14265b3800788e61502683cb4c96761e386174b989a2f34642e8081b08960c6e1fc064b1a4d⟩,
⟨565,0x6c8c1f20f206c03041500a004c824010e060,46,0x7af053f1e8423300ce874519e61518a7a9a350ad020189890235272a5068b6718c834ac23980be000f150266d0d0796992cec3c70c2e97313464690078c0ba0206c225831b87f0192c693474201fd009e3ee80900bd8⟩,
⟨509,0x36460f907903601820a8050024010e060,51,0x44008414b31e8453d475e08580e8868fc1b300da09b468ec24787c703a217b811a9a721d082e8081b08960c6e1fc0d179a3203fa66d0d061a0f2d3259d85408f1c2d9c0210c6418df34ac693464b173130ba3ee809008e617b005f0027800f⟩,
⟨565,0x6f5f4df9a411207201fa0f107403841b00c105882801200870308134082029,20,0x91e02cc65c86d5023847ecbba8f2926280648afa1615142663200be1a40347a059800798af⟩,
⟨2032,0x1b23d3788c41fa0f907883841b00b805002641200610268104048005,10,0xd3d856819e84e54a09144534ac6934d178f39⟩,
⟨2054,0x1b2312503f41f20f207883841b00c906082c0140087,14,0x80b16e4204e59208fd1a782eea5cc4d069a1034145c9ca7f185d⟩,
⟨565,0x6c8f4de0fd07c83c81e20e106c03041400900438184082029,32,0xbdc123c0aa04da19e8064840307f0046a35f0ce01a6b34186834d078ffa2e4e61f480816ce31446320d2b1a4d192c5cc4c2e817c001e68bc79c9a3d⟩,
⟨2032,0xd37e6902f812807082400fa06102080c0052005,15,0x31747aa8f5e1e940c040c700751e520648473017c18d23a7cd201a3d⟩,
⟨2198,0x37afa6fcbb89281f20f207883a01c20d8060828013208704001f40c203c,30,0xa7312d90e126a2085d06d521104548a069a0a2fb65ac0a2c0b8f1d24081c67a1445231c5b3800798af329e5cc4d178f391d3e6900d1e9a2d⟩,
⟨565,0x3647a6f07c83c81e20e106c03041400900438184082029,37,0x19c034fc6834d0016b12d683a483270cf4025c05502f70896091e13683d20a130fe03a7c5d00c69206c08d4b67000f31446320ca79a56349a3258b98985d345e3ce4d201a3d⟩,
⟨209,0xd91e9bc1fa0f907883a01c00d806082801300900438184082029,32,0x215e0344464103d2cd259380c9165114266a0c6d811822e00003cc5118c8323c6958d2688e61e7268f4d291a3e341e6700d0696992cec60c064b1731⟩,
⟨2198,0x1ac9cd209282500fc070026012003801800a4040005,6,0x42d076303082a04b3b1830⟩,
⟨123,0x1b23d3783e41e40f106c03041400900438184082029,34,0x8582be0bdc16a02479a7209b4284c44b00d133686830d0780750f6c5a6403d9676150260c011a9a40347a003cc5118c834ac693464b173130ba2398d178f39⟩,
⟨209,0x3647a6e07e83e41e20e106082d8162099030810406c005,7,0x117cd3e1a2e347629f05400666⟩,
⟨565,0x1b23d3703f41f20f1070830416209903081040740370148050022005,17,0x94c0a8c24d40711a2e34f868ec17c04ff06800210c641a56349a23980be1a3a⟩,
⟨2198,0xd9183f41f20f207883841b00c90608280132087,5,0x1a7823105dd4b67185d⟩,
⟨209,0x6c8f4dc23107e83e41e20e106603201820b6058826412006102080a4028005,26,0x67983831af81518d1a81660dd068b836a845f091e08d45c280d12ca2284c04218af34ac6934473017c345e3ce43331412⟩,
⟨565,0x3647a6e07e83e41e20e106082d8132090030810406c005,7,0x123cd3e1a2d345c68ec53e0a80⟩,
⟨2959,0xd4ee6902200cc04e02400c20410180044010005,8,0x5581b54049050734e835f0d2007b7⟩,
⟨3716,0xd91eb2753823106c03201700a004c82400c204101b80c0052005,7,0x68d46799a2e070607f87ef8084⟩,
⟨3742,0x36479a207e83e41e20e1064030413206102080c0022005,7,0x33d40781a7c312a6958d269412⟩,
⟨3716,0x6c8c4620fd07c83c41c20d80640304140099048018408203701800a4022005,24,0x7035ec6799a3b346a68b874f0e84171e0d00042189534ac6934d358ffa30fa4040b6717310f6e5048d178f39⟩,
⟨3716,0x364623107e83e41e20e106c03201820a004c82400c204101b80c0052005,29,0x38319e635f02a31a3502cc1ba0d1706d5345a123c7420084315e6958d2688e602f868bc79c9a6b1ff461f48081731282415a09ca96ce⟩,
⟨209,0x6c8c1fa0f907903c41c20d806082801320900438184082029,49,0x1c81c263d2c0ce8d7b19e668ec6be1a350a560598d1706d5345a123c51184da119827787420235178e53f806888960ad01edc9ca94120442003cc5798c834ac693464b08e6345e3ce403d9a0f2e4e6174d358ffa30fa4040b671731⟩,
⟨565,0x1b23ce803f41f20f207883841b00c1050026012006102080c0052005,27,0x69782048220055816c0a630de4350805dcd1681b2345c6254c5118af34ac693464b173111cc5c00b93985d0f6c01d4d178f39⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2198,0x34dd9d1cd208c444822110e87f023811807e83e41e20e10608298140098048021c08203801b0080022008,24,0x1545bdc15f169b0b60296453381102cd24c50b2895f42c2a323cd378a7c2d9c003c64b17312e0066a4cda1a10⟩,
⟨3716,0x6c8f4dd9d1cd208c44480fd07883841820b1050026012004101b80a4022005,18,0x2a300e2022025305c29314126a5944afa161511cc68e817c017c00ea6320d2b1a4d⟩,
⟨3742,0x69b7348118088033019009c04c02400c20410180044010005,8,0x1af6047001c015419e62e3c3db1a3b⟩,
⟨2198,0xd9183f41f20f207883841b00c1050024010e06102080c0052011,48,0x28fa4a54d2f14d4255c5820b9594c61d3c2018a7f0e84112c6254c5118af192c01ecb801a0a34166830d358ffa30fa4040b67173132fe6614cb19a0f2e4e61743db007510c606104731a2f1e726320d2b1a4d346a08d4068800f⟩,
⟨3716,0x69bb3a223111087e81fa0f907883841820a60500258082036,10,0xb348a672ca2323cd378a7c2d9c3258cd499b4⟩,
⟨565,0x6c8c1fa0f907903c41c20d806082801200870308104060029,35,0x4603a5073c0b3a3a102d80e6b057c04b808585ee091e225811a886303086288c6418df34ac6934473007b341e682cd081a0a2e4e61743db007501a2003cd178f39⟩,
⟨209,0x36460fd07c83c81e20e106c03041400900438184082029,46,0x36a82200a563a48511864c0b6024b0d1a82be025c042cd1705ee345a123c4031a6f117822fc26d08cc13c0284c11a80750f6c0344d0819b434166828d0797272e00003cc511a56349a3258c2e88e6345e3ce4d1d007b⟩,
⟨544,0x6c8f4dc23108003e41e40e806c02f81700a004c821c07803801b00c005201c,6,0x53e0d8e345c4f1436a1395⟩,
⟨544,0x1b2307c83c81e20e106c0304140099048021c0c204101b00c0052011,33,0x1650261808b4a7a1a2e33664f2cb810a7c32ec65e0b60168823245ac8d078220178e1d4406184c72d9c003cc579a562e626174473007b174040d80689a4d⟩,
⟨544,0xd9183e41e40f107083601820a004c824010e06102080d8060029,21,0x169f0e3029403849a0f03da5a6453e1a2e345a123c110173130ba239879c807b174040d80689a4d⟩,
⟨565,0x6c8f4dc23106c02e014009901e00e80700370148070022005,9,0xe20a8c68b82b406d4272a6958d26817c⟩,
⟨565,0x1b23d3704001f80f907403601700a004c821c0c204101b80c0052011,18,0xcba16c12324683c11a87450e78030c263800f315e637cd2b08e618d22e8081b1a4d⟩,
⟨2054,0x1babd3766932ee23107e03601700a004c82400c204101c00dc060005,14,0x4c093a07821d4436a87b70ad050349ca98af34ac40d8d171a2d⟩,
⟨544,0x6c8c1f20f207883841b00c105002641200870308104060029,27,0x502c38487b70e301d14b6099742324683c4031a2d091e08d411016ce001e3258b98985d11cc68bc79c807b174040d80689a4d⟩,
⟨493,0x6c8f4dd9a308003e41e40e807083601820a004c821c10007d03080f8076036,10,0x3900a500e12683c0f6969914f8693479c9a2e⟩,
⟨565,0x6c8f34997711883601700b605002640fa06101f00f007003701900a4040005,19,0x20d87b58309108c01a87a103c10210151836a8568281a4e54c5798c831aa6958d26817c⟩,
⟨493,0x36460f907903c41c20d806082801320900438184082029,53,0x2181e8435ec63388451ee458f041b183e30903fb0cba0e1d2d785ffc8c916ae341e680c11a817a14462c080f69a3b346a68b8d16848f09b423303d209e0142608808c716ce31aa6958b98985d11cc05f00079a2f1e7201ec79c0c69174040d80689a4d⟩,
⟨544,0x674041216808c026012007d03c01c00d206603080fc07803801b00a4040005,10,0x29f0f5e0aae336c2f79a84035a06c8d17017c⟩,
⟨565,0x3757a42ce8e68842a1c008003c41c20c105f02e014009804801840700300170044010005,5,0x935012253d00130231⟩,
⟨1367,0x37af9a40b40260120078038018408203001680a4022005,14,0xd4382a719b6024406c989531441ed80c7030102f801d4c6408e6⟩,
⟨565,0x1babd3767444482150e005a01f20f107403841b00c105b828013009004381c00c204101f80c0052011,22,0x3849a720e4224d44978557046a4040b670c962e6268e803a8bc710a006104731a2f1e726320d2b000f⟩,
⟨544,0x6c8f4dc0f907403841b00c1050026012008703e81c00c204101f80d8060029,39,0x3d7829f0cdb021605502f7048f046a66d0d061a0f2d3229f0110191f31786300c5e825620200048c5117311f742e803db018e060205f003a885003082398d178f3931906958d26800f⟩,
⟨565,0x6f5f34809804801e00e006102080c005c02d0148078022005,9,0x188e047464900488557002462543db0075⟩,
⟨544,0x1b23d3703f01f20e807083601820a004c024010e0700308104060029,26,0x15f010b0bdc123c11a893a345c6a1038f059d044021403a8818420206288c641a5611cc40d8d2687b600ea003cd178f39⟩,
⟨2198,0x8e017007803b010007c03a014,2,0x3410522⟩,
⟨3470,0x364607f03e81c80c205e02e010407c03b,9,0xbb21e8431645bf194f32ac6958d268c69⟩,
⟨3716,0x3647a6ece884001fe0f907403841b00c1058028012c036,11,0x59aca788a6f336866a4d07969f2d085a6453e16ce⟩,
⟨209,0x1b2307c83c81c20d806082801200870380184082029,48,0x1ed620d818488461e8404205118b021d0840f46c705b01ccc398c15f0546025c042cd1705ee345a123c26d08cc13c0284c11000750f6c07b45d0103601a23ce0c5118c831aa6958d26973130ba23980be000f345e3ce403d8fba⟩,
⟨493,0x36460f907903c41c00d806082801320900438184082029,46,0x29306d50e12123cd3904da1198284c54e8745207a081486107b7278e4f142b4022e246e40d8a0693952840454411096ce001e62bcd2b1a4d345e3ce403d8a81341866a4cda1a0f342e682cb4c967630603258c2e9731⟩,
⟨544,0x3757a4213388c41f20f107403601820a004c02400e006102080c0052005,30,0x38c02351298593849a96511b604608b80048f345c1d442f705ef10b404ac0c21010192c2398b3b07b605f001d4d178f3902f82a04c641a56⟩,
⟨123,0x1b2307c83c81b00c10540280120087,37,0x10b057c17b82d4048f34e41368509822000ea1ed80f699b43418683cb4c9676150260c00689a3a00f668bc79c81fd001e6288d2b1a4d192c5cc4c2e8fba024023980278bd8⟩,
⟨209,0x1b23d36838019006001b80c005200a,7,0x3af01c19a3f19e668ecd200f18⟩,
⟨493,0x69b01f20f207883641820be05b82c414009f04e8264120087,13,0x11b62cc46618a291309261451ccb3495dc2be85854a5993be⟩,
⟨493,0x1a6c07c83c81e20d906082dc140099048021c082021,20,0x2174420896a147432ec66188ca19b1335e20300f694de0f981f3464b173128ac4544d171a35⟩,
⟨509,0x34d826707e83e41e40f107403641820a004c821c082011,9,0x119429e869cc27f91822e005b3864b1731⟩,
⟨544,0x1b23d3603fc1f20f107403801820b705882580cc06001e00e006002e0148080022005,34,0xbe197c134023e486e10ebc334e0f581530f42040a024406c8dfa2cd224c001b15dc170857d0b0a98952e6268b4d171a350680218c1b3017c01086320d2b1a4d⟩,
⟨545,0x46210007f83e41820b70580298140096,7,0x59aca7a0205336866a4b671684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨493,0x36460f907903c41b20c105002641200870300104060029,46,0xcd899a629e80814b81166e0e76683c11082202d081cfc3a2903603fa2e8417601ed10c60be01b300da0680123cd169a2e346a0344b6700843190637cd2b1a4d2e626174473017c001e2a04a2b144222a259d878e0c96⟩,
⟨493,0x36460f907903041500a004c824010e060,57,0x15541af63e486680dc02d38086010583300664218c7b2903603e20c4cd291a7311ea3d087e88ee31d78067403c1a3f19e668ecd1a9a2e345a123c26d0a1303da690078c0f162884515800798c831de6958d26973130ba3ee809008e6009e39d403d8a812cec3c7064b0bd8⟩,
⟨544,0x1b23d63e9bb3a39a413383f41f20f107403841ac0d4060828013009002080a4030005,35,0x4c2c73f81100ad03f5c2a30e8901c42530b348b85126a594cafa14f42cf802a88c117002d9c62bc64b173111cc59d8d1d048f0bdc0be003a817c15026320d2b1a4d⟩,
⟨565,0xd646a6f37417c08003c41c20dc06d8304140098048021c0fa07a03a0180082021,8,0x1af63650bd30b99172c69c03de8ba0⟩,
⟨544,0x6c8c1f20f107403841ac0d406403041500a004c024010e06002c0104060029,59,0x6870cf417071e0e5f04c09969f2d0837006fd0745054c0a9c11a94c21cfe044004b0fd70a8c3f547e98e89070633ccd200e1d02f42e8081b022010b0123c0c200750bdc68bc0a181bc03240210c4a98c8329e5cc4473017c150259d878e0c9603666288d2b1a4d001e68fcd1d8c4e⟩,
⟨544,0x6c8c1f20e807083641820a805002601200870380180082029,32,0x390384c0e91a4014463a4867a1a3d13a83ec0d191a2f0bdc123c09704da0f48277811017822fe65f9400798a234ac69347dd08e61cea2a0478e0c96⟩,
⟨565,0x1babcdd04001c00db06082e016009d04c02400fa0740360104076021,13,0x103d29d22df8a2e947429bc2e643e387bd329e695864b0b68⟩,
⟨565,0x6c8c1f20f207003641820a004c024010e0700300104060029,73,0x1a1e2e0e5ef4b4698552d0837003a282a6046a39dc71f90361c1669e4088010f012c24d429f80e223fe5a7006c8f551eae5f742478f6510bc5df0bbd05ee060206100c7038301a2050c80816ce01086254b98985d1f742398b3b01b331443c6078d1a3a1e2c69487e88ebc347e68ec6270e7505f001d4d17982f02f8003c5408f1c192c6320d2b1a4d⟩,
⟨493,0x1b2307c83c81820a8050024010e060,21,0x5ee091e04b826d07a4046a68bcc17822003da003cc511a56349a2f60c2e8fba0240013c73a807b⟩,
⟨544,0x66e82000f207003581a80c105c02801320900438184082021,23,0x4c28a7a147429bc66ccbea070932ec65e0cba1a2d21044ef8a59848f0fd41edc263870f345e59d8c180c96⟩,
⟨565,0xdd583e41e20e806082f816e0b1030810407c03c01c00dc060020,13,0x1651341e593839d903d18d41d28c6f9a56192c61f4b800751⟩,
⟨3716,0xd3683e41b40d904c81a40cc029,5,0x8f11e8833b4d1f9a3b⟩,
⟨3881,0x3757a4207c83c41d00db06082f816e0b1050026412006102080f807003701800b804000a,15,0x4c2c9df06d6345c24d4b34838f0dd025305b402352be85854b800751⟩,
⟨509,0xdd583e41e40f107403641820a004c824010e06102080c0052011,32,0x34e63ca474201fd23041d4442d02f806cc03681a000e7010823980be0a812cec60c064b022028965124a2b0f392e625b38d1d0192319069580079442⟩,
⟨3881,0x6eaf2ee0fd07c83c41d00d906082c41500a004c82400c204101800a4040005,36,0x26164ef867006d500f01ba04c2874a153a31a881e96692c9c2e14b2995f42020637c473017c345e3ce4540967603246320d2b1442346a68b8d169700230460c0a2b0c96⟩,
⟨3881,0x6c8c1fa0f907903041500a004c824010e030,26,0x8ca14f434e63ca48c11700001e60c064b022028965124a2b0f392e625b3824781fd03da01ec027985d1f7404805ec1a4d⟩,
⟨509,0x36460f907903041500a004c824010e030,45,0x1a4019e6387403c017a130a28945458ba018d21d4481b0f29346a68b8d16848f03fa0648c6418df34ac6934c2e88e602f8013c0079442150259d8c180c960440512ca24945600f63ce40f697311f7404805ec16ce⟩,
⟨544,0x12503f41f20f207883a01b20c10580280132087,9,0x119429e869cc8c117002d9c5cc4c181456⟩,
⟨3881,0xd91899c0ee04901c00a4048008,7,0xbdc47a88621fa86320d2b1a4d⟩,
⟨4478,0x1babcdd668c4940e006082fc10007d03b018407c03b,8,0x16d840f4d41168432ac6958b3b1830⟩,
⟨5921,0x1b2303e81980780380190090028005,5,0xf4202101518d2b1a4d⟩,
⟨6760,0x66eb34619e0bf02f814008904382000fe07d03b018407c03b,5,0x70921821cbc7580b6c⟩,
⟨6760,0x37579a30e083e41e40f105f02dc14009904a021c10007d03b018407c03b,15,0x4600b4f169f207a69a083e1a0c32ec6690cc319b1335e6558d2b0f39⟩,
⟨509,0x1b2307c83c81820a80500264120087,55,0x53d0a599a680daa04302b4172122fc3ca40ce807819e6690070e817a206c0880d1a9a2e145468b4466048f351a13684f709de13c0284c0fe9676150260c0a25944928845158b6718c834ac693464b173130ba3ee809008e617b005f0027800f00f668bc79c81ed⟩,
⟨6760,0x34859d1cbb04401e20c105882400a00300138080010005,6,0x49a843d01220288156048f⟩,
⟨6780,0x69b823011007e83e41e20e807083641820b104c024010e0660308104052027,34,0xb4e00e52aae5efc66a9a171ec65cb0d2016e71b8233cc67b8509350e69a05c296530364313803a84da091e17b809707b6001e39d4d178f3910c63cc4bc11a3a⟩,
⟨6782,0x1b23d37674734997604c02400c204902080dc052005,21,0x92f0a7e024404b02ac1fa66a1c1c18084312a628847307b609b4123c17c017c00ea6320d2b1a4d⟩,
⟨6789,0x6c8c1f20e106c82d81300900308104052005,34,0x29d8f57021e288c5b40f4b1c260394d200e9219e633dcd3f0a7c02f806c8627018e09b42398491978201ce123c2f7012e0f6c628873a9a2f1e726320d2b1a4d⟩,
⟨6780,0x6c8c1fa0f907903c41c20d906082801300900438184082029,39,0x69bcd081a0b34145a30b4e167c350a60f8b169a7c12465e087988f2d312a3258b98985d01ce0d980be0084031c136824785ee025c1ed8c510e7531906958d26800f345e3ce44731700⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨565,0x36460fd07c83c81e20d906082801300900438184082029,52,0x2d185a70d2f14c31ec61024bc09a40010a0e187ed9a3d0b740e4849786e8129815885b4023510b40be08c11676150269e4c181a7c2e003258b98985d036401d41b3017c0108063826d048f0bdc04b83db18a21cea6320d2b1a4d001e68bc79c88e6⟩,
⟨1367,0x6c8c1f20e106c8304140098048021c0fa070030810407e029,52,0x14ac6690cc3103d0e1266bc5b7072129e808fc49a8557323e62f012b1a3a16041fc0d428f3820205b38009194f2e623ee80d90c4d031c2f1c428036602f8021047304da319052cc2dd00c3091e17b8c57812e0f6c003cc511a56349a39d4d178f39⟩,
⟨123,0xd9183e41e40c10540280120087,33,0x85a2cec2a04c1805570ea240d811a836609b4123c2f7012e0f6c07f4d178f3903da39d403d808431446320d2b1a4d192c3ee809008e617b005f0027800f⟩,
⟨493,0x6f5f3a00c105082640f8078034819808203801900c0048005,16,0x1c3414ec0bc010c174207882dd8986345c62bcc6f8666150260c0a118c96⟩,
⟨509,0x6c8c1fa0f907903c41b00c1050826410e06002080c0052011,40,0x54c02486e00d7b23e46a2c0689a3b346a07b442c00da06cc0d00073901001086254c641a56349a23980be000f1012321c5409a0a33806804d0696992cec60c064b185d2e623c60a11903b⟩,
⟨509,0x6c8c1fa0f907903c41b00c105082641200870300104060029,42,0x75416f7077e60f804c914b1af64f14d45914101a268ec0861a350daa11e424781fd0108003cc579a56349a20246438c8a19125038d17982f15024544d0b9a0b2d3259d8c180c9630ba5cc478c1423⟩,
⟨565,0x364626711883fc1f20d8060828413209603e818007803801800a4022005,23,0x68d4d1700d10b764e6008613c52e42081442c086301b40d9804218c834ac69340be066628462a04b3b19a9⟩,
⟨509,0x36460f907903c41b00c105082641200870300104060029,53,0x3bf0dde01a86bd83002c683d94c1f114b34a44f147e891410a8c0344d1d810c346a1b5423c848f046a2e803a2903603fa0210c5798c834ac6934473017c001e20246438c8a281c68bcc178a8122a2683cd009a0d2d3259d8c180c9630ba5cc478c1423⟩,
⟨509,0x1b2307c83c81e20d806082841320900438180082029,37,0x10362e4c3a948138ea80ce414fc44b068202181c2436a9a2d1454123c46604da13bc27800fe8f16315e6958d26973111cc05f00078809281c504cd17982f150260c0a118c96⟩,
⟨565,0x69bf34811007e83e41e20e806c030416009c048018408203701800a4022005,6,0xd458b8f070c68f41a00084⟩,
⟨1367,0x364607803801a407803801b80c8060029013809002800a,7,0x3d5c42f03830a761518d2b1a4d⟩,
⟨2032,0x1a6ece8899c280128060810407a0300148090040008,5,0x98517422da05409676⟩,
⟨493,0xd9183f41f20f206c030414209904801c00c204101800a4022005,43,0x37e8b2382a7207a025863505570e941fc011a81ed10b4216006d03660680039c8080084312a6320c6f9a56349a23980be0809190e5038d17982f15026804d0696992cec60c0a118c9630ba5cc47dd103b⟩,
⟨565,0x1a6f07e83e41e20e806c030416004c01b80c005200a,4,0x351635f01c31a3d⟩,
⟨2959,0x6a774dd9d10fe04a02380fd07c83c41a20c1030810406e029010007c03a005,11,0x24bc04c02f8112c0ef80391a8a348005f0374010c⟩,
⟨493,0x36460fd07c83c81b00c105082641200870380104060029,53,0xd7b24ca6a2c6798b8f046a0e0cb23968a347e151838c1a3b02cc04303740709346a1b54d168479091e07b4b670084315e6320d2b1a4d11cc05f00078809190e3224a071413345e60bc5409a1734166804d0696992cec60c0a118c9630ba5cc40fe8fba⟩,
⟨493,0x1b2307c83c81b00c105082641200870380104060029,18,0x384871e04601d440f6800f349a2398404940e282660bc5409830284632580fe8fba⟩,
⟨2959,0xd91e9bc43a1f008003f41e40f107402e816006102d013005200a,7,0x37e8b22838c2f66589c6be1a3d⟩,
⟨2959,0x1b2307e83e41e40f107003601820b004801840b404c02080c405202000f807402800a,24,0x2e4c409c7540672112c1a0851508cc171e62bcd2b1a4d34146804d0696992cec60c064b185d2e6227c44f009de⟩,
⟨493,0x1b2307c83c81b00c10540264120087,48,0x2c4e33d06be0207347a274c44b06f6206c2e3cd44016602181c2436a9a2d091e13684ef09f103da07f4d009a0d34145a64042000f315e6958d26973130ba3ee8090004f1012321ca071413345e60bcb3b1830284601ec64b0bd8⟩,
⟨509,0x6c8f3a00c105082640f007002080c0052005,22,0x2ab885802182e841b300e70b76261823c9a2e01086320c6f9a56349a23980be0666150260c0a118c96⟩,
⟨2959,0xdd5e7444ce0fd07c83a01b20c104c81840820300148080022005,22,0x81e8c6a2d141d28742085a0fe003681b3034001ce0210c6f88e602f82a04b3b019231906958a211a35⟩,
⟨2959,0x6c8f3a39ba13383f41f20e806c830413c09c04c82400c204101800a4040005,21,0xced07065a282a3071802181ba038486d5345a123c5c7808434ac6934473017c345e2a04b3b1a35⟩,
⟨509,0x1b2307c83a01b20c1050826412007002080c0052005,21,0x7090e3c08c03a88b8f01a268d40fe9010010869344730809281c504cc178a813060508c64b1442⟩,
⟨2959,0x1b23d3683e41c00d904c82400c004101e00dc062029010007c03a005,32,0x199419a81980dfb11ea02740350e2a19e6225834103b90a7e3a48d2008cc1dc63c6078b18af316a63bc73a94420a8c04304731a56349a05f0d1f9a3b⟩,
⟨493,0xd9183e41e40c10540264120087,62,0x2d10313048e33cc70c188c3480380870086f60df019ac0350e2a112c1a081dc853f11986a20b130b8f0a8c04303849a350daa68b423c848f117e13684ef09e003fa51080f68a81345e60c0c179413281c508c8080012315e62d4c641a56349a3258c2e8fba024023985ec017c009e003c404807b⟩,
⟨509,0x6c8c4ce0c806082a013809803c01c00820300148080022005,21,0x55702201fc0d1781920378637c5409a2e0bde04ac073834010b00d980be008411cc6320d2b1a4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2959,0x1b2307e83e41e40e106c03041500900438180060011,46,0x7580bb31e223e5c81e9820204e5918b24163223f45dd40fe885a10c40d98808008431906558d2b1a4d11cc05f0027800f1012321c0f68a8134026834cf61a0e2d3259d878e0c9617b06174b988fba024052b403d987d⟩,
⟨565,0xd9183f41f20f207083601820a8048021c0c0030,29,0x890132690011a9a3d346404303741a2f08a811705c78084315e61747dd0120190e2a040958f1c192c2f600079a56349a013c404807b⟩,
⟨2959,0x1b230f807202000ff07903c41d00e106c0324160087,6,0xba998472c8a59188fd9775⟩,
⟨565,0x6c8c1f20f207083601820a8048021c0c0030,31,0x1170d1781fd03782e3c3a28235295a404064381ed150204ac0079a56349a013c404807b33806804d0696992cec3c7064b0bd830ba5cc47dd0120⟩,
⟨565,0x36460f907903601820a8048021c0c0030,52,0x12c155c153048f10b01fc01808dc00bdc061003a91f2345e034478c0f16305e08d4d0099c0341a6828b4c901001086254c6418df2e6261747dd012011cc05f06438a812cec68ecd1a9a2e0bde04ac78e0c9617b0003cd2b1a4d009e202403d81ed⟩,
⟨3716,0x6c8c4ce0f907083641820a8050826012007002080c0052005,14,0x247817303fa06f0a5694d32f044040c511a56349a20245408e75⟩,
⟨565,0x1b2307c83c81820a8048021c0c0030,56,0x23ea67f8bdf96351b800a9804b05571eca123c42c07f0060269482f70184031c01d47e89a2f1d78034478c0f16305e3a1011a9a3f347668d4d1705ef025659d85408f1c20200210c4a98c831be6958d268c962e623ee809008e602f8013c0078809190e01ec5ec01ed⟩,
⟨3716,0x1b23ce883e41e40f107083601900c10580270130090030810406c030014807c022005,25,0xba00e3040d8d371a6b3402685cd069a0b2d3229f074f0192312a6288c641a56349a5cc4c2e88e600ea68bc79c9a35⟩,
⟨3742,0xd91eb1c1fa0f907903c41c20d806803241820b0043818408201f,19,0x1c8c3930f97207a5918b241a00204e68347ff91fa2e4e4040cab1a56349a3258b98985d⟩,
⟨4709,0x6c8c1f80c1033018408203801b00c004e024010007c028005,9,0xa2d04925c843908ba00ea240d80091a4d⟩,
⟨3716,0x6c8c1f20f207883841820a104c024010e06102080d8060029,37,0x6e80e30119cb240e84341a3a78b93926530ba05f0643818e03082398c640f2a1e560440d17870902ee52b4c5788093144534c79c9a3f347668d411b8f38001e3258d2b1a4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<107 then (if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0035006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfe01f803e807c00f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004e009a5388026004b350069a002500490090011c02300450088010c0210041 else 0x17c02f405e00bb017402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab015402a405400a7014c029405200a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a02300458cc434c802280448088010e02180428084010602080408080)) else (if page<4 then 0x1fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d0019e033806680cc03fa032c06500c90190031c0631a89018a03100619a740184030406000bf else (if page<5 then 0x27004dc09b0135026804cc0991a5f026004bc097012d025804ac09501290250049c09301250248048c0910121023e047808e888e0238046cd31811a0232046008b81163508045408a011302240444088010f021c0434086010b021404240840107020c0414d3d972134b0041008181020202040007f80fe else 0x2e805cc0b9017102e027100b7816e02da05b0443016b02d405a40b4016702cc05940b2016302c405840b0015f351005780ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e05180a281441126050c0a10141028004fc09f013d027804ec09d0139))) else (if page<9 then (if page<7 then 0x35e06b80d681ac035606a80d481a8034e06980d281a40ec8068c0d101a10340067c0cf019d0338066c0cd1a6234fc69840cc8198032e06580ca8194032606480c88190031e06380c6818c1d98062c0c501890310061c0c301850308060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb0175 else (if page<8 then 0x3d207a0d3281e703fc07980f281e403c607880f09a7d03c0077c0ef01dd03b86a1c0ed81da03b207600eb81d603aa07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c2038207000df81be037a06f00dd81ba037220180dc1a5c036e06d80da81b4036606c80d881b0 else 0x45e08b8116822c045608a81148228044e089811282240446088810f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a0412081c103020404060808100820003fe07f00fd843b03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b00f581ea)) else (if page<11 then (if page<10 then 0x4e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0234046608c81188230 else 0x5600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc1390271) else (if page<12 then 0x5dc1fc017682ec05d6261417502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b1 else 0x2620cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30794830b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef)))) else (if page<19 then (if page<16 then (if page<14 then 0x6d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d else (if page<15 then 0x74e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e18068838507080e0c1c1038107000dfc1bf037d06f80dec1bd037934b60de01bb837606ea0dd0d30037306e40dc41b8055706de69b01b7036d else 0x7cc0f941f203e307c40f841f003df14c20f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8)) else (if page<17 then 0x84c1094212042308441084210041f083c107420e041b0834106420c0417082c105420a041308241044208040f081c1034206040b081410242040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e7 else (if page<18 then 0x8ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427 else 0x950129c25304a50948128c25104a10940127c24f049c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c08d611a82348468))) else (if page<22 then (if page<20 then 0x9d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a9 else (if page<21 then 0xa4e149844b05250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e9 else 0xace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b42961a670a5614a82948528)) else (if page<24 then (if page<23 then 0xb4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d4d3d05740ae615c82b885700ade15b82b6856c0ad615a82b48568 else 0xbca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a69742de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a7) else (if page<25 then 0xc4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e6 else 0xcca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a03138626))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xd481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dcd3f86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a03338666 else (if page<28 then 0xdc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a5 else 0xe481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e5)) else (if page<30 then 0xec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd83f187350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c3930725 else (if page<31 then 0xf421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa6a303be077b350c1de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d98d2b8765 else 0xfc21f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801ef83de87bc0f761ee83dc87b80f6e1ed83da87b413421eccd3807b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a2))) else (if page<35 then (if page<33 then 0x1048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e2 else (if page<34 then 0x10c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c4130825 else 0x114a229045188a21142228044f889e113a227044d889a1132226044b804f006869b444a889411242244448088f111a2230445888a1112222044388851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c4330865)) else (if page<37 then (if page<36 then 0x11c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230874208c1118022fc45f08bd117822ecd3508ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6 else 0x12442484490091f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608eb11d423a44cd88e811ce239847288e4) else (if page<38 then 0x12c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c4498092f125c24b4496092b125424a44940927124c24944920923 else 0x134c26904d189a21340267c4cf099d133826684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b20963)))) else (if page<46 then (if page<42 then (if page<40 then 0x13cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c271411a89c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7 else (if page<41 then 0x144a28905118a221442288050f8a1e143a287050d8a1a0410286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e7 else 0x14cc29945320a6314c4298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26)) else (if page<44 then (if page<43 then 0x154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a67 else 0x15cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7) else (if page<45 then 0x164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae7 else 0x16cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27))) else (if page<49 then (if page<47 then 0x174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b7117e16da2db05b58b6a16d236385b40b67 else (if page<48 then 0x17ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6 else 0x184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be6)) else (if page<51 then (if page<50 then 0x34ee318062f9a6918bc317462e0c5b18b4316462c0c5718ac315462a0c5318a43144628049d189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c80d2187030dc61b0c35186830cc6190c31186069d46178c2e185a30b06158c2a185230a06138c26 else 0x1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e6a0c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d014669646d61a8118d831ac6350c6918d0319c6330c6518c8318c6310c61) else (if page<52 then 0x19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc5198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c else 0x1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd)))))) else (if page<80 then (if page<66 then (if page<59 then (if page<56 then (if page<54 then 0x1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d else (if page<55 then 0x1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d else 0x1bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88daf1b5c36b46d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e)) else (if page<57 then 0x1c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de0 else (if page<58 then 0x1cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38987128e241c4638887108e20 else 0x1d423a8074f8e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e60))) else (if page<62 then (if page<60 then 0x1dbe3b7876e8edc1db61efc76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd34e23b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7571a821d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea2 else (if page<61 then 0x1e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee0 else 0x1ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f281e4e3c987928f241e463c887908f20)) else (if page<64 then (if page<63 then 0x1f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f61 else 0x1fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e481201f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa1) else (if page<65 then 0x2040407c80f101d2038406c80d10192030405c80b1015202840488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe0 else 0x20c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c8111021)))) else (if page<73 then (if page<69 then (if page<67 then 0x2140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c8311061 else (if page<68 then 0x3da437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a1 else 0x2236446888c9118222e445888a9114222644488889110221e69d8887110d2218442c88511092210441c88311052208440c4d291022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f2202643c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c44384870007b)) else (if page<71 then (if page<70 then 0x22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c else 0x2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c0918022fe08808be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c) else (if page<72 then 0x23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b734b446d88da91b434e446cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d else 0x2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f98b8f23e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db))) else (if page<76 then (if page<74 then 0x24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a else (if page<75 then 0x34bc4a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4990931926224c2498092f925e24ba497092d925a else 0x25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a)) else (if page<78 then (if page<77 then 0x26304c5c98b131526281f80989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da else 0x26b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d1319) else (if page<79 then 0x272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d669989b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad1359 else 0x27ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398))))) else (if page<93 then (if page<86 then (if page<83 then (if page<81 then 0x2828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff1a7927fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed820527b44f6411093d8 else (if page<82 then 0x28a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b1415 else 0x2928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b1455)) else (if page<84 then 0x29a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b1495 else (if page<85 then 0x2a1e5438a86950c2a165428a8495082a0e5418a8295042a0669e0b8e95022a025400a7f9a731b6053f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8d3794f12d4053c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d5 else 0x2a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a889510))) else (if page<89 then (if page<87 then 0x2b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa89550 else (if page<88 then 0x2b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac89590 else 0x2c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d0)) else (if page<91 then (if page<90 then 0x2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e1a6e2c7658e8b1c96382c6e58d8b1a96342c6658c8b189630351658bcb17162d2c5858acb1516292c50589cb1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b089610 else 0x2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f) else (if page<92 then 0x2d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b50969f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f else 0x2e1c5c34b86170b23045c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d0)))) else (if page<100 then (if page<96 then (if page<94 then 0x2ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9297242e465c88b90171f34d65c78b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f else (if page<95 then 0x2f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba91751 else 0x2fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc91791)) else (if page<98 then (if page<97 then 0x3020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d1 else 0x30a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc091811) else (if page<99 then 0x3120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc291851 else 0x31a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc491891))) else (if page<103 then (if page<101 then 0x3220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d1 else (if page<102 then 0x32a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc891911 else 0x3320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca91951)) else (if page<105 then (if page<104 then 0x33a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc91991 else 0x3420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d1) else (if page<106 then 0x34a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a11 else 0xd2b1a5534a8694cd291a51))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6720 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6784 : ∀ i : Fin 6, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6790) : wantedMask i=outRhs i := by
  by_cases hh53 : i<3392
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
      · by_cases hh46 : i<2944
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
          · by_cases hh44 : i<2816
            · by_cases hh43 : i<2752
              · have h := outPg2688 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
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
        · by_cases hh49 : i<3136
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
          · by_cases hh51 : i<3264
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
              · have h := outPg3328 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
  · by_cases hh80 : i<5120
    · by_cases hh66 : i<4224
      · by_cases hh59 : i<3776
        · by_cases hh56 : i<3584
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
        · by_cases hh62 : i<3968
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
          · by_cases hh64 : i<4096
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
              · have h := outPg4160 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
      · by_cases hh73 : i<4672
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
          · by_cases hh71 : i<4544
            · by_cases hh70 : i<4480
              · have h := outPg4416 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
          · by_cases hh78 : i<4992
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
              · have h := outPg5056 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
    · by_cases hh93 : i<5952
      · by_cases hh86 : i<5504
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
          · by_cases hh91 : i<5824
            · by_cases hh90 : i<5760
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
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
      · by_cases hh100 : i<6400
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
        · by_cases hh103 : i<6592
          · by_cases hh101 : i<6464
            · have h := outPg6400 ⟨i-6400,by omega⟩
              rw [show 6400+(i-6400)=i by omega] at h
              exact h
            · by_cases hh102 : i<6528
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
          · by_cases hh105 : i<6720
            · by_cases hh104 : i<6656
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg6656 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
            · by_cases hh106 : i<6784
              · have h := outPg6720 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := outPg6784 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6743, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank61470) j)) : ∀ i<6790, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
