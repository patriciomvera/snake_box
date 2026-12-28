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
    let pair : Nat × Nat := if page<107 then (if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c060201b331a101fc0321204311100807380c032f8501eb04400c307f090107201f0c03019d5b2eab02bb552b4020080501c3041910040430a302bb6858200808070401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d0704042a03061201020c07032d01cb2f8502bb2f091721074920140c041b02a201d920010f040b0803048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020535ad01971c0d04060e070501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,589) else (if page<2 then (0x19d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f1805032d02a530e62f1008396008042eea1b02bb166a40200704028f01cc31d21d192a06082f2011100c0301cc30b6301f30102110300f050410080e03715b30e61f30102140200907180c02070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139061103050800,588) else (0x37241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c04455729070301b42eef02bb68100840201008070b0201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010231c6041721070188060333e5091728030185060333e50642030e7706033c01031c01030c010331c1090b0c21077d0b08032f8502b301e11e080408070136e6052b1421050203db2fb103a3105420180702110e050c140b0d070231880180043d3b050402a5318801800437251c080c090230a40482120e15050333ad01cf111c03090807021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010103ac328a081f0907180811260a0233d973450107071f070230da38780828071107190904049d329c0204081f10200a07101605050e00,544))) else (if page<4 then (0x35b219010e04032d30eb01e8480e010938481007080c0301e0100b0404032d32cf018060220138070232d10180700c0606060301d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270a023192743b18040432c51b03cd0214100807191f0a0236e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e08210903019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a17080302905930a302db481828180709052f8502bb01c1030636ff01080619050431d0018c351f012228280811100b036001900f091820010f080333b62f091728034620080502bb01af14030602bb01c0031d040531bc039f07190c0420082f110a054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e8200204019f300c24040334e825020432ff506b20051f060303c51b0c0c0c050600,580) else (if page<5 then (0x187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a0404019b1c0c1904010512080304b52ebb03a62504182a021311100b0302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e8072218030603028e34e82021010204070237820c2c0202050236ff201803030114070101f931881f1c044537070402a5328804082f202907022f9002f8041f14240f1a080231880180043c011f011b080902028e02a53288045a02010306120107130d0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a040109021809020f038507211c05050915090204b332880c2f1404081d080335a6172a04060e10070201e32fda01c4040810030c1009380206083017080a0710010b1602623707071a1a02040121020f0c010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe090e030501a70a0707020f060334b30198010e380c050700,618) else (0x318a018008391f1806024330df7a064021060331850185241802021c0401170a022ed302a7287a0204183708110a03019d5b30e672020c2f180f0a0a0302a52fc201c41c1f0938040408301f09080e0302eb33ec03300c0a0604049d329c0204081f28110107100b02318a018040200f05035c02fd31d9780f19170a0e09032f9901ed0c740c141c07180905328a260e0c171107091b0901318a01801f221622060230fa2837202011103f0a07111a0c0136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c0441060e07060236da250335040303ad0403082d050301c708111c03050201bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080131b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e060236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435ab06022b15050435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a20170714050700,576)))) else (if page<9 then (if page<7 then (0x30a302a36710190720280803019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b30180030531b87a064017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0234970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b9180e01210f080401b5019d2d2e31de082f18080a0a0301b5019d32b926013007030e090230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0811040330fc019008292f050402850804032d050403860d010219060711080903048631d8180841270b1e10090502e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a1b050d00,585) else (if page<8 then (0x31ca2907107005022ebb02a7287c0408100f30090201fb31861f1c047c060333d23037030302a72ef102d920180709070401cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a01800838040301b401cb31a40f09070506020c072907300917100232b206083809020c070201f92f8502b301804f050333d4371803032f8502b3018040040431b22830081e18020f0803318c0180082f1008083c0801432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f04035a31952020210f30070333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f320700804024331d9021c1f061a0a080302bd01ca2d2ec602b524201807092f200901072b100101805b150c030917070236e6240c14040236da301d0328050103ad30ce3017100801a0070230a502f160123e050201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f24050900,629) else (0x31865b20081c05032ef102954420180703190803318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db16422819060202f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050202e8338e10402015010b07090201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f050700,526))) else (if page<11 then (if page<10 then (0x33fb42027c30080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f5c050700,596) else (0x1895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c0211707040301c01722030401c0201801060f020808001e01030e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e0a07013801021801020801023e01031e01030e020803010401011e0102300103101002020e0102380103180802030133fe190305074101070800,461)) else (if page<12 then (0x35ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d0134880180570a18170601328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060204b52ef102d9011f1f12432306070b0231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f3806025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160a10080336d7010803910f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a09080800,640) else (0x2f9f10043d01c40c100e01090709120509120d0909271f15023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c14210602049d2f9d02ff02040834041c05170b022eea1b02bb166a1f41070330a102bb018040201018080800,568))))) else (if page<19 then (if page<16 then (if page<14 then (0x33ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e0807060132a2382012020b090806090131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050210100202180840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486739080700,447) else (if page<15 then (0x36b867020130010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a070102e930a302ea201907393808033192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060204b531a51c0401851728070230a403e3380710050201c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f060102bf01af30200a080d07012f8602b277094044060235ab08072d04010502070203100c024330df7a064f1101170803049d329c06084304110107100a0301f90c33090107070203040c0b0201c12e0907050a0a0700,504) else (0x2bd60120a020109070232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104920b0200,517))) else (if page<17 then (0x18060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c020230a302b31f180306010703071e081927380f0804120101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c0309380c0800,440) else (if page<18 then (0x31c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c0301018001032001031001030208020204043803014001021001020220020108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a0711060310010302010331910198283f0a070808010e020f0c000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0e0800,411) else (0x2f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a2705011a02d917090111060703061f3b260d0132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e12001850c100500,535)))) else (if page<22 then (if page<20 then (0x32a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b022f8502bb17070a0707021707211227300e036e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b394744040201c00f020601c10e3003061b0602338b01802011040430df03d10408070c060236eb3c03090705022004020202a5328a480f05040810030902379c041701020c110700,515) else (if page<21 then (0x1e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903032f32fb0a0e0220180712160a031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa070920110500,473) else (0x31d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288018302023c010238080202040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507022d31ba4e01f101af3d0408070203100c0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a01038c0441060e07060250741c1f030e20100f0a27241c0d0301c0011f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b230309130209140b00,469))) else (if page<24 then (if page<23 then (0x38082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f090810070202bd32f518091719080107180f111f11080809110120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e08012d31fe08029d07070139011707030e0b250116031f130201a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180150200,485) else (0x2eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f2106905022eef02d21107060317614809012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a2909012f30ff01c03f0908100858090233cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f1012060742060330fa5f2020213f0a0718090130a303a317086110060118050203161f090701028e028f2ef02d02e3031b04070a490201030612100230fa01a20204183f0a0710080a0131e120018503023288010431db047c030201f7319f38060e70060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d906610402404020170400,536)) else (if page<25 then (0x1a0070a0720050330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1879180700,527) else (0x30ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232c40180402707050232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e121e190700,445)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x40200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c0201018105010183019a050205020b0d02041305020a10052160120136dd0106039e0106039b1c02011130060134d4350321040136dd0105039f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e03040434c9033f02011b03031a090033ac01a702010180190200,435) else (if page<28 then (0x31ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f091506015930bd028928101602170702100807123e0910141201039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b02710502019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821201b0700,481) else (0x34e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ad01840c171907060201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801032d33ad01fc0c03444c07031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202020e0202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f070136d703221d031e0601028b01c7182011131d0700,476))) else (if page<30 then (0x30ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f30040402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e09070102bd32f20a011b0213050506090803090409073f0a0f140203db2ee902e707211728080a460a0401b532f518091719090e0a16111f1108080f01308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f291f1f1000,546) else (if page<31 then (0x40c02020808100301133810700402338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac4706020927060235ae04080908071805200b0a062020210f010180400b34031e0601019d319101801828440602028e31ad01f0040b09083030011e251c0d0130c0743b141d07180a4c090235f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090132e102c908018841050230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060301f72fd701dd04180e0110091709200809271f100301ef3801c0071110171110200a00,673) else (0x18008020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c030331d028170901071007090903328a01042eef03b30204329c06020432880105020408030331f5031c0407110703064f0a0231ef200a1b031206032f8602ca2029040631d01f200a1e050504080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f0303202002022f890d2a02810810091729090631ba1f060317050831ba1f05010b0f21080809271f0c0201e331ba1f0917091f090916110f0808200f010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e10210400,420)))) else (if page<35 then (if page<33 then (0x36da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c0182718050427041418096706014302a50915202202090d0902270414180a66060131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c40103383b0203254002010180023e030120043c210400,452) else (if page<34 then (0x1c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060135ba044045032120240800,372) else (0x31e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa07311921050234aa0731190810060332fd161a030706090801020904090d023288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710303370920510612060107051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c0204280600,539))) else (if page<37 then (if page<36 then (0x33cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af30190502019d2fac01fd282820081002020b0a1f28100f022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a06035b019d31a9382830302e03070a0234aa070110202009080926200b06070e014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a102069280600,493) else (0x2be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711050433cf0870100807073108012d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c060335aa0809101718060135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721200f290900,409)) else (if page<38 then (0x1f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a75f40290400,405) else (0x2ef102a138080f21073818090231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a18061908011b01db762b4f0f030621090231ff01f00f0918030617080101811e210303432e903601f15f060317091f12073f0d0232c41d02d11809380109080d10300c0234a5021b682117060201ff030607040401ff030904110f060202e833f60810180811070103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080201f731e1091b0420283019090235aa080801b0040335ad023c7f04034330b701a2021c050431907f200819050430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e0109382e0600,533))))) else (if page<46 then (if page<42 then (if page<40 then (0x19d32b810180403180a1503031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e780401018858338e104011500701339f1d1040110f09070201f00f03020438060132ac0180471831050134aa0731191809273008012d32ab01ff1809170a370f210a025b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e2819300900,520) else (if page<41 then (0x780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c622154004011004020202023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f3010310600,416) else (0x2bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c0709070207051a0201160703110b0203600d0131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a090318019f06182307170118090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090504019d2fd901f807180702011f01110607120e0201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c13707212104330700,616))) else (if page<44 then (if page<43 then (0x32f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080331d94e0201fa020518071e021d2b0c0435901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c060020634881810306920060201f8030413020a02041c01370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b0603019d2fb42501f80703150722090431b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c1060360800,514) else (0x35ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d09012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070234a20f31482105032d33a901ff080404348821780e0119060334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c140a370900,526)) else (if page<45 then (0x32fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e110a0132a4200180410f0f050c08010230fd02cc06085719070303f17130cd3c1818103f080201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa1030481131370700,543) else (0x338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050234a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d0f20380700,492)))) else (if page<49 then (if page<47 then (0x5a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea401056050131b001d9070907030c0a4c0901020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901863a0500,534) else (if page<48 then (0x30f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e48080134aa0731192105022f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301041c200301019d329b096c040230a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e010182050101803d0200,565) else (0x1ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070203041e1a11050301c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f09040557090111070702173006022f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207110e021721060307029d071f19071a0f51400a00,523))) else (if page<51 then (if page<50 then (0x38131a20711080821170f0a270b0201b630a102db275019060233cd0c2f410711081f08012d31bc6f01fb04211750131d0a0101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d001050008018732cf01ff11070719070130850386202048050234cc0c0c0c040201b401b531bd04070111081720090809260e0335af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af018912030335af0197020401ff180414040201ff0903150f050234e04b027c071e0e0c080102ea0408090d0b0303092110440c022d32ab335301ff0513095710250b0c0131fa1937091f050234a506780718050333d85101930418050233ef070204019e32a929061f050333d10197071104022f8502b3018040040334a506780e040434a70183071a0f08410700,560) else (0x7071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c020208180202101060030101fc0408090d03170a175f0a0132f93d180657050101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040201b401b531c10701111f070501b401cb31ab0701100917300904029001cb31d707010908071828080a0c0301b401b531c10701110718201109260c0235d80677030331cd02830816401a200702021e0202041c0202081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f30391f410900,486)) else (if page<52 then (0x4031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103080202450400,362) else (0x5b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002022d339b1f09170a181808052d339b1f200a18021616110f0b021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f020332f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a40390502338440370228480600,424))))))) else (if page<80 then (if page<66 then (if page<59 then (if page<56 then (if page<54 then (0x30b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e030231bd46019a1f091e06065b31bb46019a1f020502040b0f1a053b12024c110001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d701870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f508780f040233cf06027e040335aa0104038c010433d50277030432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d41301860110490600,412) else (if page<55 then (0x20010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea10572e4c0700,519) else (0x1f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e010905032d31cd01ed060e050401ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e03012001031008784d0400,409))) else (if page<57 then (0x2d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d101890303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d71810030203510700,395) else (if page<58 then (0x1b533a567030334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070906012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e0180540300,390) else (0x31a101fc0318295b06026020020234cc0103041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f01590600,397)))) else (if page<62 then (if page<60 then (0x1503020401070a260a090201f91f06031a1e010936090102b0090511070238030206350b0101e007180c040501e01f0903082d0f070207070a07111917070803080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060334aa08090709170a26080301a001901f090f19100f08031f05010b0f0a180e0803011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07026020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e105d0400,556) else (if page<61 then (0x40c0202080810030131c201890f6104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e11030604072d080302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e11090404300937600a00,531) else (0x180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301043c020208380202103040030120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e10610400,347))) else (if page<64 then (if page<63 then (0x34b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020235aa010403940701080401100402020202046904006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a00,406) else (0x34d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f6204028040134aa073119211606012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be09403108700800,407)) else (if page<65 then (0x35aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de20040230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e1008013395201110120f78070001800101020602770400018001012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff730200,484) else (0x3ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e02203207012eef039d022604012eef02da400823050101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f07020117020f0828060309030418081117070301e9070907080b060101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e0100807030186060001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238467b0600,476))))) else (if page<73 then (if page<69 then (if page<67 then (0x1a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c201860200,518) else (if page<68 then (0x34aa0731190f05030a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10060418020b15081007080803200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280101870e00,467) else (0x10090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020502a407110818050501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041040407070a0706030807111801020c0d022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac2237030402cb0e1802170918070402d9082003050708090729050609100f110810060402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a080134aa07311908100901870800,509))) else (if page<71 then (if page<70 then (0x1cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10619100f0a01870700,511) else (0x32a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c9010760019807111038060301c801070185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f0524050302cb07070a0e020f082109030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a20137040502b00106071a1a0717080302cd040701090f181110090301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701061201870e00,415)) else (if page<72 then (0x338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807032d32f901df030501af30020502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f05036e01fa0306152021070301c0031d031b050301c00f11070404241f0104170503266401c0071110170a0805266401c0071110170703071001180d010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e030401bd061a0a17010513080101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c142805021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c907082907101201870800,506) else (0x1980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d0803041108022901f807071a01100f3109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070132b32801c8010d010907090f0a032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201f709190f0818060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df1108072201870900,513)))) else (if page<76 then (if page<74 then (0x2d32d901e007090b0422080201a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e050502c42807030d050301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070231fe02a5070701190f1127090230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d100f030601880700,592) else (if page<75 then (0x1f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c0301103002022010020238081003014004020202020c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072101880700,442) else (0x2d02bf043a04051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c0440030120023e03012001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c0303063807010402a606022e0504032b01ff060c0f1502052e0a01030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c0311018c0800,418))) else (if page<78 then (if page<77 then (0x1c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d0901028003050c0420110311090201c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310010302043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e060402ca0711101a011d0704019f1e2a17010908018e0800,460) else (0x206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d92117030302d90818081005031001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a091801900600,452)) else (if page<79 then (0x2cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b050301f30c0907141d060234a6040711090f08111f090140010310021e030101f00f03060734060240010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a071801910700,427) else (0x1bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d09020705160601110f1e080201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e0501940600,421)))))) else (if page<93 then (if page<86 then (if page<83 then (if page<81 then (0x400103200206030134a6041844040201bb061f011e0502018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102cd040701090807181110080b0102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030103c00102081010030133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c10070102ca0106051c01110a04060c0b0302b10106380a070a060a0901071101060a380901960800,456) else (if page<82 then (0x5b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b0030407290502338e010332fe10180302338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e0308080102bc1d020301e1071110380502338e18020302bd10080729050201e1030c1504030d28080202cd1b1d030202d90f12030302a8071110190701170802018b01c02602171110070202d9210e030302d928020430d60a0e021e0a07090701990a00,421) else (0x10010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d01f014001990500,410))) else (if page<84 then (0x19d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c030809270601019c040709110b0c24080140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d0602018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b019b0600,450) else (if page<85 then (0x20100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f0302040830070134a6040809070603080f090233ca0418050103080708210a0102cb07110e0217061b0801018b01c31c2003060602018b01c03f06031806014f3c01c30319051b07031d02cd0408090d1a07031d02cd040809101711080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050229273a01c3040810200a090301c11e20030533ca060810061a050507100a0121171803024e01fd3f051305021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208020201fe01060b0d2307180801018b01c03f05040811070140010302100202080810019f0400,468) else (0x7062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f10202200802020206020204043801a10400,390)))) else (if page<89 then (if page<87 then (0x30100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a070707090101f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028070301a60800,420) else (if page<88 then (0x5b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090f060102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e040030208380801a90400,412) else (0x1fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a407094001a90500,414))) else (if page<91 then (if page<90 then (0x20408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f0504191f060101f00f03061b050232b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c0602040809100b040811080132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f09182001ae0600,502) else (0x2b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201f901050107110d16080201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb300709040102060801b10400,423)) else (if page<92 then (0x3030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a07070220080101f807050c11050202b0071110040332ab01f807070a0709011f090102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b107210f1201b70700,493) else (0x2200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e020210102001b90400,483))))) else (if page<100 then (if page<96 then (if page<94 then (0x8010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e0217070101ff0301180c050201fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c020208083001bf0400,385) else (if page<95 then (0x1e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c6080010010208010204200201201001c50300,323) else (0x2021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8102001c90500,356))) else (if page<98 then (if page<97 then (0x20201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e030110041c01d10400,344) else (0x41002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040201db0400,337)) else (if page<99 then (0x1f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300081001e50300,305) else (0x1d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb02910200,278)))) else (if page<103 then (if page<101 then (0x1af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d602b70200,280) else (if page<102 then (0x18602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b302dd0200,280) else (0x18c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a40101019c010101930389020001930101018f010101870381020034d80101019901010195010101910101018d0101018902ff0200,276))) else (if page<105 then (if page<104 then (0x5501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a70200019003a10200,226) else (0x2203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a03cf0200,218)) else (if page<106 then (0x2b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012603fb0200,271) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d36cf0200,30)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6790 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6790, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨770,0x36460f907903c41c20c105082601200870308104060029,27,0x68e418117561d7c3a2c5dd876d02e41ce446e872403043d28a6c14fe31a26378c871a8534f86230481082400ec69787ac000f⟩,
⟨207,0x36479ba13388a41d00c806082a0142098048021c0f00700308104060029,38,0xc42121a19f03e0839984b034de1c9068b14d3034e0bf8067819e31c864387ec818700ec06682dd88752d4e063c48118f71534129c3041a5e34c869743048132001e6a14d3e0824⟩,
⟨423,0x6c8f34809c04c01e00e006902080dc064030014809c030005,7,0x1c0c1c205d3022a02104810187⟩,
⟨207,0x1b2307c83c81b00c1054024010e030,63,0x10007ba0cd8012814786da8f6a1aee378090b965f019e68c0cf79a3c34725b28c959760311832ac0cd076d34d46990d2e84b00e48534c0d38873062401d80c390300c1216ecc7204a70c1004c841208752d4e063cd2f0f58120463dcd429a7c001e2a68c2f830213ba43fc88008b01fb23fa065d0bf2⟩,
⟨207,0xd9183e41e40c1054024010e030,55,0x59e4d1e0e1a0eae0ad864480980e661d981c202fe1918033c39214d3034e62b02539a5d0eda1820304887510e604c8b538a9a30be0c08189018f00ec69787ac09dd20600210c6218f7321c6a14d3e0cba31183f647f40902030e22c00078824195644005f910ff⟩,
⟨423,0xcdd65dc23009e04e026012003801b80a4040005,6,0x16681150c1001d82e09a5e⟩,
⟨770,0xdebe9bc4ce0e1064030414204d02080a4020005,12,0x8d801201ab81511a2e250004218d131ee061c54d16a7⟩,
⟨770,0xd91e9bc4ce0fd07c83c81e20e106c03041740a10438104052010,30,0xc0b17772e1661f091092202cc44860bd203021b3e5d3cc56000f350a69f06559a6c347e68e4cf29a46347467bcd181a3c2d945a9cc461760⟩,
⟨900,0x6f5f5920e1060828410007d01f00f00760380190090020005,7,0x1c9423f87360e0238cc0c294fe⟩,
⟨770,0x1b2313383e41e40e106082a0120087,39,0x7900ed0d171c7a5ec4c111814060441541c21a6f147a2e80d3609ed34c2069ca6c14fe31a26a14d3e0fd91fd024080c3800f1048440087f89f913ee281c25384f1019e22c05f90a9a⟩,
⟨770,0xd9183e41e40c1054024010e060,21,0xe95026a19443041a5e30bc0c0879e000f31a26a14d3e0cba1048440087f84a709e2033c4580bf2⟩,
⟨900,0x33759a308e03841820a103901840b205602080f005c02c00c805002000a,11,0xeac710853d0c261c90741847f29fc2090d2f0661⟩,
⟨2269,0x36460fd07c83c81e20c105082601200870308104062029,46,0x2a18e2211d038e0636105a206027e474a866108fa16a47bb05540b7c0b3403b0151153463dcb53985f0708157c4810187026804d4c68882402201820d2f0f5834b8129c46b88da09e227dcc6f1a8534f8021065d000f⟩,
⟨207,0x6c8c1f20f206082a0120087,80,0x6383b3cb2992fc261247c087c16050dac4b2429c84220e220f6482a88dd1f103dc07b099ba1eec68e8d1c9a3e08fa1550b6505a90b8216f80a896a715342828c2f838435023fc42e48e950abe0b3409a01350220182003b1a5e1eb00c08d2e04a711ae23682788a0713ee27e406790ff195c32ac412110001086344c6f18f7350a69f065d176031183f647f4090217e4061c458000f⟩,
⟨770,0xd9183e41e40f106082641220870300104060029,56,0x2a40424ccf0198f333616342d88e1b34dc3ac468c1a8130060e687f8925c0abe5ad40b501110e721d8437887260fc269745dd1a6420aa0e748d1147628da3a54887925d22ea442888991b121b44d60b7f0084350a69f0bb0188c1204061c007939c15345a9c79e0cba⟩,
⟨1421,0x26712503f41f20f207883a01c20d906082c0140021,7,0x6778413982f2e7654b0bb016a7⟩,
⟨2269,0x8003e41e40e106c830416e0b004f824410e021,4,0x33bc209c8991505⟩,
⟨2525,0x1babd36899c1f80f907883a01c20d906082f013a091043820009003c,23,0x4fcc872952925b244a46cf8daf175e4170a8d9a6f29da3ac468b0d1a2ec04e709d913772f623ec49b596a7⟩,
⟨1421,0x36479ba07c83c81e20e1060824410e06002080c0052021,32,0x17683fd47f9839a13ba3ec49b587ef11ba163441307dd0f8e0210bb0139c26ee6990d2e860902943a54775988c2d4e003c54d0f3c19746a14d3e0302⟩,
⟨3180,0x13389281fa0f907903c41d00e106c83041600a0,8,0x33bc5480c17973b2a585cc0b7f1760⟩,
⟨3212,0x1b23cd203581a80c804e02600fa05801e00e006e0300148080030005,15,0x69bc68b0e3d073405a82af85d3022a0210d429a7c030e6990d2e8609⟩,
⟨1421,0x1b2307c83c81c20c1054021c0c0030,43,0x3c9ca769a1b301e60bccf119df33bc5470a6f0c8c17741d8482a8c6c0b1a69780e7014a2f626088c0a0e9526ee4ec8775800f350a69f0bb0188c12044e7054d16a71e7832e818100cf11603f647f40bf2⟩,
⟨3199,0x1b2308003e41e20e8070036016e0b0050024410e06002080dc060029,9,0x39d34c84508d2e9a3d18fe5b28042000f⟩,
⟨4351,0x24a08003801a00c105b82c014009f048822010e021,6,0xcf0999c104e4908a8490f3⟩,
⟨4352,0x34dd9d110e04001a00c105b82c014009d048822010e021,5,0x16ac104e4240cef1999⟩,
⟨4701,0x34dd9d113387002000f9074036c1a00c105e02c014009d048822010e021,13,0x12b527e666c096c15293334581484816ac26de209c88016a7⟩,
⟨4351,0x34dd9d113383e41e40f107403801ac0d40648304140098048821c082021,27,0x5e0894690c721fa59d8894924434606674cf719e633c26788cf0125d300644003f790ff104c32e8bb0139c2d4e61789d390dc⟩,
⟨4701,0x34dd9d110e04001fe0e006803041700b00500244110087,5,0x163d2a424244cef1999⟩,
⟨5403,0x6eac4ce24a07c83a017a0a0048822010e07e01e00e0060020,5,0x757212e5cc854d16a7⟩,
⟨3199,0x1b2307c83c81e20e006082801220870300104060029,47,0x43f0b4f92442d9e6674d1d99e233c05484a8d99d324ba5b40b5a875b0ec243fc86e13a72f565ea41ce9a6434ba2ee83049055029450a074a8c7f2dfc0210007990e350a69f0bb0188c12044e7054d16a71e7832e81810f36⟩,
⟨4688,0xd9184001f20f207883601920b805b82c0122087,14,0xc3692252f04494c910967633de68bcd1e12502d9462309d390dc⟩,
⟨4701,0x364621c07e83e41e40f1068030416e0b0,9,0x186d2d9a61f0b5e9676347268b4bb0188c⟩,
⟨5403,0x8003f41e20e8072836c1a00b0,5,0x1a30349059d8c22187c⟩,
⟨5420,0x36460fd07c83c81e20c906082dc122087,20,0x2728431cd1819ef33ca68f0d1d16cb2a36600c92e988c274e4370bd497ab24a04e70bb016fe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6790,0x1b2312508702000ff07c83c81e20d005b82c00fc03c01c00dc060020,8,0x30fe61d83ab9677347268b4d3e188c⟩,
⟨6791,0x364624a10e83fc1f80f907a83c81e20db05f02f016e09a,7,0x5aa8c36948a30fe5a7cd1f9a4b⟩,
⟨770,0xd9183e41e40c1054021c0c0030,77,0x169a21f8582c91c98762c4459d8b3b915434606648ccf1a3c347c1d5cd4394b83496674cd430e971cbe38acb68016a0eb61d8482a952c30185eacbd48e9524a043709d39a6e073a69a85dd9a640ba61754099049126ce4db06568cae104831fcd2f0f3a1e6c61782c683022d4e2a6879e16fe0108003cc871a8534f832e8bb0188c120422c05f9052e2738033c7ec8fe8⟩,
⟨332,0x364610007c83a01c20c805c02d81600a0048821c0e006102080d8060029,29,0x10ea333c1088b71001c1d6205301aa81100cd03ffc74a860934de0708d2e81dc152a40c004218d1030e444c7ec819e31ee6a14d3e000f⟩,
⟨1421,0x3f20f907883a01c20c105b824410e036,25,0x17e02d984b9453994de2d385480b099676227443a8d1819e333246760ccf1a3c347468e4d1f16fe2ec04e709d91377⟩,
⟨3199,0x2000f907903841b20c105b82c01300910438184082021,6,0x304872411ba189c3950f58⟩,
⟨4701,0x6c8c3f00fd07c83c81e20dc068030416e0b0,6,0xb2e16cb24ba5cc0bb0188c⟩,
⟨6791,0xdd5e69043810007883841b20c105f02e01300910438184040018,12,0x22a0f30a6f04222caa43a8cef1999001e4e707ab9377⟩,
⟨332,0x36460f907903841900c1048821c0e006102080d8060029,37,0x169f14e65b3cb6807330e4844c8ce99a8717c22ee83b6905524ba04d40bb8c7f1ea03a54b5c858d0298003cc689a8534f82408d2f0f582764444c9bb939c31185d807ec96fe⟩,
⟨6792,0xd3767441fa0f907883a01b00d006082c014009f,5,0x163829fe5988a9518ac⟩,
⟨6793,0x43810007e03e41e20e807083601700b00500274122087,10,0xb0c96ec2cec44ac8949a39345a688cccc93b2⟩,
⟨5853,0x6c8f4dd9d1cdd08743f00f907903c41c20d806082741300910470078038018,22,0xcda12f6346454482e814ed2cee600cc3b981a2dd85bc0b6e982e2dfc5d80c46139c27641c9030499b5⟩,
⟨5853,0x1b23d3703e41e40f107083601820910438184082021,27,0x53fca90112b33c66678d1f16dd35126a20879872429bc182440b07d90c4e1bf03951a5e1eb04ec8889937727386230bb016fe⟩,
⟨5426,0x36460fd07c83c41d00e106c0304122087,26,0xa7892e525d843a8b269992333c59dcb1c174f347268f8b7c9662203454c8bab152a2e6062b081816fe2ec04e709d91377⟩,
⟨5853,0x6c8f4dc0f907903c41c20d8060824410e06102080e006e030,27,0x5378972952021d4678ccc9199e2c685f80d1f16622dd861fcc36966f17c21d843b695322dba5bf8d3e176031184e709d91377⟩,
⟨6794,0x6eac1fa0f907b83c41d00e706e03401820b00308178082037,11,0x6918bad9a2e208c59dc5699885310e403065d1760⟩,
⟨2049,0x3757a6ece883f41f20f207883a01ce0e106c8304122087030810406e021,28,0xba04bd8c1799b4337468e4d1f16fb351443cc392060910021f6431386fc0e5469787ac13b222264ddc9ce17602dfc3d407a898ac⟩,
⟨6795,0x6eaf4dd9d1cd183f41f20f707883a01ce0e106f0370182091043818408203801b80c0040018,33,0x5d325ec43cc38194b4348c66d0cdd07240ecc5be4d171a32156c1d28765967720b86a28c429887321c6a14d2f0f582764444c9bb939c2ec05bf8c561730⟩,
⟨2049,0x6c8f4dc0fd07c83c81e20e1060824410e06102080dc060029,40,0x2c9a4bb0b3b965521d468c0d2319e3333c68f0d1d1a39347c5becd45813502ee2004c36965c2e6062b07ab93b21ea03d440e10e952dba2408889937727386230bb016fe31a26a14d3e000f⟩,
⟨6796,0x34dd9d113308702000f107083641820b804f8274122087,7,0x53fcb2a912b33bc66649ce14de⟩,
⟨6797,0x34dd9d107c83c81e20e106c83041300910438184082021,25,0x199c225666c8a7f92f629101740c1799b5351843cc39206090fb2189c37e072a2dfc5d809ce1a5e1eb03d5c7a80f51⟩,
⟨332,0x1b2307c83c81c20c8060824410e0700308104060029,39,0x1740a44182f0e486a1c38a073917c232303b6813502ee6a345dd1055100207087a8982230283a54b6e814c033c003cc6898f7350a69f04811a5e1eb0444c9bb939c31185d807ec96fe⟩,
⟨332,0xd9183e41e40e1060824410e0700308104060029,17,0x188530da59dcb76182e34624dc49b997b102984ddc9d916fe2ec062309ce0fd9⟩,
⟨2049,0x46222408003e41d00d806082dc1600910438184082021,10,0x392060923ae4d58313872a104832e87ac19e3⟩,
⟨3212,0x1bab13388c44480f907883a01b00c1050024410e06102080e0060018,15,0x1c9039c86090eda475c9ab152b19743d6054d19e310025a9c9ce1760⟩,
⟨2049,0x364626707c83c41d00d806403041220870308104060029,41,0xd161b3e0e689ca055f20aa05bc5dd8c8834c8174c2ea811509224d609b3936c191804c84009a30347668f0d1f16ca01086378c871a8534f832e8bb00902030e003c297139c34bc3d6054d16a7⟩,
⟨3212,0x19ba12504001c0099048821c03c01c,6,0x39206f1221e4428b53985f⟩,
⟨5853,0x36460f907903c41c00c8060824410e06102080c0052021,57,0xbc21d7a38cc82e1a6f2d9e3458c0d0e4f073450a864318211d9e44a4878999d336a6788cef1a0c104e207089311772a1243cc82a872434c850a030488160fb207f064607c90fa81bf0395082401085d809ce1a5e1eb0052874a880131185a9c0078a9a30be32e8d429a7c⟩,
⟨6798,0xdd583e41e40f107403801b20c104c824410e06102080c0052020,24,0x7b201c00358c8c060e1ce443a876d20aa46889ac18de31ee6a14bb00902030e003c9ce0f5815345a9cc2f8cba⟩,
⟨6799,0x1babd37674737410007e03c41d00c805b82c0130091043818408203701800a4040018,32,0x245e4b649d685d31f62367c1ec83f01a2c43cc038006b06ae0dd00e38724060e255c39c88750eda415404218de31ee6a144810187001e69783049a64⟩,
⟨1946,0x1b2307c83c81e20e006403041220870308104060029,27,0x1e682ea936726d850a0b981a8f03846a38b6e814a1d2a200400798d1321c6a14d3e176031184e706478f5815345a9cc2f8cba⟩,
⟨2049,0xd3767441f20f207883a01c00d606a0324182098048821c082021,4,0x21fe2090c2f8cba⟩,
⟨332,0x6c8c1f20f206082a010e030,46,0x8999803336a1c90d4307390eb61d843b6880117740708304814a20aa5eacbd4946d1d2a54b092813a70f345a9c54d0c8f30be05307ac03022dfc003cc68990e350a69f065d1760311824084580bf22738033c7ec8fe8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨770,0x6c8c1f20f207883841b20c105b827c122087,24,0x30da5f80b6692e52df65378b9916762a4044e88751a39345a6778cc6999922645414b7f176031184e709d91377⟩,
⟨1946,0x1b23cd203581a80c8054027013007d02c010407803701880a4040005,21,0x108147a06b04f70d1634d869bc71e816a0ba60454c7b8187026a6990d2e817731a26a14d3e0902⟩,
⟨2049,0x1bd7d3783200fa06c0330124052005,3,0x8747b48940⟩,
⟨2049,0xd91899c1f80f907883a01c20d906082a013a0910438104062029,38,0x10e8f6112243fd45da057d021028f44f7080103583ec44ee936b29bc63dc0c389f7140e2a68b5397b120aa6990d2e81771d2a6344d429a7c1204003c889937727385d80b7f07c2⟩,
⟨2049,0xd9183e41e40e106082a010e060,44,0x1c660614d378736147a69b04f69a610e4a69783cd08010604415463617b13044605074a8eeb2d4e2a6879e1a8534f832e848101871160003c4fc89f70f8405305f9111326ee4e70067988c2ec03f647f416fe⟩,
⟨1793,0x6f5f4dc0c805b027013008003e818408203e01e00d805c02c0148080028005,20,0x318e0ea812f0701059a01cc09386680cc81bc43049a6f038469740ee0a9500240210c688902⟩,
⟨2525,0x6c8c1f20f107403841b00c105b824410e036,3,0x5b282c69760⟩,
⟨1793,0xd9183e41e40f107083601900c1048821c10006102080f807803601700b0052020,45,0x160622745930d1d1a2f2a406678a6f105c2dc25b90b7416e20e022f0875881100cd03a18741860934de0708d2e894803b82a544ee800f31a26a149d9111326ee4e70bb016fe34d23238d2f0f5820aa54c8c461a7c⟩,
⟨2525,0x36479d012504001f20f207883841b00b8058028013809104381f40c204101e00dc052020,34,0xa8912fb2dc866d4ccd999921e643a839306d608441724171053907b20b341aa8e830de218240e11a5d01086344c6f1a8534f8240808a9a5e1eb0003c889988c⟩,
⟨2525,0x36460f907903841b00c1054027010e037,47,0x4b948751992333c68f8bf016342cc45bc07b8100a021a156051e89ee13ba6a047f8855f022a6a1465d0902030e22c000789f70f8405309d9111326ee4e70bb016fe191c69787ac080117e44154a9900cf31183f647f41a7c⟩,
⟨3819,0xd91e74033c0e10640304150098048821c0fa06102080dc062029,33,0xbc234de199868b09ef1704417098210f30e4c17242af85a9059a0d540880e861d0618240de81c234ba0210c689a8534f824080c3800f13f227dc3e10a07⟩,
⟨4351,0x36460f907903c41b00d006082c00fa07402e0104076031,14,0xc36966f30fe4170b310b991f6231ec4fd997e350a69f0c460a07⟩,
⟨4351,0x3647ac8d4de9b41f20f207883601a00c8060828013a09104381f40c204101d80dc062029,22,0x96c8d9e21ca36cc76310ff0b0015f408401ac1a2c69bcc7b9a8534f824080c3800f273827dca6f0a3d⟩,
⟨1793,0x1b2307c83c81c20d80640304150087,53,0x170e2cee59d882e17522dc82f085188eb11d7a38cc87f8185147a2e804f71a641dd666d4d4489dd0e0207f0d428902030e003c4fc89f70f84281c46d08d7029822c09d9111326ee4e70bb016fe191c69787ac080117e44154a9900cf31183f647f41a7c⟩,
⟨1793,0xd9183e41e40e106c0304150087,18,0xc3698852cee5bb0c171a3126e24dcc38096fe2ec062309ce13b21fb23fa09bb80cf⟩,
⟨2525,0x37af9a404e02600fa07403080f00760380120080030005,6,0x29c87110a78174c08a98de⟩,
⟨770,0x3647a6ece8e68c1f20f207883841b20c1048821c10006101f00f007603801b0090040018,40,0x34484c28b28964721e85864b0592d925b043949b589dd23e461b4c3f93f32e644028b7d873b20aa1c9092e83020b1a2a540079a8534f84ec8889937727386230bb016fe34bc3d607a80ba0⟩,
⟨3214,0x7e83e41e20e80708334182091,5,0x1a46345c5d3c9c9939c⟩,
⟨3819,0x3647a9bcd20330138098033018408203e01e00ec0700370120080030005,14,0x7198d9e1c963d842a1816f0ab0157c2e9811531bc6a14d3e0a3d⟩,
⟨4351,0xdd5e9bb3a39a307e83e41ee0f1074039c1c20de06e030413a0910438184082037,23,0x43cc97b072429686918cda19ba0e945be4d171a3220b859dcd451887310a5bf8bb0139c27643d60c561730⟩,
⟨3819,0x36479d1cd183f41f20f207883841b20c1048821c0c204101f00f007603801b8090040018,42,0xb2692ec2cee59548751a30348c678cccf1a3c347468e4d1f16fb21fe3bac6470f9130da5970b9818ac34f84ec87ab8f5103e83d40c1118141d2a69787ac01fc2f62444c9bb939c31185d80b7f000f⟩,
⟨500,0x6c8c1f20f20708304150087,59,0x31387b08d9e190c4b648728580021006b068b1a6f1c7a53780c2879a20aa3bac51e830213dc69900fe01f402ee070809a97b11ea06088c0a0e950e0269787ac080122264ddc9d916fe31a263dcd429a7c2ec0623048101871160003c9ce00cf1fb23fa04fc89f70f84281c0a60bf2⟩,
⟨770,0x4620d806082dc132091,2,0x9ab1358⟩,
⟨1793,0x1b23d646a6f34826712503e41e20e806c030414009104381a00cc06501e00e0064024,17,0x11291b3c0454115010820aa54ac0079a8534f84e70ccf0302347c5b28bb016a7⟩,
⟨1793,0xd9183e41e40d806082a010e060,57,0x13941b3c415402401080ba604549b3870112243d8476d81ac06ae69b85220d1634d427b8d321a5d0c120c08d181a3c347c5b2892806512dfc0210c7b9a8534f85d80c460902030e22c0007939c019e3f647f409f702986978c2f0a9a2d4e617c65d0bf21e6c69bc79c01f4⟩,
⟨1946,0x1b2313381f409203c01c00a4028005,13,0x87300a2042048901ac06ae0210c7b8a9a0abe6a14d3e0187⟩,
⟨2049,0x1b23d4e67404ce0e006402a013c09c03e810407c03c01880a4040005,19,0x1a3076185580d3a14f452209ef1a2c1e6808886f10e4c6974c6f1a8534f824080c38a9a⟩,
⟨3819,0xd9183e41e40c1054026410e060,62,0xac216cd1bc033cc7d88d9e10fc61b41a28343107a08a81928f7f1224044c2be8f611db61e680d6035734dc3458d351a6410024154a3691a2221e44289ac008431ee6478d429a7c2ec0623048101871160003c9ce00cf1fb23fa04fc89f70f84053054d16a730be32e85f91a6f1e7007d074a8701⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨4351,0x1b50d91eb2353610007c83c41d00b7058024410e07202c012406e029,23,0x68bcac416772fdc3780679834506865b348f902061f083d840dd091203580d5c042000f31ee6478d429a7c⟩,
⟨4701,0x36479bacd189282000ba05b82c014009c04c024411008703e815c07803b01c00dc064029,14,0x2c905b115d221843920108211c0454c821a8534f8061c0079a5e⟩,
⟨4701,0x6c8f4dd9bacd1899c4940f907903c41a80c906082e8140098048821c0ae03c01d80e0064029,24,0x218e61fcb2c99ee33ca54a4ccf199b3334666484814de24ba5d80c46139c153469749d390dc20aa54b0b539a7c⟩,
⟨1793,0x6c8c1f20f206082a010e060,64,0xd183b0c2ac069d0a7a174c08a872426ce4db092e8e2b030a4154bd597a92a58345887f9a811fe23b6cd370a4434d427b8d321a5d0c123bac09a8e950e0269bc79d0f381e6c6344c6f1a8534f85d80c460902030e22c0007939c019e3f647f409f913ee1f08505014c34bc617854d16a730be07d065d0bf2⟩,
⟨2049,0x36479d013383801900a804f027013007d030810407c03c01880a4040005,9,0x1a6f024e1bc430488010e4c6974d429a7c⟩,
⟨1943,0xd91e9bb3482290e004001f80f107403801900c105c02a014009e04e02601220870308104062029,23,0x58f48aa152120b81e5c68b1a6410021e6808a800f12044e704fc89f70f84281cb53985f197468c082a9a7c⟩,
⟨1943,0xd9183e41e40d806082a0140087,49,0x122d21c643f496092bb22744b6058d16052a404dbc89394de0f2e4758a9588b014140530d2f0a9a191e1c04c2f125027385bf8d1c9a3a34766678cd719b433c60c08d1f00cf346068f0b6516a730be07d065d0bf231185d807ec8fe8⟩,
⟨2049,0x1bd7d36e6881900c105082600c203e01d80e00640290100050020005,6,0x33305430c1205dc24018d1⟩,
⟨3819,0x1bd7d4de6e849421d06602e816e09c04c024410e06102080f807803b01c00c8040018,7,0x36780b785d60ba6003cc6f1a5e⟩,
⟨4566,0x11801c00dc05202000f806402800a,3,0x16a41668355⟩,
⟨1943,0x6c8c1f20f206c0304150087,56,0x20aa1c449ca053d1dd6174c8eb0724100229104f71a64022a12449b3936c0f2e07f0d180302347868e4d1f16ca24a05bf8042000f31a26378d429a7c2ec0623048108b00a5c4e704fc89f70f8428280a61a5e15345a9cc2f8cba191e1c04067985e03e83f647f40bf2⟩,
⟨2049,0xd91e7401f20f207883801b20c806082641220870308104078029,19,0x1e680888d180de23234d2e800f12044428b53985f2ec041548d1139c26b0623065d1a7c⟩,
⟨2049,0xd9183e41e40c806082a0132087,59,0x4470a9019e2333866385c419a7334c6690cd186f1213604442c0079a063a0d5c68b1a6f1c7a061452209ee34c8200482a91a228ec44288d890da26b05bf80421a8534f85d80c460902030e22c0007939c13f227dc503814c2d4e617c65d0c8f0e02033cc2f01f41fb23fa05f90797⟩,
⟨3213,0xd91e9b44ce0c803e816807803801900a4028005,8,0x34de3458719879a030a6a14d3e0187⟩,
⟨3819,0x1b23d4de9b44940f907903c41c00d90640304138098048821c07c03c01d80e0052020,32,0x1a2c43fcd3781200e484db0a141055191a6a047f885430abe174c08a97603118061c9ce1a5e30bc2a68b53985f026a05dcc689a8534f8003c74a8a44⟩,
⟨2609,0x37ae0e004001f40c205b02c00f8076020,5,0x7b414623a84ca68a44⟩,
⟨2049,0x6c8c1f20f20640304150087,60,0x189c3d846cf0c8622526674cf1152017100c740d60d1634de01c07198c8d1462061482a942826ce53787758a4413dc69900bb81c203f82004b7f18d131ee6a14d3e1760311824080c388b0001e4e704fc89f70f84281c0a60a9a30be32e86478701019e61780fa0fd91fd02fc874a8797⟩,
⟨3819,0xcdd668c49411c08002e816e0b00500270130091044021c0fa06101e00ec040018,8,0xa7a1c90388908e0ba604540079a5e⟩,
⟨4351,0x1a6ece8e6eb34626712504701f20f207883a01a80c906082e8140098048821c0fa06101e00ec040018,18,0x863987f2cae67b8cf29529333c666cccd199921205378775976027385a9c9d390dc⟩,
⟨207,0x36460f90790304150087,43,0x1c4429e85d3022a1c909b3936c21fe27b80bb81c220aa5ea4a36952c100204d474a8797191e1c04b539a5e1414617cc2f01f40f8427dc0a600cf120422c0c460fd91fd032e85f918de31a26a14d3e000f⟩,
⟨1793,0xdeb83e41e40f007483841900c1054026410e05602000c005001d,72,0x1ba2620c22e834205604c8ca84140b2f844d1470d0c20243a58ac4ce0f161e2e6788d1e9a0433e4222444099a8334e6698cd219a30310063800e191e318852605d19a6634ac01e47d50e4f022808147178d1622ec024825391151e083d58a9e175d2dfc6970d2e800f2a201c9837d0e571d3c61247598c38119869b0d379a74019e69b8d3508ce⟩,
⟨1943,0x1b4e07e83e41e40f007483841900c1054027c13208702b0100050025,62,0x8241035261e4c8cc1597c2268a3080bab921d2e5a267078b0f1733c468f4d021a46347e67c8c3c8f91110266a0cd399a63348668c7b78f6b031006380c6800f34e25260b8d8ba3222a3c107ab153c2eba5bf87278e2f2a20395c74f18491d6630e04661a6c34de69d00679a6e34d42338c561730⟩,
⟨2049,0x14a02d012c08e00f,2,0x22c8d6e⟩,
⟨3058,0x1ac8d4d853019805c028012808800c,2,0x1fd8d9e⟩,
⟨1943,0x7e83e41e40f007483841900c105882a013208702000c005001d,70,0xb129a46295c6860d0b90e033743ca077a8f162fba2fc840086ca05600d0807d192a323e62fcc8c801b002c00c83cb8694293001e47d50e4f0228081471791760124003ca8807260df4395c74f0eb3350069c828d0fd3350a1c047389a711a2c129c88a8f0434dc69a84670f562a785d74c248c382dfc6970d2e88cc34d869bcd3a00cf⟩,
⟨3215,0x19908003f01e40e106f03681b00d4050027c138060,8,0x299e3ca078b1a19341c66a0cd299a4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1793,0x3e41e40f007483841900c105882a01380990438100060028,58,0xcdd11e1260860ac82d89d632be00c887190d9031c42a464790540f2e1468d400fd334e46a1438095100e4c1be83789a7934e201e425391151e083d58a9e175d2dfc6970d2e8faa1c9e0814717800f1a2c45d872b8e711d3c61247598c38119869b0d379a74019e69b8d3508ce⟩,
⟨1793,0x1f20f207803a41c20c806082c41500990438100060028,57,0x4011b763f4cc93191f20a86a14c5f98be318800bc28b80941d8c367895b92b927864ba446413ba2c884f989fa07140e0245d81028e571c5e39c4d3c9a711d3c3acc03c8d16001e129c88a8f0434dc69a84670f562a785d74c248c382dfc6970d2e88cc34d869bcd3a00cf⟩,
⟨1793,0xf907903c01d20e106403041500990438100060028,50,0x961987925a6619878b08c8310652b0a809499290e4be4cc719a9336a437486c93f32364461ca1b99e333be677885413bf288c68eccd2944318341c04a4c171b222a3c10d371a6a119c3d58a9e175d30922330d361a6f34e8033c61c16fe⟩,
⟨1943,0x3e41e40e807083201820a804c821c080028,48,0x2ed85550be9962830cc67947928f2811905000d1d1a3929585910a4c9176230e46d461014432870512c30699ae30125b80b74148328945184b7f175d293054f0b8d86801e0869b8d3508ce30922330d361a6f34e83d5861c00cf⟩,
⟨1793,0x3e41e40f007083201820a804c821c080028,50,0x78b0d9e2958526402406f125f266a4cda90dd21b206388d91a85236850dccf199de21504efccd28fd12886306850f0a2c0e021e5c03c91151e085bf8007975d1a2c6974d371a6a119c52607ab153c2e36612461c08cc34d869bcd3a00cf⟩,
⟨1943,0xd91092c15007102c01240600280100044010005,12,0x6c0a9c28d008434dc69a84670eb3119869b0d379a74⟩,
⟨1033,0x36440f907803a41c20c105882a01300870248100060028,46,0xbf4840919e600706f00d9e1c340d0c1c500d6006e035cc8f18d131886a147e887971042123044e80841eac54f00880072040a003c32b860934ba6088c048e4f1c623accd371a6a119c612461c08cc34d869bcd3a0faa⟩,
⟨3215,0x364424b054026012007102480c0050005,18,0x3cb84a71042697003906571c6269b8d3508ce1d6661243049a5d119869b0d379a74⟩,
⟨4072,0x1b2208003c81e00e106c03041700a804c01a009204001800a003a005,42,0xc8c802901360e407630d9e1c343ca078b0f17343830146478fd32a206a1439301260df40210d3886941eac54f003902050cae1824d2e98091c9e38c47599a6e34d42338c248c38119869b0d379a74⟩,
⟨4351,0x1bd7ce8092c3c010007083601400980340154092005,14,0x7920ec61c3408441c80059323c02107ab0072040a195c3049a5d⟩,
⟨4514,0x37adb7cd90e9b849621d0fc04001f20d806b830415007203401680aa050024807c032005,12,0x2d8a1918111803f323201841c8008400e4081432b9a80⟩,
⟨1033,0xf907903c01d20e106082a01300870248100060028,49,0xd9e1e12348070d11a21fa669c8d4290ff343666a4cf199e233bc3060a6f06f10db83fa0d1d8c1a08123ea8b7f000f2eba69c47fe94981eac54f0b8d860934ba6088c048e4f1c623accd371a6a119c612461c08cc34d869bcd3a00cf⟩,
⟨1033,0x7c83c81e00e106082a01300870248100060028,40,0x1e1037806cf00d60f086310d428fd6335c323c25388212dc45ba460304092dfc003cbae9a5c34ba52607ab153c2e366088c048e4f1c623accd371a6a119c612461c08cc34d869bcd3a00cf⟩,
⟨3078,0x6f5f4dd9d008003841b00c105802a013006802a8124080005,16,0xc8c305001f9a1c0db843fc09318d10d2854f0c248c3800e4195c3049a5d⟩,
⟨3215,0x10481600aa04d0220074010005,3,0x9c383809b⟩,
⟨4072,0x37adb7cd90e9bb3a010007c83601ae0c105802a014007203881a00aa04d0248100032005,21,0xc1833bc53788d106f10db8323cc8c83901a400210d2e8eb300e4081432b9a3b1834612461c16fe⟩,
⟨4072,0x3591a9bce803e41e40f0070835c1820a804c01c80d00550248100062005,30,0x37886fa29cc1c987920f17275836787f41a1c180a28787e99a72350a3018b7f1a6c34de5d74d389a6e1eac54f061c060934ba393cc110a2c⟩,
⟨1033,0x1f20f207803841900c1054021c080028,32,0x2e645bc0a930faa1fd068ec60d0a2c08126088c048e4f1c621c04c24971b1d6654f061c16fe001e5d744661a6c1a2c69bcd3a0ffd34dc69a846700cf⟩,
⟨1793,0x1b22d4de7402200e106c03301820b805b82c41320870248104060008,32,0x30124af8a8812d5260666c0cc719b53348668c23287e30fc41fb026f82b00f08145c04a0d9e001e69d0d371a5c289c4d786598cb208ee1a00d2e9175⟩,
⟨4514,0xdd5eb235360f9070837018209903001300820300100044018008,19,0x5b243b09a3b28965adcd0c9a1c1e4835e415a975d289c5204c621a8515345a9c79e0cba⟩,
⟨4688,0xdd5ec8b5379d007c83c81c20c1058826410e0600248104060008,43,0x4f64c0498662a2045c879419d3347c68709f319a433461bbc3f187e20fd8137c26111a2012e03e46e3070122ea5a9c79e16fe001e69d0bae9a6e19745138a4098c431bc6a149af0cb3196411dc3401a5d⟩,
⟨4688,0x3757a9bce803e41e40e106082c41500990438124082030,24,0x122367815d87840e28146426f021b24a001e423b935e001e69b0d379a74019e6970d2e8680289c5204c621a85⟩,
⟨4701,0x6eaf3a026708003e41b00c104c821c09a04902080c0050020,6,0x3c2075034b86974c621a85⟩,
⟨5160,0xce804001c20d806082e016e0b004c821c082021,3,0x1f803f4944e⟩,
⟨1872,0x3757ac807c83841820b0054026410e0600248104060028,26,0x8d1009701f23678253807924ba1d40a1416a71e785bf8007975d34d42338d2e1a5d119869b0d378cba289c5204c6f1a85⟩,
⟨4701,0xcbb04401200610268124082030,3,0x13783c204a7⟩,
⟨5217,0x674043a19006082fc16009d048822010e01e,6,0xb0292d82a02541c38f0726⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5420,0xdd5e9b81f20e907083041600a804c821c0c204d0248104060028,46,0xb4a13c629ae53c4c5615620eda4d40395074d28c22a84448910a21b449745f099ab33366698cd219a32a404ee89df9a4a0bf650dc9f314de0dde1bc40b796fe001e5d74d2e1a5d119832e8340144e29026310c6f1a85⟩,
⟨5426,0xd376688238110070836019a0c105402641200610248104060005,9,0x97057603e428c84de094e01e4d2e144e⟩,
⟨5853,0x67401b00cd05802801320910438184082021,10,0x91592d921e645d037887260df81ca8d2e90da⟩,
⟨6790,0x6c03341600a004f8264122087,6,0xcce1240334c43cc85190da⟩,
⟨6793,0xda76b2353614808e03c81c20d806682e01600a004c824410e06803081680b0049020808003a008,17,0xdd719e643b01a190f6013e37801eb8d211c0e018cd371a0226aa4eb0088800f⟩,
⟨6793,0xdd5ec8b4da0f907903c01d20e106683201820b004c824410e061020808003e01d,38,0xc418fd02eae5c9482a8ec607b20f541ed806b351239fc2a081110e06003cbae8d1634de69d0d388faa31bc6478d428fdb1e823fc47fe9a6e34d468f8d25135527585138a4096fe⟩,
⟨5420,0x1bab07c83c81e00e907083201820a804c821c060028,31,0x4ee89a513e629bc1bc4d448726350c5b74a990d9e2a581d4092818de31886a14b7f000f34d434584671a5d119869b0d379a74019e1024a271481⟩,
⟨6794,0x1b4ed916a6f3a00f907083301820b104c821c0e20680248104060008,38,0x1a20f6b1adc06341fd80a61c84045072385ef00b60d1cc9c991a324c647cc6018bf317c025010207011b3c40c0b7f000f34e869c4d3714812d4e3cf07a08cba0a3411dc3401a5d⟩,
⟨6798,0x6f5f755ac8d4de7401f20e1066830417c099048021c0e204902080c0022008,36,0x13763e0c6bc91721e48674cd1f1a1c334650e026f87eb0fba0ad804b80f932c86378c6216fe001e5d74d2e9a71289c5204d401a7234dc45d4b538f3c1e8214686e30cba⟩,
⟨6799,0xdeb6d3b6439d008003e41e40e106682f81700b7050026412008703881a00a004101b80c0042011,20,0x133e3e0c767905b22e43ca0ce991a3347c6870cd194e62870137c3f59a5d34f252047a09175⟩,
⟨6800,0x3645ac712501c40c004c024810406002000e8044010005,25,0xc95098e35e835e8e42054e1b581eb83d801746430c6c993e31a46308c5f98be056c0248088808415422a6879e051a⟩,
⟨6801,0xdd56a6f3a00f907903a41c20c105882a01320870388124082030,43,0x275082a105b29c00ad88d185fb01221bbc3789a90351e6a386e31a8a0a3401e423b8cb326bc5bf80079a6c34de69d0bae9a5d1ffa033cd3c9a710d005138a408faa350069c8d370a9a2d4e3cf07a08cba⟩,
⟨6802,0x1b4ed90e9bb2ec0cc05402400f0071034018009a0490180080030005,25,0x3441ed635b80c683fb014c390808a0e470bde03f402d993932346498c8f98c0317e62f804a0784094e01e41020d20⟩,
⟨6802,0x369dac808003e41b00cc06082c015009904381c40d004902080c0050020,32,0xede271464c8f6f315861fcb5a8be11128445cd490d201b3c40c00079a5c34ba2330d361a6f34f269c4d371a6a119c1a00b538aa115343cf07a08cba⟩,
⟨6803,0xcd104001c20d806683041700b70580274132087,11,0x584ccd2152027864ee82fd943727cc5378340144e⟩,
⟨6804,0x6c8b58f97612502a01200710300130092041018008003a005,6,0xd4804a700f269b0d379a74⟩,
⟨5420,0x7c83c81e00e907083201820a804c821c060028,48,0x9404b6ccce1605334c668cb2396ac24be445c9d610da0a5c6a503789a931b8c6a48a141a9122ea5a9c79e0f4135003f4cd39152c1f545bf8007975d1a2c6970d2e88cc34d869bcd3a00cf34e269b8d3508ce19741024a271481⟩,
⟨6801,0x6eaf69db21cd104001f20e806c03041400990308134082005,10,0x7b78c4e2dd85d58d1f06ef02de5bf8c6f1a85⟩,
⟨6805,0x37560f907903c01d00e106082a01320870248104060028,40,0xeb42244b7896cc33465bb0bab182e236a68f89aa96dd275854c86cf1a911fb63d043a818de31884940d4296fe001e5d74d2e88cc34d869bcd3a1a711fe23ff4d371a6a119c033ca271481⟩,
⟨6794,0x1baad4de7401f20f207403841820b1054026410e0710340124082030,39,0x3c30b7113340dde1bc4d4a1a8f1b8c6a38d45051a00f211dc6590cb326bc5bf80079a6c34de69d00679a5c34ba69c4340144a289c5204bae9a8034e469b854d11752d4e3cf07a08cba⟩,
⟨3834,0x3e41e40f007083201820a804c821c060028,37,0xefa27586a503789a931b8c6a48a141a8a2d4e3cf07a09a801ace3f4cd391a952a585bf8007975d1a2c6970d2e88cc34d869bcd3a00cf34e269b8d3508ce19741024a271481⟩,
⟨5420,0xd916b1c2380c102c815808203100e8044018005,5,0x6ca01740f7008887c2⟩,
⟨6794,0x6eaf6fdb22d63e6884ce0f907803841820a804c82400d004d0248104062005,36,0x45441547b798ac30fe2c40d1f143729bc1bbc378952c19d80d087ed80fd0128145c28504a700f25bf8d361a6f34e86970d38944e290228b0c6f191e350a2a68b538204⟩,
⟨6798,0x37579a213384001f20d806082641220870268104062028,15,0x1c2882a83dc01360444c5606f1112844280078cba31bc6a1454d16a7⟩,
⟨6799,0xdd5e7401f20e806c030416e0b0050027009a04101d8080022005,11,0x54a8a82905507ba030c08886f134ba6378d428094⟩,
⟨6794,0xdd5edfb64426707c83c01c20c1054026410e04d0248104062028,28,0x347c2c48a1c1437351e3ea8d4504a713d86a38b7f000f2eba69b8d3508ce34b869744661a6c34de69d0a27148114581f0854d16a7⟩,
⟨6798,0x6eaf69db22d6384001f20f206c03041740b7050027c13809904381e80d005a02801240820370188074022008,23,0x417056b11a31cb8397897f152c08ca0a98157808419741f0850398c431bc6478cc29a8522ea02480079505⟩,
⟨6799,0x1ac8d4d84001c20d806082dc13e0870300144092011,4,0x1bc03bc028c0e1a⟩,
⟨6798,0x1babd4de7401f20f207803841820a804e02641200870300124082031,50,0xcef152025fa4c047d50465351c0abcd4795050d883f6c39300920174142805e8543147a2e80253807913d85bf8d361a6f34e85d74d2e0ff11ffa69b8067944e290228b04fc87c231886378d428a9a22ea5a9c79e0cba02221bc4d2e800f⟩,
⟨6794,0x37560f907903c01c20c1054026410e0600248104062028,37,0x4a025b66670b0299a63346591cb56125f222e4eb086d052e351c6a4c6cf1a8a22ea5a9c79e16fe2eba69744661a6c34de69d07f88ffd34dc69a846700cf19745138a408a2c⟩,
⟨6798,0x6f5f645a6dcbb03841980c805402400d006102080f8062005,24,0x15021202bb868c1ae41b201fd8e7f1d06025002e84a700f227b0d36191e3256081068f8d9e34d43458d379a74⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨6802,0xdd5ed3b6421f807c83a41b00c1033018409a041,5,0x1757310631387c18f6b⟩,
⟨6805,0xdd5ed3b645a6dcd103e41c20cc06403041500990438184082031,42,0x6b603fb1cfe3a0c65d806b19c40d10d490de022346a38ccd93bf347c4f987d506ef0de26a4468f820402de3678b7f000f2eba3458d379a7434b869c4d371a6a289c520451609f931bc6478c959a85⟩,
⟨6806,0x1b4ed916b1c4cc24a0a404700d005002480f004001d0088030010005,6,0x1530e8407b002f80888084⟩,
⟨5344,0x1babda709984940f907903a41c20cd06082f01600a804c821c0a004901f00f00760280100044018008,40,0x20b82e64b26068c118e1b5851e905527864f0444894e02a404ee8d4985fb286e4f983789a961f545bf8007975d34ba2330d361a6f34e8033cd371a6a119c1a00a27148131bc6478d428ba0⟩,
⟨6807,0xdd5ec881f20e807083601820b00540280138090030810407803b0140080018005,30,0x5758ad320b8224471315082a0a1c2c75d06c407ba0f6005f00ba022254a8378824034dc69a846718de350a129cd2e1a5d119869b0d379a74⟩,
⟨5344,0xdd5ed381f20f207083341820a804c824010e0610248104062028,50,0x3a50b8620b81c9882a900c2de2527cbab182e2782668cb711a3e277417eca1c13e6352e538004b80f90a320904253807913d85bf8007975d34b869744661a6c34de69d00678cba0d005138a408a2c13f227dc3e10a0731bc6614d428f57⟩,
⟨6808,0x7083341820b004e8264122087,7,0x439496c94e627cc5378a2713ac⟩,
⟨5344,0x6eac1f20f207803841900c1054026410e028,46,0x21104a007b2667082a99a62eac46d4d4481110de26a60d1f072626aa6a189d6052e29c06a547ed8f4135146378d4296fe001e5d7468b1a5d119869b0d379a741fe23ff4d371a6a119c033ca27148114581f0877d0409⟩,
⟨2196,0x1f20f207803841900c1054026410e028,53,0x6f520a8416c2a80558031a3dbc0888726315861fc80516b50de2443444a1117221428f4b538a9a094e3cf0502850a13d21774d400fd334e453804f409f714583be8a408680001e5d74d2e1a5d119869b0d379a74019e69e4d389a6e34d4233865d0409⟩,
⟨3834,0x67402200980480134092030,4,0xf082084d2e1a5d⟩,
⟨5344,0xcd1092823809c04c01c80ac04d02080e803c005,8,0x79e05a004d87030de21fc40880609⟩,
⟨5344,0xdeb83e41e40e907083601820b105402601220870268124082028,62,0x1c80e1a1c563c5c9f593c52d8661fcc3491722ac468eccea99ba336a66e0cdb92fa293c5380b4d138d091022f865916fe010869dcd34975d1ffa69b8d3508ce31bc647832181e92a0a45dcb538f3c040814b8879872605c8044065d015c31a201c800786440c1269744661a6c34de69d00678faa⟩,
⟨6793,0x3645ac7cd1047013809802b0134082005,9,0xe2607b005a004d87030de21fc40880609⟩,
⟨5344,0x6f5c1f20f207083601820b105402601220870268124082028,41,0x16ec3476619ccdb99b625f445bca4f169a29c022f8b7f175d03d254148bb96a71e7843cc39302e4022005700391a890c866344322060919746378d371a6a119c69744661a6c34de69d0067800f⟩,
⟨5344,0x37ae0f907903841b00c105402601220870268124082028,49,0x178127a653a49f59866303a6014b71117222621c7cd1d99d3336a678ccf019de2a405380b7f175d03d254148bb96a71e781c98172011002b801c8a6f1a890c866344322060919746378d371a6a119c69744661a6c34de69d0067800f⟩,
⟨6794,0x1bd707c83c81c20c1054026010e04d0248104060028,47,0x4b7095d0ef829da5448a4f88dd335e602402811323044605074a94e029bc6a248798efa2eba69b8d3508ce3188637832181e92a0a45dcb538f3c0e4c0b900880cba02b86344039000f0c881824d2e88cc34d869bcd3a00cf⟩,
⟨2486,0x6eaf4dc0f907083601820a8050027c13009604701c40c004101800a0040017,4,0x136c16c879e0cba⟩,
⟨6809,0x1b22d6388c42200e106d02f81780b7050027c13a08c02800c0040011,5,0x18092a204af826a19b4⟩,
⟨6810,0x3757b2207c83841820a804c024010e04c0248104060028,68,0x17282f34440905c08b811241a115151d9e35e47d50f281e485b88d0e1a990126027c21114de1d62108c15d84d31c4c17202e19a8f01f2195c74a811b094e07d441096fe2eba69b8d2d9a5c31886378c8f19850c8607a4a82872605c8044003906442d4e3cf00ae18d1350a1824d2e88cc34d869bc0078cba1b3c69d0d3508ce⟩,
⟨6811,0x4001f20f4074839c1b00c105b82c813e087,7,0x6760d1f11de2dea620cacd16fe⟩,
⟨6812,0x37afb4ed9084001f20f407483601820b7059027c10e076027812405e026,6,0x42c899619c43e0cd4d8faa⟩,
⟨6813,0x3e41e80f207403841b40d8066830416e0a004f824410e060,10,0xc0191311df668e4cdd16e92de05b88b7f175d⟩,
⟨2486,0x6eac1f20f207803841b00c105402701300870248104060028,67,0x54a045f0b182d345a70d4e1a9d20141550440809a0138150c1ec0eb11fb638984db05be0b9016ec2e186570e060b3402086f10fe269c47f88ffd34dc637832181e9153454148bb90f31bc03bc09d61a9a1b3c6a2839302e4022001c8322175d2d4e3cf00ae18d1350a1824d2e88cc34d869bc0078cba34d42338d3a00cf⟩,
⟨2486,0x37560f907903c01c20d806082a01300870248104060028,42,0x9b2980333685440d0b9a1c1df03c9077494e629bc26d8bae81e92a0a45dcb538f3c21e61c98172011019740570c688072001e19103049a5d119869b0d3793ac35343678d451a8534e8033cd3508ce⟩,
⟨2486,0x1bab07c83c81e00e106082a01300870248104060028,33,0xee92fb46024c111814136c4eb0d4d0d9e35145a9c3930f3c05c80570c689a852eba69b8d3508ce1974191008800720c1269744661a6c34de69d0067800f⟩,
⟨6812,0x3e41e40f007083601820a804c024010e04d0248104060028,51,0x3ca0b5b94f12a2a41506538c9503d6079c425190c319a0298c6118c0317e6a2877d175d34f2044054d16a71e78020c6b38084001e6a00d390cba29b0134c28d0fd3136c69c4322060934dc69a846704a734b8697441088cc34d869bcd3a00cf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6814,0x37afb4ed916a6f3a00f9070836018209804801c40d004c0248104060005,52,0x31065b6c7c18e2b19c454406bc8f281e485b88d1f1a1c35323ac471303422a0a195c04f842203ce07d415c8144323c6344c6216fe34ee5d74d38807215345a9c79e0083010832e8a6f14d829cc3678d3a04d30a3419103049a6e094e6970d2e8821⟩,
⟨6815,0x37adac707c83c01c20dc06c030414009f04081c40c0041,12,0x1e505adca8a9054194e3254bae9a7934e25a9c79e0cba⟩,
⟨6816,0x66884ce11804c024010007103401300920410180080018005,20,0x40c257000b8bba12d221284e901eb32c46430caa98c2317e0ad808800720c1214682539a5c⟩,
⟨6817,0x6f5b69daf6d6388c02000f907483841b80d805c028013e07103401800ac054028010406e030,14,0xc418f832db6267c715905b2a2054547678f28347c6870d3c9a71⟩,
⟨6817,0xdeb6d3b5edac7ce8092823010007c83a41c20dc06c02f81780b8050027c13009004382000e20680260124082030,31,0x43c487e15102d8a4fb471592b6257c66d0cec19ba35421088d50065703ea190c269851a0c8818242539a5c10422a68b538f3c01066974042000f⟩,
⟨6818,0x34dc11905402000e2068024810406e0300140080022008,12,0x110210643ac02b913a4643016318c132c2633cc67051a⟩,
⟨6816,0x6d3b6440f907803841b00c1054027c13009004381c40d004c0248104060028,49,0xe2b2a204af879419b42dd25b887588e260844195cd509aa003ea190cd511a9f2a0a5bf8d3b975d00e42a68b538f3c0106021065d14de29b053986cf04d30a3419103049a6e094e6970d2e8821353c69a846708cc34d869bcd3a000f⟩,
⟨6812,0x1f20f207803841b00c105402601200870248104060028,56,0x34743c74b5b8d792d92415072a00c701b4329c64a98c132366a88c6701e70e4c6a80d4f14e61b3c6a70818175d34f201c854d16a71e78020c6b38084001e6a00d390cba29b0134c28d0fd3136c69c4322060934dc69a846704a734b8697441088cc34d869bcd3a00cf⟩,
⟨131,0x3e41e40f007083201820a8048021c060028,29,0xeb11dba07bcc110e953538020c8180084001e69744661a6c1ffa3f4cd388d67350069c84db089408123458d379a74019e69b8d3508ce⟩,
⟨6812,0x1bd7da76c884ce0a804e02600e206802b014009e04902080c0050005,40,0x13a23de44cb85541102026804e0f6b0a860f6042d0e260b7c17202dd85c30cae1c0c16680410de21fc4d389a6e34d42338322011000e41824d2e88cc34d869bcd3a0a9a2d4e6344c6f1964⟩,
⟨6814,0x37afb4e07c83c81c20d806082a013009104381c40d00600248104060028,43,0x4d94c0299b42a206864d0e0ef81e483ba4a7314de3538378077810f322ee3498a8293ac0e4c3678172064335146344bae9a6a119c191008800720c1269744661a6c34de69d0067800f26ee5a9c79e0cba⟩,
⟨6816,0x6f5b645ac7ce8099c49411807c83c01c20d8050027c13809804b02380e204902080c0018005,27,0x68e497f96c92a2a39506538c951d6226b41ea0e260b86195c16680410c8640c07fe8644022001c830496a70fe21c0c3789a5d⟩,
⟨6816,0x6f5b645ac7ce8099c4940f907803841b00a004f827013009604701c40d004d0248104060005,12,0xb66a24c8d98d9319c6330d50009b00e418243789a5d⟩,
⟨6817,0xd7b6b1c2000f207083601a80d006082dc13e09104381800ac054,5,0x1131337438ac78b9377⟩,
⟨6818,0x1bd6da76bdb58f9d008c03e41e40f0070836019a0c104f824410e07103401800a004902080c0040019,31,0x416c4eb076f2a2a4150d4f8ef82d6e5f6077e1aa10b86195c16680410c865d74d3c9a710c880440039000f26ee54148bb96a71e7832e887993ac⟩,
⟨6819,0x3645ac708003c81c20dd06c03341820b704f824410e060,8,0x226266e8c048f172fb05f689bb93ac⟩,
⟨6816,0x37adb4ed916a6f3a00f907903c01c20d8060827c138098048821c0e20680300124082030,33,0xab620b626b4a8a9a9f1df06a8cc8618cf35444eb06cf1aa021e645dc6931505001e69dcd3a175d34f269c4d3706440c124ddc54d16a71e7832e83f89a5d⟩,
⟨6816,0x1bd6da76c8b4db9d007c83c81e00e106c032018209c04c024410e0710340180082030,43,0x3c74d0d8e1a347a68e815317570cda646cb6810540a6263386538c950e7216a417102f80e4c6a8038186f10fe20210bae9a7934e269b8d35011000e41824d2e8d1634de69d0007937715345a9c79e0cba⟩,
⟨6820,0x1bd6da76c8b58e1f808003e41c20dd05b82741000710280124060005,11,0x3dbcc3f81d02d864150c0494f129d253b4d3c9a71⟩,
⟨6821,0x1bd6da76b1c3f010007c83601700b704001c40cc0560280124060005,8,0x2dea3950b6681d01f063dac8181a71⟩,
⟨6821,0x1bd6da76c8b58e0f9070836018209f04e824410e07103401800ac0500248104060021,28,0x337468708970f281d9e267c82d96c930fe3dbc7b99aa5354820703ee96fe001e5d74d3c9a7126ee2a68a8291772d4e3cf065d10f3⟩,
⟨6822,0xdeb6ea41f8071034014009a04101f00e0060020,5,0x9d20ede36ec64a9054⟩,
⟨6823,0x6f5b69db22d4de7402300f907803841b00c104f827412208703881a00c004d0248104060019,34,0xcbf995e1788270882d8de02a2a3b3c9d70f281e486a7cb5b94f1354c17202e182cd354a190cd3c9a7134dc19100880072001e4ddc6931a742d4e3cf065d175d⟩,
⟨6824,0x1f20e106c035c18c0c105b827c122087,6,0xcdd141022625440b629177⟩,
⟨6823,0x37adb4ed916a6f3a00f907803841b00c104f827412208703881a00c004d0248104060019,30,0x6788f6b13902714d4f94e91c566aa067983420720016cc8d9961319c6a9c102008434ee69c4d370072001e4ddc6931a742d4e3cf065d175d⟩,
⟨6823,0x37adb4ed916a6f3a00f907903c01c20d8060827c13a09104381c40d00600248104060019,24,0x26ca600ccda1510342e687077c0f241dd26a8c9d60d9e354e43cc8bb950534e85d74d3713772d4e3cf065d14de⟩,
⟨6825,0x6f5b64421108f03e41c20d806082a013a09103881a00c004d0248104060028010007c032005,40,0x11021aac22985841bc03b3c9d704281e503c9071316b729e20e4002d803c354c3480102008434d869bcd3a175d34f269c4d371a6a119c1910088007226ee5a9c2d4873915343cf065d191b⟩,
⟨6814,0x7c83c81e00e106c03201820a80438180060028,53,0x7661774325482a16b71e4853989d60d9e35526430c6f98cf319c632c39c82e20e4c1fc8d539aa0353c5a9c54d0f3c2eba69e465d0644022001c83049a5d119869b00078fd334e2359cd401a72136c22502048d1634de69d00679a6e34d423389bb8083⟩,
⟨6816,0x369db2103881a00c204902080c0032005,11,0xd3c4e909b432366584c670d270cb605706428072⟩,
⟨6823,0x3591a9b08003841b60c105b827c12208703881800a2049,5,0x17da1b3c3ba46900e1a⟩,
⟨6825,0x6b235379a207c83c81c20db06c830413e09104381c80e20680300124082019,24,0x25b84ae8774949f29da537846e86f100820bb80309aa7335e44c8bae864400e4003c9bb96a71e7832e874a8eb1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨131,0x1f20f207803841900c1054021c060028,65,0x17182d7822f8b211091212a489c6ee0dcd1bac692cd1419fd333c685cd0e0f272fb45f0cbf590f61b3c37806900d221c3401840f01aa91d623b74c110e952d4e2a68d4f0f3c35404ddc0419a801ace3f4cd3909b620605d74d388ffd34dc69a865d040900e4182444a1a5d119869b068b08ce34de69d0067800f⟩,
⟨2486,0xd916b1f3a00f907803841b00c105402601200600248104062005,50,0x9eb13eb014a5e04c0496cc2d8a624450496e833c66778a9014de0de2150c7588e262a0a195c0f381f50c866378c689a851fac142851e81ea094e27b0b7f1a6c34de69d0bae9a5c0c8804403049a5d145827e44fb87c215345a9c79e0cba⟩,
⟨6814,0xdd583e41e40e106c030415009f04c024410e080038818009204101f00ec050020,44,0x20b82f10a8a8de014663be07780e2635464eb02e406571b3c0b34020864329c06614c689a852eba69b8d3508ce0c880440039060934ba2330d361a6f34e8033c00793772a0a45dcb5390f3147a2a6879e0cba⟩,
⟨6826,0xdd4e7401f20e106c03041740b7058027c138098048821c0e405b02b015008203e01e00ec064020,27,0x636029d054220a85b24b9817322a406778d1f06a20a864bf439006f12dfc5d7465d01100c12697400793770e9a54148bb90f3⟩,
⟨3837,0x6c8b58f9d008c03e41e40e106c030417409f04c024410e0600248104076031,44,0x278c55d477e96cc1630624497d0a09336a5ba0cf199df33bc5480a6f1aaa1d62389832b80410c865bf8bae8ffd34f269c432200720c1269740078a2c13f227dc3e113772a0a45dcb5390f3147a2a6879e0cba⟩,
⟨6826,0xdd4e74049411907c83841b00c105d02dc16009f04e024410e08003901c4076037,16,0x15565b24b9817322a406778d1f12fd0e405bf8bae93770e9a54148bb90f3⟩,
⟨3837,0x7c83c81c20d806082a013e098048821c0e20600248104062028,49,0xad41f06416c7679172260044b8d1d99d3336a6780cef152029bc6aa8cbf98cb31a23bf4d401a72353c28144f496fe2eba2330d361a6f34e83ff40679a7934e269b8d3508ce145827e43e10a0715344ddca8291772d4e3cf065d10f3⟩,
⟨3837,0x3e41e40f007083601820a804f826010e0600248104062028,50,0x56b0ea920aa4170b5b95151d9e3c9077c0e2635464eb02e406571b3c0b34020864329c06614c689a851fac3bf487991772a0a5d74322011000e41824d2e87c2140e2a68b538f3c19744ddc4db1a6e34d423384661a6c34de69d0067800f⟩,
⟨2486,0x3e41e40f007083601900c1054021c0c0028,61,0xbd520b62840b68100c00c22848a6f066d0d881bc42c40256023428f44c409e91ace3f4cc5c18df32fe6a14c6598d10b520b883930efd26ee14b84db16a715343cf00090ffd34f269c4d371a6a1974191008800720c122250d2e88cc34d834584671a6f34e8033c00789f90f84281c0418409⟩,
⟨3837,0x6b234db9d007803841900a804382000e406102080c4040019,54,0x6c619f81f6266686ff92b019e24b64a7313ac0de23dac6cf03d8040c33745c89a8000ba02801a3820d00c269c8c8d996131b2353cc6f9a850958129cc6718cc3196634428509e91a4e196c0ae015e34d86970d2e9a7134dc69a808800721a2c69bc0078a2c⟩,
⟨131,0xf907903c01c20c806082a010e028,68,0x33684ae8d0e12d929bc3c9c37897da2fd61b5808d0d9e1bc009582d48d201a4438683930061131027a4d5493770a5c359c7e981ef3170637cd428eb131966344c0480503044605074a8a9a136c3cf077e8a070f8427e404180720c88182444a0cba08123ff4d389a6e34ba3458d3508cc119c00480079a6c34de69d0067975d⟩,
⟨495,0x92c2000f907903681b00c1050026410e057,4,0x288646d07388e72⟩,
⟨1033,0x6802801240880300148074022005,17,0x26508aa21e01580324064e0d08c5f98f2323263b001900920024061c1ab8084⟩,
⟨2196,0x1ac8d4de7404960e106c030413206802801240880300148050022005,12,0x122367800b80a6317e00bc204818706ae0210a271a5d⟩,
⟨145,0x33440e106c03341820a004c804401a005,2,0x490091⟩,
⟨2196,0x1ac8d63ea6f3a024b07803841b00c104c81240880300148050022005,14,0x48801c350a36787eb05170a3422500c383570108513848a1a5d⟩,
⟨2486,0x1bab07e01c80e2068028012407c03001780a401c005,9,0xfad13a2274c0d002200870659082a9a85⟩,
⟨6814,0x1bd7da76c874d821d0fc06d82000f9070836817009603881a007c03001780a401c008,10,0x540969d2d9a21f854c8f8306480c9c21c18f7⟩,
⟨6825,0x46022107f83e41e40e106c035c18c096,4,0x282060acc079812⟩,
⟨6814,0x3645ac7d3667404960f907903841b00c104c824010e0710340124060029,61,0x1aa41fca53ccd549a9e350069c84db12b7257211189748985243a52b8b2219d733b46690cd1944327784ee89df8be1347c17eca1b93e627e81d3437786f10db8102428d16fe06ae0210a4c068026924d207fe84a734b869748bb0e571d3c081471301ef30925138bae8eb3001e2df4b8d8ba3⟩,
⟨6814,0xd916b1f3a024b07c83c81e00e106c03041320900438124060029,43,0x675c54093bc2d3e4f9853d16c50de221f854c809206480c9c00e18f7350a3f58d4f1a6a1128081408a11761c4c395c0f784a71d3c6970c24971b1d666974b7f1a742eba061c1ab8084001e5260a270914⟩,
⟨495,0x4960f907903841b00c104c821c0c0057,12,0x2a445118cf19a1934383c300f78e712dfc5d74a4c144e⟩,
⟨6820,0xd916b1c49606802b01400920300148074022005,4,0x40a38982048710⟩,
⟨2302,0x358f9a207c83c81e00e106c03201820a804c824010e07102b0124080030,64,0x1fca63dc4d308fe14ca09bc8f9131630cc5fa4c3f940b28b65b14a799aa9243a45d8acf12b8256e4f0c97494ae2c886768cca99a433463080a2193ba277e68f836886d00bf650dc9f314de29de1bbc3789aa40a34129cd2e16fe0024003cd361a6f34e85d7434a14980d0051389a48914353c30e004180cf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5534,0x6c8b58f9d110488141f20f207083601820b604f826410e060024810005201d,54,0xd1e940f290e40302ca8be121c6308084e944b33c63c5842e8d9e0750256404d809a2a20005cc0602051c9e3a7871306a302221c40b7f175d030e0d5c042144e34d4699054a9a6c34de69d0c7f151422e81b4c34a149804b61d340f78c380d00004800798c5⟩,
⟨5534,0x1b22d63e7441f20f207083601820b604f827013209004381c40d00600248100060029,42,0x2a88e44147a2e042f783a80140024c04c002e0576146825385ce0de056783a6903034bc69840c383570d0007bc61c16a711ee63c4c7918f432386308c74993b31ea0e6454a9a6c34de69d0042000f⟩,
⟨5534,0x1b22d63e7473460f907903841b00c105b027013209004381c40d00600248100060029,41,0x1981ca010c82ca82be10ba0ea004985ae08a01aa4159807f0a3453285ce872409365678c61196531fc63ccc7a98f1073223dc54a903034c269b0d379a74030e0d5c042000f0d2807bc61c0ffd⟩,
⟨6826,0x69bb3a210007c83841b40d806b82e016e0a004f826410e036,6,0x8f98a6523c268f853516c5⟩,
⟨6827,0x1b22d63e7442000f907083681b00b805b828013e09904381a00b40560280124060029,22,0xa2591e127ee33cc18608f735545b14a88180c040a393c74f0e2634d869bcd3a018706ae02100079175⟩,
⟨6826,0x3645ac7ce883e41e40e106c030416e09f04c821c080036,22,0xac98a8033ae58f4b4e13bc1840510c9f411b430126aa8b7f1a6c34de69d0bae944e22ea545061c1505⟩,
⟨6827,0xd916b1f3a20f907903841b00c105b827c13209004381c40d00600248100060029,34,0x5002bb0bde1738c9d98e931846470c7a839935543ac83880e4735563498a8a074d20605bf8d309a6c34de69d0bae83570108003c340144e03de30e0d351a64⟩,
⟨2661,0xd916b1f3a210007c83c81c20da06c03501700b7050026410e036,13,0x186b2b3461fc53294872dc468f853516c5301269b0d379a74⟩,
⟨6828,0x6c8b643ac7ce883e41e40e106c03501820b704c821c0e2068030014008003a01b00c0052008,38,0x42f83241f062760d401a7213042734b2596cd2da03080a231a3314d4678c5bf16b73432685cd0e14c70daa530c786182414ca2a68b7f1a6c34de69d0bae8694293030e0a271a63⟩,
⟨5534,0xd916b1f3a39a307c83c81c20d8060827013209004381c40d00600248100060029,46,0x4cb826d08640af842e84500d520ea003f80933184005cc8918f331ea63c8c78830c073223dcd5602050228393c713051a29942e74757072409366aacacf001234c269b0d379a74030e0d5c042000f0d2807bc61c1348⟩,
⟨2302,0x1ac707c83c81e00e106c03201820a804c824010e0710300124080030,62,0x4d30fe530d663dcc3f839928b62994a799aa9243a45d8690180c1b3c4adc95c0e9e27864ba435794ae2c886690cd199da0e4868f8610144322c24ee89df86d10da050e0a1b93e629bc53bcacf08fe2dfc02100079a6134d869bcd3a175d0d285260a2701ef26922450d351a64353c30e004180cf⟩,
⟨2470,0x1bd7da76c8b58f9d112584001f20f207083601700a004f027013209004381800ac04901b00a404e014,28,0x1f065b3442f8a6a129868700498f0c003829941028e4f094e3898a650b9d1d5c69840c383570108003ca4c1348152a69b0d379a74⟩,
⟨2302,0xd6383e41e40f007083601900c105402641200870300124080030,47,0x4b9896a94ae3346663c95c144322c24ee89df8a6527e850dc9f314ef134c45d4d550a950af20c90193831231ee6a147ed8fd611fc6a787f889141ffa5bf8d361a6f34e8033cbae818706ae020c042000f293051380f78c38⟩,
⟨2470,0x34d824b04801c40ac05402480dc060029012007402800a,21,0x6a00aa20c005230ff331843878c7a18f531e20e6447b83570d283acc488051a094e6970d2e9a64⟩,
⟨5534,0x1af408003e41e40e106c035019a0b7050027c13208703001580a8036,5,0xa6a1e2c5b14a880e2c⟩,
⟨5534,0x1af4d63092c1f20f20708360182099048021c0e206002480c005201d,31,0x66909e917d8239060689f4159e153226986d0020504083374393040902221be8042175d030e003ca2701ef122014682539a5c34ba6990d351a6e⟩,
⟨4637,0xd7a6b181f20f20708360182099048021c0e20600248100060029,57,0x9d3133665887f2905b31846310d5482b3243a45d804a18081b404adc95c13c325d22614a5716443348668c6101443277468f82fd943727cc537837786f10db8567828d09102dfc5d741ab8084001e5260340144e269261245be8ba32e3630e02539a5c34ba6990d351a6e⟩,
⟨4552,0xf907083601aa0cd0620304132087,5,0x146333485f608e4181a⟩,
⟨5534,0x37afaf4d6303e41c20da06c030417409b04c821c0d005602480c0052011,32,0x33ae4ef054093f32d3e29e8b628e2c2390081466e801c012c36808ba80a810fc2a642bc8324064e0c48b7f175d030e0d5c042000f289c69a8d3718f7⟩,
⟨1238,0x3e41e40f007083601900c105402641200870300124080030,49,0x8f714f6157c87090dd29324fb40888ff10d404274a1c13bd0dde66b8cec0fdb09ac520c48c0faa2b3c6310d428fd3243a129c74f1a5c30925c6c7599a5d34c869a8d3708fe26905bf8067975d030e020c0078694293051380f78c38⟩,
⟨1238,0x1f20f207803841b00c806082a01320870300124080030,21,0xbf133c66648ccf1a65342e6870d318f0c3092445426b144e2dfc69b0d379a74019e5d74a4c0c38⟩,
⟨2302,0x6c8b58f9d012583c015009802480c0052005,8,0x36e053871889141d6661243049a5d⟩,
⟨4637,0x6c8747d9d012583c81e00a803401240600290100064022005,9,0x51a09aa3f4cc611a8531ea0e2c0a70084⟩,
⟨4637,0x3643a3ece8092c1e40f005401240600290100064022005,13,0x51b09aa3fd409918c41fe26a147ed8fd41220246048a921d⟩,
⟨4637,0xd1f67404960f207802a013009002480c0052005,7,0x48742538821269069703049a5d⟩,
⟨5534,0x2300cd04001e40e106d036019a0ba050026c122060,2,0x78493ac⟩,
⟨6814,0xc8038419e0b00500244118087,3,0x4ac087b13ae⟩,
⟨6825,0xd6368f846021510808242e010007903841b40d806082e81700a0048821c0e2068030012408003d0180090028008,27,0x27444cb8dbb1bc41b886901a9e013610884aa0017007608106d0159e333a66a4cf119de18302f00007949818704e5cd351a6e⟩,
⟨6826,0x41207301e00e0048014,3,0x153c5230ff3⟩,
⟨6827,0x12588941e40da04c01800ae005,3,0x601411a8e72⟩,
⟨2302,0x67401f20f207803841b00c1054026010e0600248100060029,43,0x6aa47e99aaa1c4e3878d559960350a06dcc7a18f331ea63c8c7898f7029c30687d51397180a300490e8b7d34d469b847f0633022018245d198492e363acca9e1a5d2dfc033cbae818706ae02100078c38⟩,
⟨4637,0x65d80a004d02480c004801f00a0044010005,4,0x317e0acc0530094⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨6825,0x69bb3a223107b038419a0c105c029814009d04d8258074036,8,0x27862dec9f68a83150466d0cec0a95⟩,
⟨6828,0x35919d112584a01f20f007083681b00d7060828013009004381c40c004902200c0052014,46,0x6bd970a2ff46094bab8f241e506910d1f1a1c355253986cf121d0b96174c204851a2d8a45e8253887e152a2a6830406040bca0c901cd814d2dfc6978d309a6c34de5d740c383570108003c34a1498122869b8d351a64⟩,
⟨6829,0x1a6ece8881437c0bf05d02d813c078038815807c03001780a402c00e,10,0x728059520ba217421c94f3152a63f8cb2899c⟩,
⟨6829,0x69bb3a223109483e41c20dc06d035c1820ba056828013a08c03881a00ac05002000f806002f014808402c00e,31,0x6918b129a3a13b05b0cb5a9aad27e6308095b07ce33c666d0cee90302dfc5d74d3898f1350069c8d4298f734dc69a8d3214de0da0526034a0c38⟩,
⟨170,0xd6467442520f907083681b00d706082a014009804801c40d006002b015409204001800a4022005,54,0xbab89d8304c60947941a3e34386ab44b01a6612982df8a7305ae0d52101030205e51b3c172c2e980aa0720024c05304090a346978d309a6c34de5d7434a1498187069c4c8e18c231ea108800b98f206ae02101028114030e6a00d391a8531ee69b8d351a64⟩,
⟨170,0x1b22ce883e41e00e106d03601820a8050026012008703881800b40560248100060029,35,0x104434d0135007e195c3198608094e02a8c67801731ea63c8d5602050228395c7188e9e34bc6984d361a6f34e8061c1ab8084001e1a50a4c0c38122869b8d351a64⟩,
⟨1033,0xdd488c425210006403181820bc05c02a014009f04c024010e071028010006002f00e004401a008,23,0x1010219002e10fc266cb53827420b65414a0d13232a102f84610129b33c66630009000f293030e0c7b98f3⟩,
⟨6828,0x1e008003841b00cf066828013e060,3,0x3c94a8697cf⟩,
⟨6829,0xd64674429c0ce03881780a004a01d00bc02200d,8,0x880265c2030de034d869bcd351a64⟩,
⟨1033,0xdd484a42000e106c033c19a0c806303041780b8054028013e098048021c0e2060028010006002f00e004401a008,3,0x6870d560409⟩,
⟨1033,0x36459d107c83841b40d806403041500a004c024010e07103401800b60490220100060029,70,0xc1589d83012088c5f686d7257c6918d1d9a3f33c666d0d0c1a19342e687079214e61d5c1024be79aad12b22530049842219e6005c18616fe2eba0d5cd3c9a710764021036406cf0d9a1afc31986db0d5e526034a0710325863c46cf00a631e4129c7590110030e6a00d391a8531ee05382fa0c3834c269b0d379a74001e69b8d351a64⟩,
⟨1033,0x1b22ce883e41c20da06c03201820a8050026012008703881a00c005b0248100060029,66,0xb220c200f9c678c4c11a4a12c65c90bee973012b841507d68fb113a2274c12a0f5b05600aec103009f08123678cb018c2014c6554c5c18f331ea63c8c7898f716fc1b6c0a70110094e1afc35785f407643ac838816fe00246984d361a6f34e85d740c383570108003c34a14981870698c7fe9a7934e269b8d351a64⟩,
⟨170,0xd9167441f20f007083681b00c806082a0140098048021c0e20600248100060029,9,0xe41015438c42048c38122869b8d351a64⟩,
⟨170,0x6c8b3a20f907803841b00c806082a0140098048021c0e20600248100060029,29,0xe260cae0b6805798cf31ea0538319849b022a181c40f94ef2a283ac40551a5e34c269b0d379a7406ae02100078c38122869b8d351a64⟩,
⟨170,0x36459d107c83c01c20d806403041500a004c024010e0600248100060029,62,0x6c68fb12edc20f47bf99fc33ec67a47b59aa929cc217c2e9894c0124024c211001c1b3c081405416c522f4129cc090e3110fc2da02bc8a950c1017c42f286070be80c90189039b029c63dcc689a851faa3f5805516fe34bc6984d361a6f34e8061c1ab8084001e526061c1a71122869b8d351a64⟩,
⟨170,0x1b22ce883e41e00e106c03201820a804c024010e0600248100060029,38,0xd52069605b4146803f98c2319e63487eb18f531e22e74d42814e0c66044025394d829fc0e50305153b1d5e20900551a6134d869bcd3a03570108003c34a0c38122869b8d351a64⟩,
⟨447,0x1a6ece884a01f20f007083681ae0c104c024410e0710248100060029,26,0x54316c522f468eccef087e152a30682f40324073605340df96fe2eba0d5c042000f18706994d31891434dc69a8d321377⟩,
⟨916,0x6f5b5919d110485201f20e106d0360182098048823010e0490220100052018,36,0x66c3e0c6f00e1a31066a788748223333a68eccf119de183417a09cb06042dfc6984d361a6f06ae02100078c3834ca698cd388c0126ee5d74d401a72350a69b8d351a64⟩,
⟨447,0x6c8b3a20f907803841b40d806082a013009104381c40c005a0248100060029,34,0x23c8411026a00fc32b863307281088c74991c319e005cc7a98f231ee06fcc0482050228393c7189a6c34de69d00c383570108003c34a0c3834dc69a8d32052e⟩,
⟨916,0x1a6ece883e41c20db06c030413009103881a00c004902000c0052005,36,0x2c963dc81119a802c7a087cd390c1c2a444150d429a3b3466678cc7918f73432685cd0e014e183a3c30303939b30485bf8d30975d293030e0d3c9a7134dc69a8d321377⟩,
⟨447,0x7c83c81e00e106c0304150098048821c0e20600248100060029,65,0x12c5084425804ac98792aea0fec01d8d20040861c06cf18832b3c088cd4019a934e4678ccf099de34766498d4286d718346998c7a98f231ee4e585bf014e02201b6c35f86c80d981abc2fa0710037e30041ca16fe34c269b0d379a74019e5d740c383570108003c34a1498187069c448a1a6e34d4699047f1377⟩,
⟨170,0xf907903c01c20d806403041500870300124080030,44,0x150c6778d1f0b7018285b148bd139610fc2a542f886040bca181c2fa032407360538c7b98d1350a3f580df937701542450d371a6a34c823f826b149818705bf8d309a6c34de69d0067975d06ae020c042000f⟩,
⟨447,0x3645ac7ce809284620d805c028013207103001300920410180044010005,5,0x1a9009be1bbccd41a5d⟩,
⟨916,0x1b22d6389280e2060026012408203000e8044010005,2,0xd4804c2⟩,
⟨1033,0xdeb6c8b58f9d010483e41c20da06c030413209004381c40c004c0248104060008,32,0x2aea4f18b660b183122088ccd219a30bf64f98a6f06f107285b88d1f01bf2dfc003cbae8a9a2d4e3cf065d0680289c4d202539a5c34ba6a00d391a85⟩,
⟨1238,0x4121580a401e00e2068030013409202400c0044010005,5,0x5ef01fa0450053005b⟩,
⟨447,0x6f5b645ac7ce808241f20e106c030413209004381c40c004c0248104060008,18,0x9dd143027cc537878606f1343810241ca01bf2dfc003cbae8cba289c129cd2e1a5d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨447,0xd9167401f20f20708360182099048021c0e20600248104060029,49,0xdf220b6094c8d18458287054144e987eb0fd81f7415802b301a402580df84d632c064ecc61191c317063ccc7a98f231e263dc28d03a1122040c0b7f00122eba061c1ab8084001e2a68340144e22ea5a9c79e0cba2692129cd2e1a5d⟩,
⟨1033,0x6f5f34423106c02e01400990398104070024,5,0x55f0e06160037793bd⟩,
⟨447,0xd9167401f20f207803841b00c104c824010e0600248104060029,27,0x61acb5c16ec347c10247f88fdb1f540e700cd98f7350a3f4c0df93482dfc0210bae8187001e240854d16a71e7832e8a271a5d⟩,
⟨447,0x6c8b3a00f907903c01c20d8060826410e0600248104060029,73,0x30c19d43794103042908640ea86f10f5b0b7c21cc51e8465194e6aa82a798df04de01f8c7998f231e263dcbc98f91033661ac88d0faa30fe40284bb199c305c521c393160702221c0ccd299a6334668f858a0b1a2d6a5414b2396ac17c21bc492f9356222e44283f0135e21b406fcd2e80122eba061c1ab8084001e240854d144e22ea5a9c79e0cba⟩,
⟨1033,0x6c8b58e23109483e41e00da06c030416e0a004c824010e07102080dc060029,27,0x133825387ea13462b648ef0ca72d8a5010870980927da42a48d91438277a6760cd416fe34c269b0d379a7422ea63dcc8518f3⟩,
⟨2302,0x8c02000ff07c83c81b00c105b8280132087,2,0xb5a91a3⟩,
⟨3101,0x40a1700a402000fe07203881a009a04901c00c0052005,6,0xcc09c800b634801ab8084⟩,
⟨3557,0x369db210fe04a41fc0f9070833418208003881a00a0030,7,0x5d687d897dd13a42760cb018f3⟩,
⟨6800,0x6b2353623007c83c81e00e106c030413209004381c80e20600248104060029,42,0x25389a30a3453987920d261c3437946cf0c1d194e416c47f1a4a34386984d361a6f2eba2408b53944e122869e4d3898f1323863d4c85196031e66a00d391a8531ee0e6c042000f15343cf065d1a6e⟩,
⟨2487,0xd9103e41e40f00708360182099048021c0e20600248104060029,43,0x4c0ca8915050fd413382539a5b136e329ca0210e121b24fb492f840928704ef4cec19ba33506a40b7f1a6134d869bcd3a144e22ea5a9c7fe98f7321463cc1cd9a6e34d469900df8084001e2a6879e0cba⟩,
⟨447,0x6c881f20f207803841b00c8060826410e0600248104060029,32,0x446668cd1f0b1a24be4d5888b935e21b426dcd401a72350a63c8c7b819d07362450d389a6e34d469900df9175289c0210007975d15345a9c79e0cba⟩,
⟨2487,0x6c8b58f9d007c83c01c20d806082a014009804801c40c004902080c0052005,24,0x29e24150d4f8c95099c1bc42539a5b352869700f388211df46974c7b98cf318463d41d0808415343cf065d1349⟩,
⟨1238,0x104856029011003c01c40d006002681240820300120044010005,3,0x12d826b0037⟩,
⟨6800,0x1ac7cdd06782520f007082dc14009c04c02400e205002080dc06002900e0044010005,22,0x6539300099c1c902e4846534b6475816682bd0de01dc02e981150fca0210d2f090231ee633cc6118f5⟩,
⟨6804,0xda76b2353612907f03e41c20dc06c030416e0a004801c40de0680300140098030,10,0x7920d792d6e37c84ec105b2eba63dc9a49348⟩,
⟨6804,0xda76b2353612907c83841b80d8060828013009003881a00c00500260104060021,20,0x3436693c79415042a2a6a507db150513a61f983ee9a6134d869bcbae96a71e7832e8cb018f3⟩,
⟨6825,0x3645ac7d4d88c41f20f007083681b00c1050026012008804381c40c004902080c0052011,64,0x20b62b50c128ecf1f06502c8f91a3904e85b0cb62917a19e660249f9830c257c4ad8232809f08440af415c9a9429cc5378d4803941b3c135828d103000246984d361a6f34e85d740c3835712045a9c48818f232fe63c4c8e18c2327663d49a49348350069c8d4298f7074202100078a9a1e7832e8cdd19b4⟩,
⟨6829,0x1b4ed9085c028c08003881a00ac050026811c060006,4,0x4da33c44e109d3⟩,
⟨6830,0xd63e9bb3a397707c83c01c20d80608280130090038818009a04902080c0052005,42,0xa789a9f354c0e0c3ee9aad0de0026c4ab8017061800ec69002040024061c1ab8902122063c8c8918f132c063cc9a49348350069c8d4298f7022005643041a5e34c2633cc7a83a101082a6879e0cba⟩,
⟨6804,0xda76b2353612907c83841b00c1050026012008703881a00c004c0248104060021,14,0xd4a14e61a4c1f943f31a5e34c269b0d37975d2d4e3cf065d0d9e⟩,
⟨6831,0x6f5b753ac707c83c01c20d8066830414009f04081c40c0041,4,0x2fba4150d4f8c95⟩,
⟨6830,0x6b2358f9d107c83c01c20d8060828013009004381c40c004902080c0052010,50,0x103001712b810205dd096913a41d9803f1aaf1a4c0e0c0989a941b3c6ab80880608094e6978d309a6c34de5d740c3835712045a9c48818b432aa63c8c6798f532146580c799349350069c8d4298f7074202100078a9a1e7832e8d351a64⟩,
⟨6800,0xd916b1c4620f907803841b00c806082a0140098048021c0e20600248104060029,62,0x6eb99fd089e685ca4f8f0c2574195ca6f02a61c4c6a40bed0eb135524a6ccc619b433746984d361a6f2eba5a9c6cf039401b4108823282bd19e60c3004f82b935281358c9d991c31e440c0d351a64350069c8d4298f7318463d41d08a9a1e7832e8481051a355c26dcd3a018706ae02100078910⟩,
⟨6825,0x6b1f37412907c83c01c20d8066830414009c04c02400e206002801040600290100070022005,17,0x1aaf099c1c90d2d80ad0de01dc02e99a5e12042a6879e0cba31ee633cc7a9349⟩,
⟨1238,0x6c8b58e0f907803841b00c806082a0140098048021c0e20600248104060029,58,0x2a78f79147a2e044e88f5b080c117019b0d791e485398d549a1c35200c3004f8098057a0ae4d4a03941b3c135828d1aae34d469904db9a8034e43ff48181a6134d869bcd3a175d030e0d5c481091031e263c8d4298f732386308c9d98f532c063cc1d08084001e2a6879e0cba⟩,
⟨1238,0x36440f907803841b00c806082a0140098048021c0e20600248104060029,35,0x3ca0a8a96b720b6415064b0c95099c03e42539a5b1b4069704108efa34ba078cd321a6a34dc1358bae96a731ee6364c7918c231ea0e84042000f15343cf065d1349⟩,
⟨1238,0x1b2207c83c01c20d80640304150098048021c0e20600248104060029,32,0x15a1c902e9877007281468d370784094e69a80d381e329b053f841204d634bc6984d361a6f34e80d5c48118cf318463d41d08084001e2a6879e0cba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2487,0x3645ac7ce803e41e00e106c030413009104381c40c004d0248104060029,42,0xa789a9f354c04c4d569aa506186a2469002040024061c488191231e26364c79196031e64ddcd3c9a71350069c8d4298f70c86240839302e202201824c6798f5074269741ab8084001e2a6879e0cba⟩,
⟨6800,0x37adb22d63e6881f20f2070836018209f04c024410e07103401800ac04c0248104060021,28,0x26ca6024cda151034383be07920ee9354635e07780d221c345378d5287f134e85d749bb9a8034e46a14879950522ee5a9c79e0cba⟩,
⟨6804,0xdeb6b1c1f20f207803841b00c105d828013e08103881800ac041,17,0x16af2d92605cb8c8e5420a86a7c6538c9520605d74d3c9a712a0a5a9c79e0cba⟩,
⟨6818,0x1af6d646b1f3a012907c83c81e00e106c030413e09104381c40d006002c814009804902080f80700300120080032008,35,0xac103095c177425a45de89d20ecc01f8d4a13970c9c69a86cf1aa201082a6879e195531e46428cb018f30a5c4ddcd401a72350a63dc088000f0c86633cc7a8cba⟩,
⟨2487,0x3645ac7ce803e41e40f00708360182098048821c0e20600248104060029,53,0x12be336826b46591a1c355e10883270efc1af0005cd351aa11de0331c6930d221c346a8832b813100a06a404db872605c4190c088060934ba69dcd3a175d030e0d5c48116a7122063dcc7918cf31ea6428c7983a10108003c54d0f3c19744ddcd3c9a71⟩,
⟨6800,0x1b4ed9085c029014604001c409a04901c00c0052005,10,0x1861aad00b634801020012030e0d5c0420910⟩,
⟨6818,0x3645ac709483e41e40e106c03341820b704f824410e07103401800a0030,17,0x9d82a2a5adc77c0f24354645dca8290f32eba4ddcd389a8034e46a14c7b93ac⟩,
⟨6821,0xd916b1c2520f907903841b00cd060826012208703881a00c00500248104060021,28,0x2da0088c4ec1a3b2d6e6864d0b8f2429cc1fbcd51000f34c269b0d379a742eba5a9c79e0cba31e44ddcd389a8034e46a14c7b93ac⟩,
⟨6821,0x3645ac7ce883e41e40e106c030413009104381c40c004902080c0052021,62,0xa0294a52d8a438486e93961966088c95d1365247843a4d1d99b4333c6864d0b9a1c1e48539896c94de21ec1fbc6f00d261a446a949d60d9e35201f74b7f1a6134d869bcd3a175d12045a9c48818f2322463c4c8e18f532c063cc9bb9a71350069c8d4298f7074202100078a9a1e7832e8d351a64⟩,
⟨5807,0x6f5b58fa6ece885c029014607c83c81e00e106c030416e091038813409204101800a4040005,31,0x5abcba89719348c4e58d1d15282d925cc0b6816b51ca86a986538c9517b06a4002d8d2020605d741ab8084120424409bb9a7934e26a00d391a85⟩,
⟨6825,0x1fa0f907083601a00cd06082dc140060,4,0x2d6e3c90bee975d⟩,
⟨2487,0x1b22d6383e41e40f00708360182098048821c0e20600248104060029,48,0x13a4349439209730ba618244ab873902621d9803f0bba192a4150d5493ac1b3c5abcd529a6a34c826dcd3c9a7134bc6984d361a6f34e85d7448116a7122063dcc8918f1323863d4c85196031e60e84042000f15343cf065d1377⟩,
⟨6821,0x1a6c07c83c81c20d8060827c122087038818009a04902080c0052019,44,0x301053b495f12ba336066e8cdb12fa293c1bc49cb8cb23550026c211064e19e6005c1a3830c1a4008100c3835712042440c7b98f2323863d41d0808415344ddcd2e9a640220003c879950522ee5a9c79e0cba⟩,
⟨6829,0x3344100070834019a0c1054028013e09804b02380e206002b014009204101800a4042005,28,0x2a2a416c77c01981a6653984e99aaa0fe21f743e3818712042440c7b98f131e46580c7983a101082a6808806092a0a5a9c79e0cba⟩,
⟨6830,0x1bd610483f01820a804081c40ac04902080e0048014,5,0xd3320a86aa864a8bbb⟩,
⟨3001,0xf907903c01c20d806403041500870388180092030,55,0x545477c0bb929cc1d984e989ad355c04c4d568d221bc43bc0d5493ac1b406a948bb950521e61c98171064302201824d2e9a6434d469b84db937709ac6580c8518cf31e663d4c7918f707422440bae818706ae0210007890215345a9c79e0cba037e02a804180cf⟩,
⟨6821,0x4ce0f004c02400e004901c00c0052005,17,0x11b10426974d321a6a0b7669b8183839b31ee6344d428fc7030e0d5c0420a9a⟩,
⟨6829,0xd6383c00e004901b80c005200a,4,0x350a63dc7eb039b⟩,
⟨6830,0x4ce12808003e41e40f006c030414009804b02380e004902080c0052005,33,0x100a2de0155040e07f10f8e6a141668fd410e616ec48a8faa060e066cb7f01872d4e6a94481072605c4044032b060934ba0d5cd321a6a34dc6ab454d0084⟩,
⟨6831,0x37adb20d3605201f20e106c030413e09d048823010e068030014009204402080c0052019,26,0x95f19af30164d2cd540e2d0c9c33cc1c803470618061c1ab8084001e4ddc3218656120469908bb96a71e7832e8d3b14de⟩,
⟨6831,0x1bd6d906b1841214807c83841b00c104f8274122087034018009a04902080c0052019,19,0x37887780d1e1c346abc211001704085d740c3835701085a9c79e0cba34d469b8088000f⟩,
⟨6831,0xdeb6c8358c2090a403e41c20d8060827c13a09104381a00c004902080c0052019,17,0x10e926966678d0b9a1c1e48539896c93ac1b406abcbae937722ee5a9c79e0cba⟩,
⟨170,0x7c83c81e00e106c03201820a80438180092030,80,0x1b1c4fc89f198792f0267e0cf913ca30ea6860d0b9a1c353638a09d61a9d1b40402804d84222d34153c1ec0e2d272e32c82df066e0cae193838182cd00a01bc43f89aaf1fb42454abc1a761fa83f4cc8e18d9350a63d4c7918f7355c45dc87987260c860b8832b01100c126974d321a6a34dc6ab49bb9aa5177206fcb538a9a1e78240865d00aa2dfc033cbae818706ae020c042000f⟩,
⟨447,0x32ec14608802400de06802b014009203801800a4040005,12,0x4da33c422e030c057a027c25382bb0024061c1ab8084⟩,
⟨3001,0x4001fe0f9077038417c0b7050027c122087,6,0xcdd1a50260054108bb90f3⟩,
⟨5380,0x4700c205b020807c03a005,2,0xb38703⟩,
⟨6811,0x11883d81c20cd05f02f01700b704e824410e036,5,0x13ed269429cccda19d8⟩,
⟨3001,0xd3767442380ff07c83b81d80e106c03341900c104c024410e06102d813006c018,30,0xbb717812db63630b711a3e33f867a4d4d94e625b253782e995040e482ee4b6816b5152a5bf80079a5e34c25d7461c0f560c123ac49bb93ac⟩,
⟨6811,0x4001fe0e106e03601a00c104f8244118087,10,0x870122e33746678d0e15332a2a54208799377⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3001,0xd9103e41c20d8064030410e0710308124060029,76,0x40c005c4ae040812d215e83b307690e721c90d4d94e625b2174c03f0bb9275814b80df905b0330367873f8d340ffe6a407d8819f1f6c18203049a8034f227484da015c037a69c87fe9a7132c06428c61191c319e6554c5a18d932246a14d3718f331ea63c8c7898f703e207f06938c85035e3d044881a5e34c269b0d379a742eba061c1ab8084001e240861c0f56⟩,
⟨6813,0x34dc0f007083601820a804c82400e006102480c0052005,17,0xda024ba54c8d2e1a5d34c869a8d370914033663dcc6f18c4350a3f1c61c0f56⟩,
⟨6830,0x33a00f907903a01c20d806082640c2021,18,0x9e113ba293e53b49f314de29061bc437787260df81ca8b7f175d18703d58a271a5d⟩,
⟨6831,0xdd5e6882000f907403601820b005002640c204101c00c004001c,10,0x5f0876d2a405d58a1b94de347c1bc437796fe⟩,
⟨2495,0x4a01f20f207803841b00c104c824410e0700308124060029,42,0xbab076d347c097c4df872631d84eb0d4309111b4015700b781110e066abcd571a5d34c86378c621a6a350a69b87ea0914122a3ea8183831103360048bae818706ae0210007890218703d58a27135e⟩,
⟨6830,0x358c14807083601600a004c824410e0680308124042008,10,0x6d0005d2dba1ffc0078c381eac6990d351a6e⟩,
⟨6831,0xdeb6ea75e99d00a4050023810007903841b00c105c0264122087034018409a04901c00c0040008,32,0x278453c4a5410540e9a1da4a308be133564294cd1952027744efc71685fb286e4f98a6f0d341a621bc402e816f001e30e07ab0680289c43689af1a5d⟩,
⟨2495,0x1f20f207803841b00c1054026410e0700308124060029,53,0x72d01341d981eb8e101c0e0d3469e950402221c0c39306f1350c6a606d01aaf355c6974d321a6a122a69d8d370fd41fa63f58c85191c31b26a14c7998f531e463dc4df935e353a5138b7f1a6c34de69d0067975d06ae0210007890218703d58d410fde⟩,
⟨170,0x3e41e40f007083601900c1054021c092030,13,0x914033a69b80f881fc137e2ee461c0f560154003c0678083⟩,
⟨2495,0x364424b06b0350130018,11,0x69a8d321a6e34ba6024304860734c269b0d379a74⟩,
⟨3001,0x364424b08c03581a80980480160070021,9,0x1a6e301269a840f8b5134c269b0d379a74⟩,
⟨6813,0x1b2207c83c81c20d906081c40c004902000c0052005,47,0x60c060b14c7296636846f18a9a041e05647388e22040800a400b9aaa0d421044350071008f214b85dc8824026a00fcc74991c319e63d4c79014d12205bf8bae818706ae021074a86942930044031989bf18706088c0a1481⟩,
⟨6831,0x7c83c81e00e106c83040e00690248100070029,17,0x1831180a61245a89a6431a269a8d429a6e1fa8245048a96fe2eba3a54a408c38⟩,
⟨6813,0x1b2207c83c81e00e106c83040c004902000c0052005,15,0x6128c059a761fa66a14c7b814e355e6a7431989bf18705204c0a1822⟩,
⟨6832,0x6c882000e106b0350182098048021c0e206002c0124082029,35,0x11f43e8813505400bb8bed06081b3c129c690051a1c34018cd400eb134e46024d371a6a18d46978d309a6c34de69d01ab808412206a14c7b98cf323863d40d7800f⟩,
⟨6823,0xd646a6c2000e106d830413009104381c40c00510260124082021,25,0xdcd245c67f4ccf1a1734383c9c96c97eb2f8643d8bed07ef1bc03678d539a6134d869bcb538f3c19744ddc70d0d22⟩,
⟨6823,0x1b22d6384001c20d606a030413008703881800b004902080c0052021,37,0x14ed0fe23ba4d2e81e134c869a8d538e1a3520018cd400eb134e46024d389a7406ae02104810a9a2d4e3cf065d0910350a63dcc8918f1323863d4cb018f3035e003cd5807dd⟩,
⟨6823,0x36440f907903841b20c104381c40c004902080c0052021,36,0x25b84ae877494ed30622074a4f1390271a4e5c65919af0fe223748bb950522641f78d2e81e134c869a8d371aa7001e2a68b538f3c19744ddcd5818223028520474a975d⟩,
⟨6823,0x1b2207c83c81e00e106c830410e0710300124060029,63,0x5c60b571396196659088489240244e37346ee0dd7349668a0cfe999e342e687079397da2fd65f0c87b0d9e1bc034806910e1a00c66a007589a72301269b8d351a6434ba0140d53937735606470c679a8531ea63dc0d7891034d869bcd3a175d06ae021074a94813028608848116a71e7832e8d4e800f⟩,
⟨6813,0xd9103e41e40f007083641820870300124060029,40,0xaa647077498f529da066c3f88fda122a602c1728fd41fa619580881a850c12014cd2e81e134c869a8d371aad354a6a9cb538a9a1e78240865d1a9d2eba0d5c042000f1d2a5204c0a1822⟩,
⟨170,0x1f20f207803841900c1054021c092030,23,0x67c4da19603238349cc7998f5033a066c48a0ffd34dc07c40fe0c381eac6a74a408e950154003c0678083⟩,
⟨6813,0x34dc24b08003c81b00c105c02a014009904381c4062029,6,0x4758ba13092445450f1a61⟩,
⟨4532,0x1b4ed90e9bb3a212807c83c81c20da06082e81600990438124080029,27,0x6b054a8f8328b660a0a069510293266a487190dd27e646d0a1b99de21504efcd1d944318345bf8007975d293030e0a271481⟩,
⟨4532,0xda769bb3a212807c83c81c20c105d02641200870248100062029,9,0x4f0094e2e84c2391b434c228b061c1348⟩,
⟨4532,0xd916b1c1f20f207803841820ba04c824010e0700248100062029,29,0xd9e09e6024400e00a8040a04502538e2634b83accd2e91b41faa69b0d379a74030e0d5c042000f289c07bc7ab0c38290263dcd428fc7⟩,
⟨4532,0x6c881f20f207803841820ba04c824010e0700248100062029,8,0x34b869742539a6409e669a8d3711b4⟩,
⟨4532,0x7c83c81e00e106082a01320870248100062029,25,0xbf133c66648ccf1a65342e6870d318f0c309244548da1a9d14525204a2716fe34d869bcd3a00cf2eba52607ab0c38⟩,
⟨4072,0xd916a6f3a00f907903c01c20c105402801300680248100062005,14,0xc028fe81c9e306871898491d665bf8d3a175d145830e07fe9a6e⟩,
⟨6821,0x6c881f20f207803841b00c105402600e204902000c4052005,45,0x18ea08f2647409a839000c234806cf159e3352678ccef0657040a1b5c71886bf0d581a8c2f28ba1174023ac7f40ffd34dc69a851084f2144a287848816fe34c269b0d379a742eba0d5c0420a2c0d2852607ab0c38⟩,
⟨3078,0x6f5f645ac7ce804001c20d806082c01500980340124080005,8,0x1c623018c248eb334d869bcd3a0c38⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6823,0xdebe69013009002c81540920310120084010005,7,0x129c20606080038195c1028114⟩,
⟨6832,0x69bb3a224b048016c062029,7,0x13c025386bf1d64698434a1498⟩,
⟨6823,0x1bd7d916b1c2000e106c03041700a8050026012006802d01240800310120084010005,27,0x5fa47928de01c340d141a39aa7040a09147188e9e34381f3840f9a5e34c269b0d379a741eac30e0c68991e34d469906030a2c⟩,
⟨6833,0xd37674449609804800c4052018,6,0x25384f00c101794d2f1a61⟩,
⟨6834,0x1b22d6384600b40490148080032005,4,0x1c4c04d032b8135⟩,
⟨6823,0x1bd7d916b1c2000f007083601820b8054026012004902000c4052005,16,0x354e2090d591ab13560301848a1a6c34de69d00c38357010828b061c18d1⟩,
⟨6823,0xdebec882000f007083601820b8054026012004902000c4052005,8,0x34b869742539a6409e669a8d371aa7⟩,
⟨6823,0xd9104001e00e106c03041700a804c02400e004902000c4052005,3,0x6a9cd428fc7⟩,
⟨886,0x369db21d3767442500f907083681ae0c105d02c0130091043812408002c0148084038018,27,0x2a18893917a2d8a2a4ccce819313386788cef05d306ec17a0042000f34bc69847ab0c380a5c6994d319a3b18345d74b7f1377⟩,
⟨886,0x37afb4ed916b1f3a20f907083681820a804c024410e07003401680ac04902000c4052021,36,0x322409b4c7c03a2068a12340af8657029218cc1bb0411082e00701028114048a38c474f001234d869bcd3a018706ae02100078a2c0d2830e02971a7131a263dcc8f07c3⟩,
⟨886,0xdebed3b58e0f907903841b40d806082a013009104381c00d004902000c4052021,41,0x159e1b3c66a401e19de31d0253036b84790292044035786bf0be81c401bb1aab0f9c3068b7f1a6134d869bcd3a035701081a50a4c0f56187014b89bb98f734d469906030a2c2eba033c00787c3⟩,
⟨6833,0xdebec8b58f9d108003841b60d805002600d004902000c4052005,24,0x152a00845b8041733c62530d0e01491e18181c5d08eb134c269b0d379a74030e0d5c0420a2c29303d5861c18f7⟩,
⟨1512,0x6f5f69dac707c83c81c20d806082a013009104381a00b404902000c4052020,59,0x2a188f9117a2d8a3e0c54983441b3c064c4ce0de02b3c2530d4f199d3352105c21119e333c4677800e05e80c0817941028114048a6ac87188e9e34c269b0d379a74030e0d5c04214981eac30e0d3898d131ee6478d329a6334d46990d1d8c1a35623018067800f2eba28b0b7f1377⟩,
⟨886,0x1ac707c83c81e00e106c03041500870248100062029,48,0x1b3c0810acf001c3352105ccf199de12981b5c0a481100db61abc35f85f40e2017a01bb1ab134d4699060318f7350a3f547eb091434c269b0d379a74030e0d5c0420a2c0d2852607ab0c3826ee6a9cd5291b42eba033c00796fe⟩,
⟨1512,0x37afaf4d63092c3c010007083601900a8050026012206802b0124052005,24,0xde21be8a7307261e4838a09d60da00040026487f98f706ae02107ab0b7d17465c6c088060934ba6990d351a6e⟩,
⟨886,0x3e41e40f007083601900c1054021c092040,54,0x5918265323263b000980170292014404c8205036e389c33710011fa66a142f41aab1f5418cc0881a1c16fa30686008e9e0c1230145d198492e363accd2e9a6434d469b81bb1377354e6a94b7f0012019e5d740c383570108003c5160f56187046d00550083⟩,
⟨1512,0xd91092c1e00d606a02a013009002c00c4052005,11,0x2ee409a98d1350a3f1c50f1a6c34de69d031989bf⟩,
⟨2694,0x1b2207c83c81e00e106b03501820a805002600e204902000c4052005,13,0xba111d660247f41a6e34d428944881a6134d869bcd3a0c38⟩,
⟨3001,0x1b22d6384001e00e106c83581a80b005001c00d004902000a4032005,36,0xf98678c54a9a1c00423c9c2088e1a0d320a9801f8135323c6344a6206d530923ac4d4298091faa3f58a601a6134d869bcd3a018706ae021034a14981eac30e074a8633⟩,
⟨886,0x1f20f207803841900c1054021c092040,26,0xc188c0530926990d351a6e17726abc54313770bd018cc4df982230283a541bb11b418705bf800780cf2eba020c51600aa⟩,
⟨1512,0x8003e41ec0d806a82e0140099,4,0x347a4ef0b6d93e8⟩,
⟨2694,0x3757b4ed916c872ee26707c83841b40c1058026410e08003400f807803b01c00a4040008,40,0x33c654808f095050e4816245c28e9e245038f8c0485e82d9a07687c18f6b063421cc2dd96a715345bf8d2f1a6134d869bcd3a175d030e5138a409a6e34d46990d2e9a5c00a2003cc7b9a85⟩,
⟨3001,0x1b22cbb892846211c07c83841b40cf05c028013208702e00f0076020,28,0x260c1c90bf4853d21b26024a4e06f00b0042a48d91438277a66b8cdd19a834bc6984d361a6f34e852045d01a6e34d46990d2e9a5c⟩,
⟨3078,0xdd5ebd358e1e008003841b00d7068033c19a0a00308160092005,8,0x20aa5f7410915331c7c5fa4c091a85⟩,
⟨3001,0x3757b22cbb89281f20f207803841b40c8060826410e07003401840b404901e00ec040008,37,0xfbd2f02620c8e416db30123018a419a3e34382ee46f00d211c0e38686cf02a600ba3a7873f96fe0108003cd3a175d289c5204c6f191e350a3ff47ea9a6e34d46990d2e9a5c⟩,
⟨4072,0x19a4cbb88c42380d805c028013206102d80f0076020,6,0x2a2070e0de01600a1c13bd⟩,
⟨4351,0x3757b4ed9087e01f20e906c030410007f03081780b805b02080f8076027,11,0x5d5c82a988318ec3e0c7b58b9410ee65f8cc29a85⟩,
⟨4532,0x1b4ed916c873a223009403fc1f20f2070836818209904381a0052008,24,0x282060948bb18090bd05e4cc438f8306342a5447f16fe34d869bcd3a0187001e5138a409a6e34d46990a41975d⟩,
⟨2694,0x6eaf645b21cbb83e41e40f007083681900c1058026410e080038012408203e01e00ec052020,43,0xd1c1030e071d083dac87f88771d4641708da1483347c3fa05dc8f3c150c5bf8d2f1a6134d869bcd3a175d19745138a4098de323c66147ea8051122869b8d351a6434ba69701ab8084001e63dcd428902⟩,
⟨3001,0x3757ac8cbb89284620f907b03841820ba05b82c014c099043819409203c01c00c8048008,36,0x2c625c346cf161320aa6918d1f804823700434d1d1a390de04fb42c01487280250e09de944b33b05bf80079a5e34c269b0d37975d289c5204d429a6a34c86974d2e1175⟩,
⟨4552,0xdd5ed3b645b21cbb89281f20e106d83041740b004c821c0d006002480f0070029,37,0xcec0684017c70d0f2234382ee471316cd03b408187c18f6b063421ccb538a9a1e7869d0bae8187289c5204c8f1a6e34d46990d2e9a5c10fc01441ab8084001e63dcd428eb1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2694,0x36440f907903c01c20c806082641200870248104062029,63,0x1c90851853d1b9a1bc02c019fd28704ef4cd41a17343854ccbf597c31bc05f686908e071c343678153005d1cfe47207588a861faa2450d371a6a34c86974c8f18de34b86a145d004a71f8e23a09a416fe34bc6984d361a6f34e85d741ab8084001e28b065d090211da27e44fb87c2140e13c4a271481⟩,
⟨4552,0x3757b4ed916b1c4ce1f80e003e41c20da06082f016009904001a007c03c01c00a4010005,23,0x2e9474f10551c7c0768c56181a201441707b58b102a380c68439887d2d4e2a680c3944e34e20144c7b9a85⟩,
⟨4870,0x369db22d6386402900ce06082a0140091044021c0d006102d0124062008,16,0x14564b6cd350d781bc048c88488d211c340a9802e8d3b0108003cd3a0a2c⟩,
⟨5121,0xdd5ed3b6440f907083201820a804c824410e06102d8104074031,18,0xa8206f10e4c6a60d431a9534ba27b84f7800f34d869bcd3a0a2c289c5204c6f1a85⟩,
⟨5534,0xdd5e9b33a023010e87f01fe0f907903841b80c105f82f013208d043816c07c03b,13,0x10550e6c28f4976072615325930a8408fe2eba5138a409a85⟩,
⟨4332,0x3757b4ed90e7404cc23010e87e01f20f207483841b40c806082a013209104381a00b604902080c404e008,41,0x347040c3a107b590ff10ee3a8c82e159e1e9a3868d4a9242245a43b05c89a5d001e27e450398e4323c6614d429a472a404470cc790a8214a28b0bae90a629024368a2716fe28023cf065d00cf⟩,
⟨4332,0x3757b4ed6383e41e40e106d03201820a804c824410e0680248104062029,52,0x68e08187420f6b21fe348443b8ea31bc04170d3511b434c843b0a0093061e784720d1e911c331e4468b7019a8334e668c85410a5214c42a4b7f1a74019e5d745160cba13f227dc503944e29024368d38991e330a0144c7b9a8506ae02100078902⟩,
⟨4351,0x37afb4ed916b1c2000e106d8360182099048821c0d00600248104062029,33,0x34219d838687130f2203b408184fd1a1c196e3dac58d1356222e0c6843996a715343cf00c38a2c197427dca271a71323c0144c7b83570108003c4810eb1⟩,
⟨4532,0x6b235361e008003841b60d8068028009c04c,5,0x15332fb45fac6cf0de0⟩,
⟨4552,0x4fc1e00e704001c20db06c034019e0b00500264122087,11,0x45ec92f9311334a5f1cccd953322345fac87b10da⟩,
⟨4332,0x6b1c1f20f207803841900c1054026410e049,62,0x29e85800de21c989df9a982218666c6bc1785260c4720d2e89ef34c869a88da1a3e34386808cf593551a42381c70d02a600ba34ec87f98241d6243b043f0051323c63dcc6f1a851faa3f5848a16fe34e85d741ab8084001e28b048108ed13ee1f08d2a8cba289c520486d0a8606ec02a804180cf⟩,
⟨4351,0x6ea73a026712503e41c20c1058026412208701e00ec070024,26,0x37a905420b615402ac011120141bc4bab94870e4c68f888516b5163454149ab1117147a5a9c54d000f2eba5138a409a5d⟩,
⟨5121,0xdd5e68849419c070830414008003981a00c204f02480f807803b01c0090010005,20,0x29e241549e10bb029bc3a0c37883450dac044408985800d18157c5230ff51fe66478cbf1a85⟩,
⟨5534,0x1ac611884701c20d805c02c0140099048821c0c2041,10,0x6d0016f27581bbc88a000f34ba6990d351a6e⟩,
⟨6087,0xdd5ed3b6421f807c83a41b00c1034018409e04d0248104010005,5,0x34435240810c8f1a85⟩,
⟨6805,0x69b03200e106683041740b00500244110087,5,0x12db2c1848c884893ac⟩,
⟨5121,0x6eaf58c0f907903c01c20da06082c013209104382000e0068024810407c03c01d80e0048008,45,0x42207f648b46b60b911a7a3a0cbe3805d290668f8acf0fdb1fe25004c95991e31c86378d42975d34ba66c48540d211e7843fcd321a821fbc32e86f1111a04083680d4a90a52dfc52045d01a6a34dc4368a27000f⟩,
⟨5121,0x358c0f907903c01c20da06082c013209104382000e0068024810407c03c01d80e0048008,53,0xf5327f245d8bc993c2301061aca539891303461fc3a693c928c2668cb4c13bc2a4017ec88513e629bc520cabc06f10dde3f4c02394011b406a54cd899ab2150429485316fe001e5d74340144e29024368d2e8ba01e7843fcd321a6a34dc6a087ef0cba⟩,
⟨6087,0xdebe6884940e106d83601820b804c81cc07c03c01d80e0048005,12,0x2860537837893ba0dac04442c0068c0abe29187fa944e⟩,
⟨6821,0x6eaf69db21cd107e02000f906c030414009903401840a004d0248104052005,11,0xe88d490342352208101ab8084120463dcc8f1a85⟩,
⟨6821,0xdd5ed3b58c0f90708304160099048821c0d006102d016409204101e00ec052020,24,0xa7a0444378872635306a186d01aa51a7a3810741800f2eba6974d321a6a34dc68f8acf18de350a5204a2716fe⟩,
⟨6087,0x1babd6303e41e40f0070836c1820b004c824410e070034012408203e01e00ec052020,44,0x13e0d141e681111bc41a7437891c80e4c6a609d61a861b400174d528fdb1fe25f1cd0e1a022b3c6478c6f1a852dfc5d741ab808434aa5138a409a5d1e7843fcd321a6a34dc6a087ef0902030e003c65d0eb1⟩,
⟨6821,0xd6308c41c20d806082e81700b004c824410e0610248104048008,12,0x1b40011cd4a86ef333c003ca2710da34ba6990d351a6e⟩,
⟨6823,0x37afb4cd6309f83c01ce08003841b60d806082c013209104381a00c205802480ec052020,24,0x79a0280088869d1a421bc43930de235306a188e40da000aa0174c8f18de06ae0210007944e34ba6990d351a6e⟩,
⟨6831,0x6f5b753b4cd3607f01f20e106d830413209104381a00c20580268124082029,29,0xc4d20a83db4a5a031a28602a649dd18f632f244289f314de323a6464378805d008e5bf8bae818706ae02100078cba289c5204d2e9a64⟩,
⟨5121,0xd6303e41e40f00708304160099048821c100070034012408203e01e00ec052020,49,0x7110f5441501a7175b1a42610c7678de20de254cc8e41a982fb44eb06d01aaf354e3f6869e8fd41fa65f1c75894012eba6954a271a5d34046870d251aa51e7843fcd321a6a34dc6a087ef090219742e80a4083570108061c00796fe⟩,
⟨2694,0x1f20f207803841900c1054026410e049,47,0x28f44288a9932085ae0d42986b20183f50b76182e10c024547d51401347c6a9479e10ff174027bcd321a6a34dc43b054314812dfc033cbae818706ae02100078a2c197424084fc89f70f84281cd410fde11da0dd804180aa⟩,
⟨4332,0x334824a07903c0130090038012408203c0148080020005,21,0x1911fb616ec54d0ff11e78157c0ae02cd022063dcc688608350a129c7e39348030e0d5c0420902⟩,
⟨5121,0xdebeb202000f907b03901c20d806a83201700a004c02440c00490120060010005,22,0x9ea94e927d6174c024176d1b3c3becd0d99e5347a68e8b6d981a34bc6984d361a6f34d46990d2e8609⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨6087,0xdebec8b5ebac7cd183e41ce0e106d03601a80c105b824410e03e01d80c8040016,10,0x392058935503a78914180934c269b0d379a74⟩,
⟨6821,0xdd5e6901f20f6070836c1b00c105b82c0130091034019409a0490120060010005,16,0x2c264b60d1d1528257e5d5cc5614ed29bc41542e9822a00905d749bb9a85⟩,
⟨5121,0x1b22d6383e41e00e106c03201820a804c024410e0600248104062029,60,0x269453782c019b0022a0434d0c10551e446aa49d60d9e354a5f1c71f140134d427b8d321a5d2d9a07687bf860910e616ec7c18f6b02a206440d618f7350a3f547eb031e122869c4b7f1a5e34c269b0d379a742eba061c1ab8084001e28b048108ed13f227dc3e1137715345a9c79e0cba⟩,
⟨5121,0xd9103e41e00e106c03201820a804c024410e0600248104062029,46,0xb7415201d624c0470e0faa064a01440d6150521e663dc39306570c9c16ec2e4855c23ac04ec16686430cac04403049a5d34c869a8d3714012d4e2a6879e16fe2eba061c1ab8084001e28b065d090211da27dc3e11377⟩,
⟨6087,0x66902380cd04c024411a05c0208080030005,5,0x3d70ba6045496c8422⟩,
⟨3078,0x1babda76c8b53610007c83841b40d805c02c0140098048821c100068030816809204101f00a4040018,45,0x31c10f65fb47c1953331065f60b6d9809180c5b88d0d1a3b333c6670ccd90e92f8e37806cf0d211c0e382470d005d054c34ec74f1a5e34c269b0d379a74030e69c4d3718de323c0144c7b9a8506ae02100078902⟩,
⟨6821,0x6eaf69db210fc03e41b00c1033018409a041,4,0x2eac6a486270f6b⟩,
⟨6823,0xdd5ed3b645a9b07c83841b00cc06082600d006102d812408203e01d80a4030005,42,0x364068c197a41187bc8a472e5408a4d231a3a354a53c4c560c4e1ed60e88a6f03420ba636b868f8204008e3678d2f1a6134d869bcd3a175d030e0d5c0420cba120469c4d3718f7323c64acd428e5f⟩,
⟨6824,0x334811c066826012208d02d8080030005,3,0x23096c8422⟩,
⟨6831,0x669023809c04c01840b603c01d8080030005,3,0x1c3809085d3⟩,
⟨6823,0x6eaf69db22d4d83e41c20d806082c013009104381a00c205b024810407c03c01d80a4040018,31,0x52eca99952025745398a6f1aaf34346788cd819a933386674ccd199921d26aa09d61aa72dfc003cd2f1a6134d869bcd3a175d19744ddcc6f1a85⟩,
⟨3078,0x6c881f20f007083601900c105402601220870248104062029,46,0xccf1a1c21d246d0be38d9e1a42381c70d005d054c301869d9aa7323c63784f71a85037a3f547eb031e12280578d3701f103f85004b7f1a5e34c269b0d379a742eba061c1ab8084001e28b047689f913ee1f085039377⟩,
⟨5121,0x6c8b58e26707c83c01820a805002600b004902080c4052005,35,0x43408a905529bc5cc04fd16cd1f063dac51e81ac13dc63dcd2e9a8500a03f547eb031e122869c4d2f1a6134d869bcd3a018706ae021048108ed13ee1f0854d16a7⟩,
⟨6823,0xd3602600b004101c0080010005,5,0x65600a01824d2e9a64⟩,
⟨170,0xf907903c01c20c806082a010e049,60,0x2f045db86c50d9033f06794ccd17c321d23780be38d211c0e3678153005d1ea06478c6f17f61e783ac4d428135280260247ea8fd6063c2450d371a6a354e6088c0a0e95180c4ddc8760a8609e21f084fb88ed120432e81bb0a2c01540d5c0421a5e34c269b0d379a74019e061c041800f⟩,
⟨886,0x1a6c09404001f20da06c035c1820ba050026c13209603400c0052008,12,0x33ae4ef054093f32d3e5b1453d087e15320c9019396fe⟩,
⟨2682,0x8540aa04d0120044010005,4,0x34081c04a0114⟩,
⟨2694,0xdeb6ea73a013608b04001e40e106c035c1a80cd06082e014006702b010007c0370130078030006,14,0x57f105b0b2a5420a828c200c1a678c78b151004b61c987ab0c38⟩,
⟨3078,0x668849611008003841b00cd05c028013203000f8044018008,10,0x79214e63438386837886ef05661be8d2e0f56⟩,
⟨2694,0x6b23537a6c09484001e40e106c035c1820b804c821c0e405602a8100060029,51,0x21845430a7b17c243849f68c20213a4ef430699e333b03c58a880726180c3d80105001a0122367853d18c2318a63f8c7b18f531e263dc00901871fe469b834014981eac5c6c727811406a6129c88a984918705138d2e1a5d34c802100079176⟩,
⟨495,0x1b22d4de9b01f20f207083201820990438100060029,57,0x15542ed85f4cb1418661e503c94cf294ae280052b0d1d1a3929323080a9111b5230e50e0a25860d335c5ba0b7016e228943ea81bb0a8622ec0d4c7278e57094e389874f111503de6124b8d8eb31eac526061c16fe0108003cd3a175d1ffa69b8d2e1a5d34c81a00a271481⟩,
⟨886,0x369db22d63e7404ce12907c83c81e00e106d03041320900438104060029,37,0xb18278c521caba987f30e245c8ce999a433464f986590cb309be1faca1404ce194e23f8a419a3e08125bf8bae9a7134b65138a408a9a22ea5a9c2539a5c34ba3f1cd4298f7⟩,
⟨1033,0x19d008003841b60d806082e016e099048021c082021,5,0x7e3196450a0a271175⟩,
⟨886,0x6c884ce12907c83c81e00e106403041320900438120060029,29,0x16ba20a8329c64a84ce08120dd868c8fc7350a63dcb7f175d1fe43ff4d371a5b290207bc68c0a9a2d4e129cd2e1a5d34c83458d379a74⟩,
⟨2302,0x3645a9bce8099c2000f907903841b40b8050026410e06902080c0052011,26,0xc6002b505cc378004907030b00487026f86ef277a6024b7016e234e8061cd371a5d29022408b5383530108003c8d88faa⟩,
⟨4332,0x3591a9bcd103841b00c104c804401a005,4,0x1b3c0250048944e⟩,
⟨886,0x36440f907903c01c20c806082641200870300120060029,38,0x7e38924350a0c3cc6202bb21d83868791040911fc51287d500e906ec0d4c25396fe01085d740c3800f1ffa69b8d2e1a5d34c85138a4089022d4e3cf065d01ef1a2c69bcd3a0d18⟩,
⟨886,0x1b2207c83c81e00e106403041320870300120060029,51,0x6a981138da41b3c37807b78fd61a326a5488d0faa30fe40283b0999c305c521cbab99a6347c2c68b5a96ac17c2497c3f0135622364d7886d037622ea5a9c54d0f3c001e5d74d321a711fe43ff4d37144e290232e848101ef1a2c69bcd3a0d18⟩,
⟨5121,0x1ac8d4de9b025011007c83c81c20c1054026412006102080c0052005,23,0x520c8da051e1c3468707d502b505761bbc07490ec099013781a984a72dfc0210bae9a5c34ba6990a271481⟩,
⟨5818,0xce808743200c105f82c01220880438184082021,5,0x6f128c21bf03951a5d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨6833,0xd916b1f3a00f907903c01c20da06082641220870308104070030,35,0x40d4ba19714208c5cacc3c8fbd310651883b696ba17c25480d1e911c2dc0669ccd19a473482663c85490a8214a4298b7f175d1ffa5138a408cba1fac3d0486d135e⟩,
⟨6834,0x1babda76c874d810007c83601820a004c824410e0610268104052027,16,0x10c22a64d49110a347c1bc43779a9102de5bf80079a5d34c832e8c6f1a85⟩,
⟨6835,0xdd5e7402000e106d836019a0c105c02641220870308104070030,15,0x6108a9987330e06687039306f126aa5f68d431a9827586974a27135e⟩,
⟨495,0x1f20f207803841900c1054026410e030,34,0x4140faa35646a446cf1ab335625004c7b98c4350a3f547eb0f4106ec24080f796fe2eba061c041800f34e269b868c1a5d34c834580551a6f34e8033ca271481⟩,
⟨886,0x674049610007903601820b80500264122087,2,0x88a9849⟩,
⟨5121,0xdd5ed3b645a9bd3603e41e40e106d03041740b004c824410e061,38,0x9e3157530fe5a507b7910a27cc3dcc3789a9202de68f488e0d9e2dc0669ccd219a3331e6a5485490a8214a003cd3a1a7134dc697486d18de350a30e01bb1481289c6990bae96fe⟩,
⟨6802,0x1babda76b23537a6c12503e41c20db06082a013209104381a00c204d01e00ec052020,40,0x278c558880501810ab04ae4cd319a42d302a649de13ba00e053b42fd910a27cc537818406f135646a440b796fe2eba061c0079a7134dc6974d320680289c5204c6f18f7350a240861c0ba0⟩,
⟨6833,0xd3604782380e106c03341820b004c824410e06101f00f0076020,20,0xb92161092f8eba334a1a7429e811133361c983789a95350c6a600079a5d34c8513886d0ba0⟩,
⟨495,0xf907903c01c20c806082a0132087,46,0x7d51a9235223678d5894011e7843fc5d009ef0f8427dc4fc890218700dd8c7218de350a129c7ea8fd60a24289451601ef29025138b7f175d030e020c0079a711fe43ff4d370d1834b86974d320d16015469bcd3a00cf⟩,
⟨886,0xdebebd3591a9bd1f674049610007c83841b00b8054028013009002a80c0052005,29,0x14e61b3c1bc405a002c1e485ba46698e1a1f540b740e184d507166344c62018734dc044031983550c1202107ab1849094e6970d2e8821⟩,
⟨886,0x6bd359024b08003e41e00e106c03201700a8050026012008702a8120060029,52,0x2d8a3bfc54c94e6244c5fa404806f11bc0005c06005211c3417246698d9e09aa046c0e18a7a3184633cc7a98f201ba250868c8fc7350a0dd841084a7030e6970088063306aa1824d2e8084001e3d585be971b1746699068b1a6f301869b868c0e4f⟩,
⟨4351,0x1b4ed90e7f33a012908003a41820b8058028013007102a81340800380120040010005,24,0x2586677caba987918303dbcb15802b12c2391004d809d0834108800b820702201824d2e8c381f5463c8c6798f5⟩,
⟨886,0x3e41e40f007083601900c1054021c080030,53,0x6f10df453983930f241e2e4eb06cf10ff1fac3464d4298f706243ea8d0e0c01180a4e5c297037634ca393c5be8e9e1c622e8cc24971b1d6654f07ab0c382dfc5d740c39a7134dc346031983550c1207bcd2e9a641a2c02a8d379a74019e02100078083⟩,
⟨3073,0x6ea758f9d0cd204601f20f007083601820a004c02400c005902080c0052005,32,0x29e205d482a1a9f192a1338c790fc7031e6300c6d1a850e4c16ec16b813215340b9079e018734b604401aa80841974129cd2e011b104218cc3049a5d⟩,
⟨4351,0x1bd7d646a6f4d810007c83841b40d806402f01700a004e826012006102080c0052005,44,0x15004fb45f092b603b81d9807c99b433b01d605c08d9e2dc400d443f009408443ea80c782b607166438c7b98de31886978d309a6c34de0d5404204a734b8172408d88210c6619583049a5d34c83a2c7020c6a⟩,
⟨3073,0xd9103e41e00e106c03201820a8050026012004802080c0052005,55,0x1d985c0872d0588024c12f190a004c6308c6284ce31e663d4c7880ea1a323f1cd4290ff29bc3ac43788e261c083a2c264066118025bf80091a5e34c269b0bae8ff21ffa69b868c1a5b06aa02102539a5c18d42cd808d88210c6619583049a5d34c83458d379a74⟩,
⟨3073,0x6c881f20f007083601900c1054026012004802080c0052005,18,0x7020f3c0ee031b8a6c0c01104231a8d370d180c661824d2e9a641a2c69bcd3a0cba⟩,
⟨4351,0x1bd7cd1099c2000f906c030414009f04c025812208e02080c0052005,20,0x20141550b7808731f5420703f887c7060e053809918f72dfc061c088063306aa182404216a7⟩,
⟨5121,0x2000e106c033c1820b704f824410e060,2,0x77813ae⟩,
⟨6801,0x1bd6da76c8b5379a209483e41e40e106c030413e098048821c0e20680300104060021,39,0x3dac7bc0ad413be3b3c82a105b1bd03be0d549a9b25b26a88d5193ac1b3c27083f887dd34e23fc87fe9a6e26ee2a6887991772a0a65fcc78996031e63780a0096a71e7832e8bae9a74⟩,
⟨4351,0xd9103e41e40f007083601900c104c024410e0600240104060029,60,0x12d210204e1007e0a8e005cd4a0e4419a64e5c2df0cfa0c9c04c41669aa7009e6a446f0140132c064ecc5a18f331ea63c818909421fac3464d4290ff22ee43cc39316a715340b9079e10302eba061cd389a6e1a30044031983550108003c65d06560c126974d320d1634de69d02971377⟩,
⟨2152,0xdd5e9b04cc2190db05f82ec14009403e418209604001c40bc05602080c0058029012008003200a,18,0x82e0bcf14a42a1054c830a0c5e0eb45c0876510d040c0188887e060e18cc1aa98f0⟩,
⟨2152,0x34d82660db05f828012807c832018208003901c40d205e02b01200820300148080032005,27,0x16d83b3026512d2258c434196631e03d707b00d19124824c40091a7134dc34602e482cd0cac044018883070c66061c1aa8084⟩,
⟨1681,0x6c8b58f9a210e87f03d819c0cd05302380fd07c83c81e00e707203841b00c1050026011806c02e016c0ac0500268110082005,19,0x58a0b0c069129645d68bad92ba1ae41b20a7892be197a6a246e3175d19743ac4c561730⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2152,0xdebec881f20f207803841b00c806082601220870240104060029,84,0xb6e2b580ee105c05d85c64823139719665d6c87497dd275836783489a46344868e8d1c975620aa108863d001c1ee833607bb0f7f1f0633f47ea8fd610d066d0cd719d8333c5b887d5030706220e2ccc2997e32566438c7b98de20605bf8d36175d030e69c47fe8cba26ee3d5c7458e831d0c38100e102cd02203ac4713030334dc3460027881621fe18cc1aa8084001e19583049a5d34c83458d379a74⟩,
⟨6801,0x86041820904001e00e407103781a00a80500268104070030012008002800a,14,0x2ab87660eb02e041d509991c6a3d804b70dbb138a64284e91960⟩,
⟨6802,0x1a6c104850010007803881b40a804101e00e006c030012008003e014,6,0x71a897312e0155c3968766⟩,
⟨6802,0xd36082428011604001e00e206d030816c0ac0540260104070036018009004001700a0040010005,13,0xcd9002e25702040bba12d26a48a82025e00246364c5a1955⟩,
⟨886,0x1f20f207803841b00c806082a010e030,65,0x1a9b25b2539882d86f107601c9803f075823ac6a489d60d9e352227484da196032146314c7b18f331e463c418909421fac3464d4288681c4c0b340278e041d160708181881621fe14b8600865619740dd8818175d030e3fc87fe9a6e1a30044031983550c1207bcd2e9a641a2c02a8d379a74019e02100078083⟩,
⟨2152,0xdebed3b645ac7d3603e41c20d806082a013004802000c4052005,37,0x16c3153261fc18d0f6f1ed6082804700993018393cd328faa1d3c38c45be96e2347c2e8cc248eb31418301461c16fe2eba061cd3883550c120210253851234b86974d3218f7⟩,
⟨3073,0xdebec8b58f9d008003e41b00c10580280130096048821c0c005902b0104076029,28,0x2dd0548075893011c4c3ea8722150521e605442ac07262d4e2a681720f3c2dfc061c088063306aa1824d2e8084001e6344c7b8cba⟩,
⟨4351,0x1babce804001c20c105e02e016e0b0050023810005e02b00f807003601700a404e02400f005c010006,13,0x1300063866d4132826733bc63b8a9018c82a0a097839305c9⟩,
⟨6804,0xdd5ed3b64210007c83601820bc05b82c0140080032017807c038014809c048008,8,0x2a505b40b5a831c30fe21ec7b78f6b⟩,
⟨4351,0x3757b4ed90e9b01f20e106d03601820ba058028013a08e04001840bc056026810407c03801b00b805202700b8050010005,24,0x294e4ae8cda19ae084468f8a78801c354a31381048f7335281d3487f8a992dfc0048bae818734c86a1465d14de⟩,
⟨1681,0xdd5ed3b645ac7d3603e41e40f007083601820b0050027413008e04001840bc05c02d81580a004d02080f807602e014809c02e005,34,0x3488422348c6890cda19ae003868e8d1c9a3e1ef231381048f7f354a3e0c7b588610ab043fc0c39a71022018cc1aa860934ba699004218de32566a145d00eb1⟩,
⟨4351,0x12504001c20d806683041700b00500274122087,17,0x14bb2a66548095d1a1a33c466c0cd4999c333a6668ccc90e925b253989d614de⟩,
⟨2970,0x3757a6c125070036c19c0cd06402000e106082e015009d04b021c10005e02d80ec06c031,25,0x13ed14aa4ac896c0b94294e28ac82e150517344dbca8e0a9934d0129cd2e1a5d17403ac4a9004ac0a24699051614de⟩,
⟨886,0xf907903c01c20d80640304150087,79,0x3e2867e88511eec28f42ac0b1b173466d0cd719d8333c5ba0b710faa06101a446cf10ff0de22e4475885441c4c38107430e8306063d5c60085c9059a6a9c02789ef11b4281c3e109f713f232e8434190431ee6390c6f18d1350a129c2560fd51fac14485128a2c06ec40c0b7f175d030e3ff4d370d1834b8044031983550c1207bcd2e9a641a2c02a8d379a74019e02100078083⟩,
⟨170,0x7c83c81e00e10640304150087,43,0x4ae8cd792dc2264237477496a7293e53b4a6f0f3c0fe207081c281b1354e31a832b0c3830926024c1118141d2a0dd81aa8633022018240f79a5d34c869b868b0d180154020c042000f34de69d0067975d⟩,
⟨886,0x19ba12583e41e40f10740384182099,12,0x28865a08a9816e8290617d4340145d289c5d74a408f56⟩,
⟨1681,0x34dd9d10e004001e20c105e02e0140040,6,0x60c968434ca698ca970c38⟩,
⟨886,0xd3703e41e40f10708304132040,18,0xb410c2e0d224fbca971868277a678cc41187a31160dd8a2e944e2eba5204d308c38⟩,
⟨1681,0x674049610007c83c81b00c90608280132087,6,0xbde91ac22fa6124b8d9498⟩,
⟨1525,0x7c83c81d00e1060826410e040,16,0x235817d4340144e2eba5204d308f56187002a81bb1a6c34de69d006795d6⟩,
⟨886,0x3e41e40e1060826410e040,28,0x1e3e5a9c8549a17288a66a0c3317bd2f6a5edc2fa9a6e34d4699034890df01540dd87ab0c38289c5d74a409a6c34de69d006795d6⟩,
⟨831,0xd63ea6f3a00f907903c41c20da06082641200870300124060029,43,0x686c19f8fd1347a68e8d1c9a3e31846364d42945b31ea63c8c7b90e321c260249f9819b215246c88b088fe2eaa5174a27175d29023fa8b538f3c19740dd803c9a6c34de69d006795d6001e129cd2e1a5d⟩,
⟨1525,0x6eab58e10007c83841b60a004c81c00c004902080c00520200088030010005,10,0x15b18c21c3463d4791019b2894245c7e89481⟩,
⟨831,0x6b1f5379d007c83c81e20e106082641200870300124060029,30,0x7c91a21b3c1e10c6f18c4350a17d4204833f28ba5138bae8fea2d4e3cf065d037600f269b0d3790ec2902129cd2e1a5d34e8033caeb000f⟩,
⟨1681,0xd63ea6f4db9d007c83c81c20da06403041320900438180092030,54,0xb310fd12faa58c03a8002a2c2632cc22411b80e4c3780cec15102fd268e8d1f13f72d8a0638a2d90e321c260249f993ed0b0042a426f91b222c25d54a2e944e2eba52047f511752d4e3cf065d037600f269b0d379a74019e003c2539a5c34ba0cfc0f795d6⟩,
⟨2152,0x6f5b7539a211884702000f907883a01b60d806082dc1400990438134082011,8,0x20a832a806191b50dde66a0a2e800f⟩,
⟨2152,0x1ba9d4de6881f20f207883a01c20db060826410e0600180080022008,29,0x16cc33465bb0c1711b5347c21a0c6c98bf3188367815b17d51c343c88a25145d289c5d74b538f3c19740dd8876148134e8033caeb000f⟩,
⟨2970,0x1babd4de7401f20f207083041320870300124060028,6,0x928075034e8033caeb0376⟩,
⟨831,0x358fa9bce803e41e40e106403041320900438180092030,28,0x81221a03488fd1119c2e6819f945d2eba52047f501ef1fe43ff4b538f3c19740dd803c9a6c34de69d006795d6001e129cd2e1a5d⟩,
⟨1681,0x19a2070836c1b00c104c804401a005,5,0x14ed0de2025c049144e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1525,0x1ac7ce804401f20e106d830413209004381c00c004902080c0052008,22,0x7d5144a03363c88c7b8e1a350a0aec2fa869108125174a27175d2902003cb538f3c1974129cd2e1a5d⟩,
⟨831,0x1ac7ce803e41e40e106403041320900438180092030,47,0x3c9070d0ec634360aec05f1a3d01241c0ca2d86f130124fcc2fd84df23644584baa85f53180636819788ce34d40cfc340145d289c5d74a408fea03de3ff4b538f3c19740dd803c9a6c34de69d006795d6001e129cd2e1a5d⟩,
⟨1525,0x34dc26711884001f20f207883a01b00d106603201820b00500264120087,21,0x12c12c262c68d1d1a3921c643849699520236a497c8c393382870678ccc919a828ba2a688ba96a7⟩,
⟨1525,0x7c83c81d00e106d83201820b004c824010e060,24,0x2d98668cb76182e236a68f82fa97d51e445128a2e944e2eba5204d361a6f34e8033c0f795d62d4e3cf065d0376⟩,
⟨2970,0x26707c83c81e20e90708304160099,15,0x2c40d1c93ef30cc4ef4a2599e3310461e8c45945d289c520454d16a7⟩,
⟨831,0xd63e7401f20f20708320182099048021c0c0049,55,0x15542a1105431b46360c6f152c2a38160050913380dde4584b62818e1ce45ba0a419755301217d4a9591b1173443b051e9a6a13d81f084fc851214580cfc253945d289c5d74a40800f34d869bcd3a01ef34b869747f90ffd019e5758b538aa115343cf065d0376⟩,
⟨3073,0x26707c83c81e20e10608264122087,6,0x5cd111327385174a27175d⟩,
⟨4514,0x36420f907883a409004101b80a402200a,5,0x18f7350a0df068e0faa⟩,
⟨2152,0x6ea75379d007c83c81e20e8070836c1820990438180060008,13,0x86808125174bae94812d4e129c6008f3c19740dd8d2e1a5d⟩,
⟨831,0x358f9d007c83c81c20c8060826410e060,43,0xad4c610de031ea48701be04df301223f8baa88682362468828908ce21d8345868c006f067e129c60096a715343cf0a2e944e2eba5204042000f34de69d065d037603de6970d2e9a711fe43ff406795d6⟩,
⟨574,0x37adba9cd108c423810007c83c41d00db06c030416e0a004c821c0c2041,8,0x195441508da823e335051740079175⟩,
⟨574,0x6f5b7539a208e03e41e40f107403841b60c105b826410e061,10,0xc3596b82dd868f811f145d289c5d74a408376⟩,
⟨2152,0xdeb6ea75379a211884701f20f10740384182099048021c0c2041,18,0xba79a4620a868e80608703047a46d4377943833505174a27175d2902003c2539a5c⟩,
⟨574,0x358f9a207c83c81e20e106d83041320900438184092030,48,0x20b62ad8b78876b33465d588da9a3e10d02a84448823e34d4233848b806335003f44d39191a31b26a14c6018bf31880ad869d86911d625174a27175d29023fa87f90ffd00f269b0d379a74019e575800784de06ec14642539a5c⟩,
⟨574,0x1ac7cd103e41e40f107083041320900438184092030,33,0xe2607b00814c6c8032012462fc0c70e720de203c8c0485800bf646c88b09755047c1a00a2e944e290201e4d361a6f34e8033caeb000f09bc129cd2e0376⟩,
⟨2152,0xda76c844620f907883a01c20d606082e816e0b004c824010e036,29,0x16622faa4bac9699613259668ccc388a8021c268ecd1d1a392d9a4fb492f91b514d450e09de944b33246760cd4145d289c5d74a409175⟩,
⟨2302,0x23007c83c81d00e106c03041700b7,5,0x186b2d705bb0d1f175d⟩,
⟨2152,0x6b1c1f20f207883a01c20d606082dc160099048021c0c203c01d80a004000c,17,0x1a7235006a5c434143811fc2c6ca2e944e2902003c06795d606ec69c47ab8ba0⟩,
⟨3073,0xda76c8b58e11d05b01680b005002480f807003701900a00400140088030010005,20,0x15d238987ad8851040a081822a0018055e062c03198c1323463f8c7598db31b46360d388ffd⟩,
⟨3073,0x1b4ed916b1f5379d011887802000f1070836c1b00b805b0280132061024810407c03c01d80e006e0280088030010005,18,0xa9995122faa3b181ee80c107ae30042c006ef28704ef4d2e84de0a3234ec7588a3d⟩,
⟨2152,0x6d3b58f9d007c83c81e20e8070836c182099048021c0c2049,62,0x95c86f125d658647a6803204d059f4b3b966d040c06347c899b030ee3dbcc35900c3348668cbab16ec305c46d4d1f1a32344e3004a2e801234e201e44fc89e809f05128a27175d147a2244434182421d869a82891481001e27dc51604de09e2129cd2e09ec047c69741bb1a6c34de69d006795d6⟩,
⟨2152,0x358f9d007c83c81e20e8070836c182099048021c0c2049,48,0x170c1d2882e105520181c98b789756305c50d8cd19a3e0bf650e0cc29a97350a3fc0d4008680d005174a27175d19743ff426f0a2c13f227dc50384f113d80dd8d361a6f21d869a8289023e2902129cd2e1a5d34e8033caeb000f⟩,
⟨3073,0xd916b1f3440f907903c41d20e106403041320900308104062005,20,0x2e9e6a38d228240350a6198a1c188e310461e8c458faa28ba5138a4085122bac129cd2e09f9⟩,
⟨2152,0x6b1f3a00f907903841900c104c824010e049,52,0x2fc061c4b31165835005f54d390d9e2df268e4d4b80470dde512c8da85fb031c520cbaa980910d046c460090ec174069a84f604f113ee1448516023e09bc01e4253868028ba5138bae9481001e69b0d379a74019e0dd80f795d634b86974d38833f⟩,
⟨3073,0x7c83c81e20e10608264122087,9,0x188b26aa444c9d9139c28ba5138bae9481⟩,
⟨4514,0x19a207c83c81e20e1060826410e01c,31,0x4bac96a167d2cda5a04a1e198f30ee4ad8cd193bc27744efcb76182e29da17ec9f314de2906622cd1f1a320de21bbc340145d289c5d74a408c01⟩,
⟨831,0x1ac7ce803e41e40e10640304132087,14,0x68b04c810d00cfcd379a74019e129c6009a5c234469740f795d6⟩,
⟨2152,0xf084001f20f20788360140099,5,0x1866310461e8a251a17⟩,
⟨574,0xd63e6881f20f207883841820990438184092029,6,0x27884a7047c69701bb0c01⟩,
⟨4524,0x6eab645ac702d01600a004902080c0052005,9,0x191c31ea0a980cd9a80122e69c81ab8084⟩,
⟨4688,0x6c8b58f9d108003c41d00e106d83040c204902080a4022005,42,0x6c397d5308036783b68037154809944a9094c31d81154049842212220c1c18880a4056c1340c7b98c4350a46b028c84de09e20048d349a6c34de69d07fe9a6a34c8061c1ab80841204609069d8eb1⟩,
⟨4811,0x369da9bcbb88c41f20f207883a01c20c105d02c01320870308124048008,30,0xc3897e02cb05988bea8d9e3460011cd1e1a390de046d4a1c144b33505174a27175d2902003cd2f1a6134d869bcd3a00cf2bac0dd89a40c01⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5111,0x1baad63ea6f2ee0f907903c41d00e1060826410e06102c0124062029,40,0x107c0d1c7d88e1a040c59f4b3b8f6f30ee668cbab16ec305c46d4d1f1a3225966a0048b9a7228ba5138bae948126924d200c383570108003c5160ba011d069b0d379a74019e57586008376⟩,
⟨5424,0xdebea6c4620f907903c41d00e106082e81600990438184092024,30,0xc3317e02cb05988bea9a301b3c68f0d1c81090b0046d4a1c13bd289666a0a2e944e2eba52040079a5e34c269b0d379a74019e57581bb0c01⟩,
⟨5111,0x358f9d107c83c81e20e8070836c1820990438184092031,52,0x68e386843001132cee21442ac0a3d30ee403080519a3152a5bb0c1716f0236a23f8d1f1a322a606478c821a8527ee2e8047409f914585174a27148134d469900c383570108240869d8eb1094e49404661a6c34de69d01bb00cf2bac003cbae8c01⟩,
⟨6807,0x6b235361e008003841b60d805001840a2049,4,0x2368347c6908e1a⟩,
⟨458,0xdd5ea6f2ee23109303e41e40f1074038418209904381980c204901c00c004e024,31,0x21ac132876d03945d3cd230d9e347404243eb8580236a50e09de99a828ba5138bae94810024003cd2f1a6134d869bcd3a00cf2bac0dd86009a85⟩,
⟨458,0x1ac7ce883e41e40f107403841b60c104c821c0c2049,54,0xa1b07240fae1ccc3b08bba2de24154cd18a952eac46d447f1a3e039463b0488830706220e7cc7b9a8523586a5c9fb84a724a034ec758945d34bc698465d0c0110d05204bae944e1ffa69a8d32018706ae0210007890206ec08f84661a6c34de69d006795d6⟩,
⟨574,0x6a6c4620f907903c41d00e1060826410e0720308124062029,21,0xff0350a6a00a9812cb1740129c47404f1145869b0d379a74019e57581bb0c01030e0d5c042000f⟩,
⟨2661,0x3645ac7ce884001f20f207083681a80b8050026410e036,6,0x5328a95290269b0d379a74⟩,
⟨4811,0x49421d07083681ae0a004f827012c08e,2,0x97f9510⟩,
⟨5111,0x34dd9d109483f813c09c048018409204101b80c0040005,12,0x2f6268c3ac0c893214630882d98f331ea63dcd309349⟩,
⟨458,0xd63e7441f20f207883a01c20c104c821c0c2049,53,0xd9e2e9e04243b09a85122e066c9fb92cb14ca08f8d231402347468e49f793ed0b00202087190e121ba4364a1c144b236a4584c0490a929065d540e511b128ba5138bae948134bc698465d037618023ff4d351a64030e2330d361a6f34e8033caeb000f⟩,
⟨458,0x6b1f3a20f907903c41c20c104c821c0c2049,55,0x6a5c74f00a01c7c0f641090d3b20aa3fa0378174f094e23a04fb8d9e01d2066c084991e31ee6378d2287d70b0046c8d42986628704ef4cd4188e310461e8c458faa03945174d2f1a6106ec300443414812eba5138d351a64030e2330d361a6f34e8033caeb000f⟩,
⟨574,0x6ea758e0fe07e012408203701800a4040005,9,0x75b3214415082d98f331ee066c48b8761⟩,
⟨2661,0x1ac8d4d888443a1f008003d81e40f1074039c18c0c105d02c015a0a6052007401a005,5,0x16581b3c4b0404d8422⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<107 then (if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x7229e801c0037006c1e5c01a8034072800cc0190031006000bc017002d243a00b00159a92005400a40140027004c0094012002300440084010001f003c007400e001b0034006400c0017002c005400a0013352c00480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e6a9c027004d0098012c0250c8f009201200238046008a011002180420082010001f803e007a00f001d803a else 0x16602c805880b0015e02b805680ac015602a444a00a8014e029805289b60148028c05100a10140027c04f009d0138299404d809a013202608760691012e024404b00950128024c0490090011e0238046808c0116022804480882a58021c043008501080208040808000fe01f803e807c00f601e803c8078)) else (if page<4 then 0x1e403c407800ef01dc03b407600eb01d403a492800e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019c033406600cb0194032406400c7018c031406200c30184030406000bf354802f805e80bc017602e805c80b8016e02d805a80b4 else (if page<5 then 0x25804ac09501290250049c09301250248048c0911aa82f8e6abc09089dd0240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c3cd0c8d021404240840107020c041408201030204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f3 else 0x2d605a80b481682a08059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b06a800ab815602aa05500a9815202a205400a7814e029a052c0a501490290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131026004bc097012d))) else (if page<9 then (if page<7 then 0x34606880d081a0033e06780ce819c033646b00cd019903306a4060e8197032c06540ca0193353806480c88190031e06380c6818c031606280c48188030e06180c28184030606080c0818002fe05f80be817c02f605e80bc817802ee05d80d3817502e85abc0df823e02e605c80b8817002de05b80b6816c else (if page<8 then 0x3c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b06a380eb81d603aa07500e981d203a207400e781ce039a54c80e601cb039207200e381c6038a07100e181c2038207000df01bd037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a9035006980d281a4 else 0x44a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea6a240f981f203e207c00f701ed03d807ac0f501e903d0079c0f301e5)) else (if page<11 then (if page<10 then 0x4ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823d047808ec11d0239047008dc11b1aab046a08d01198232046208c0117822e045a08b0115822a045208a01138226 else 0x54a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a01338266) else (if page<12 then 0x5c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b50568301815982b205620ac015782ae055a0ab015582aa05520aa015382a6 else 0x17720c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281849a9406100c1cd570306060a0c10181830106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e5)))) else (if page<19 then (if page<16 then (if page<14 then 0x6c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f033d06780cec19d130606720ce03808337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c941920323 else (if page<15 then 0x73e0e781ce839c07360e68d56839907300e5c1cb039507260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838307046a441c089a6070047581bf837e06fa0df01bd837a06f20de01bb838406ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b18362 else 0x7be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0)) else (if page<17 then 0x83e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282040407080c101420204030804100420003ff07fc2fc81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e0 else (if page<18 then 0x8bc117422e045b08b4200422c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420 else 0x93c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f))) else (if page<22 then (if page<20 then 0x9bc137426e04db09b4136426c04d709aa1350d4c84d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f else (if page<21 then 0xa3a147028d851a0a326a3c28c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df else 0x355415702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a9a15302a5854a0a9215202a385460a8a15102a185420a82150029f853e0a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e)) else (if page<24 then (if page<23 then 0xb3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d else 0xbb417642ec05d7350e3bac2eb05d5351617502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e) else (if page<25 then 0xc36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e18184df86050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f40be617c82f885f00bde17b82f685ec0bd617a82f485e70bcc17942f205e30bc417842f005df0bbc17742ee05db else 0xcb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c4418843100efd0c3e187830e861c))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xd361a6834c86980d2e1a5834a86940d261a48348068f0d1c1a34346068b0d141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a433406670ccc199433206630cc41984330065f0cbc197432e065b else (if page<28 then 0xdb41b6436c0c8c0dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c else 0xe341c6438c07170e2c1c5438a07130e241c44388070f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb08d106eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db)) else (if page<30 then 0xeb41d643ac07570eac1d543aa07530ea41d443a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f94610e3c1c7438e071b else (if page<31 then 0xf301e5851887950f286ac43c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed26a983b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b else 0xfaa5b74d468c7f2d741f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd8799))) else (if page<35 then (if page<33 then 0x1028204c40908111020203c407080d1018202c40508091010201c40308051008200c40108000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc650a03f107e10fc01f7c20487de0fba1f703ed87da0fb21f603eb87d6 else (if page<34 then 0x10a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c08dd2200205c40b0815 else 0x1120223c447075035146a68446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a0853)) else (if page<37 then (if page<36 then 0x119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0010622bc45708ad115822ac45508a91150229c45308a51148228c45108a129c0228044f889e113a227044d889a1132226044b8896112a224c4490891 else 0x1218242c48509091210241c48309051208240c4810901120023fc47e88fc11f623e847c88f811ee23d847a88f411e623c84789a9d11e06ac047788ee11da23b047588ea11d223a047388e6136e13584728a8611c8238c47108e111c0237c46f08dc11b6236846c88d811ae235846a88d411a6234846888d0) else (if page<38 then 0x1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d else 0x1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d)))) else (if page<46 then (if page<42 then (if page<40 then 0x139c27344e609cb139427244e409c7138c27144e209c3138427044e009be137a26f04dd8efa137426e44dc09b5136826cc4d9125d136226c04d789ae135a26b04d589aa135226a04d389a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d else (if page<41 then 0x141a28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e2029827844f009df13bc27704ed89da13b227606f289d713ac27544ea09d313a427444e809cf else 0x149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e)) else (if page<44 then (if page<43 then 0x15202a3c5470a8d15182a2c5450a8915102a1c5428a8415062a085408a8014fe29f853e8a7c14f629e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29905318a620b1a29845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f else 0x15a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a91) else (if page<45 then 0x16202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad1 else 0x16a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b11))) else (if page<49 then (if page<47 then 0x17202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b51 else (if page<48 then 0x17a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9917302e5c5cb0b9517282e4c5c90b91 else 0x1828304c6090c111820303c6070c0d1818302c6050c091810301c6028c04180630086000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf306ec2fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd3)) else (if page<51 then (if page<50 then 0x18a8314c6290c5118a0313cd528c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e1838306c60d0c191830305c60b0c15 else 0x1930325c64b0c951928324c6490c91192056786458c8a191232206438c86190a32106418c821902320063f1a9f18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c55) else (if page<52 then 0x19b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c99 else 0x1a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd9)))))) else (if page<80 then (if page<66 then (if page<59 then (if page<56 then (if page<54 then 0x1aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435240e50d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86949a971a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d19 else (if page<55 then 0x1b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb91b41aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d57 else 0x1baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d96)) else (if page<57 then 0x1c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd6 else (if page<58 then 0x1caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a0d508e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e17 else 0x1d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e56))) else (if page<62 then (if page<60 then 0x1daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e96 else (if page<61 then 0x1e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1df83bec77c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd43ba4a009aa31dd017d47738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed6 else 0x1ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e366aa478d0f191e303c5c78b1aac)) else (if page<64 then (if page<63 then 0x1f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f54 else 0x1fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f94) else (if page<65 then 0x2028404c80910112020403c807100d2018402c80510092010401c80310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd4 else 0x20a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b1015)))) else (if page<73 then (if page<69 then (if page<67 then 0x21266a5484910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b1055 else (if page<68 then 0x21a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094 else 0x22244444888110f221c44348861a86221644288849a982210441c88311052208440c881110121fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487590ea21d26a7887410e73536439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d4)) else (if page<71 then (if page<70 then 0x229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a489410ff224e4498d4611252248448c89111212240447c88f111d1802447088d911a2232446088b9116222a44508e41113 else 0x231a46308c5918a231246208c39186230a46108c19182230246008bf9a9322fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f) else (if page<72 then 0x239e47388e691cc239647288e4833f238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc81ef237046dc8db11b5236646c88d891b0235e46b88d691ab235446a48d411a7234c46948d211a3234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e else 0x241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d006781f4015447cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8ea91d423a647488e891d0))) else (if page<76 then (if page<74 then 0x249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487090d921a2432486090b9216242a4850909921224224840907920e else (if page<75 then 0x25204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125c24b6496892c925824ae495892a925424a64948928924f else 0x25a24b4096792ce259a4b3096512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c9491291)) else (if page<78 then (if page<77 then 0x26224c40987930e261a4c30985930a26124c20983930526084c0c981130126004bfc96592fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d2 else 0x26a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c509899312) else (if page<79 then 0x27204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c181135e26ba4d709ad935a26b24d609ab935626aa4d509a99352 else 0x279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a4191c4e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c91391))))) else (if page<93 then (if page<86 then (if page<83 then (if page<81 then 0x28245044a08140f281c5034a06140b28145024a041407280c5014a02140328004ffc9ff13fd27f84fec9fd13f927f04fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0 else (if page<82 then 0x28a25140a27944e289a5130a25886828945124a241447288c17a0a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a1413 else 0x29225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c0517ca2f145d28b8516ca2d0b9a28b25160a2b945628aa5150a299452)) else (if page<84 then 0x29a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a499492 else (if page<85 then 0x2a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8195022a025400a7f94fe29fa53f0d4414fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d2 else 0x2aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995312a5e54b8a968c6c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a345464a8c15172a2c5454a8a1513))) else (if page<89 then (if page<87 then 0x2b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab9556 else (if page<88 then 0x2bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3a5670acd959a2b325660acb9596 else 0x2c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d7)) else (if page<91 then (if page<90 then 0x2cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c1617 else 0x2d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0a8d966f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c1657) else (if page<92 then 0x2dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5716ad2d585aacb5516a92d5023f8b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b9696 else 0x2e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e16db2db45b64b6c16d7)))) else (if page<100 then (if page<96 then (if page<94 then 0x2eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c9718 else (if page<95 then 0x2f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac9758 else 0x2fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc9798)) else (if page<98 then (if page<97 then 0x3030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d9 else 0x30b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d1819) else (if page<99 then 0x3130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d1859 else 0x31b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d1899))) else (if page<103 then (if page<101 then 0x3230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d9 else (if page<102 then 0x32b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d1919 else 0x3330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad1959)) else (if page<105 then (if page<104 then 0x33b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd1999 else 0x3430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d9) else (if page<106 then 0x34b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a19 else 0x1a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a59))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6720 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6784 : ∀ i : Fin 45, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6829) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6790, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank62082) j)) : ∀ i<6829, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
