import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<107 then (if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x2f8501eb04400c307f090107201f0c0303c00829130403019d5b2eab02bb552b4020080501c3041910040430a302bb685820050631d703a337190f190808080401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a035b30fd03d9111403081113090436f21c25030503c520020518031d0704042a03061201020c07032d01cb2f8502bb2f091721074920140c041b02a201d920010f040b0803048632a9640a0c0614070432a60304190c050b070436fb182403090309070201b50309032118080808090430e301c92a01960807040c060502080b0902060c040903040816025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020535ad01971c0d04060e070501d729120e051006040a100f050c010e050b05080b032c5b30e11c02822c01b418070d1c030c05040310010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,607) else (if page<2 then (0x39d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40200704028f01cc31d21d192a06082f2011100c0301cc30b6301f30102110300f050410080e03715b30e61f30102140200907180c0203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c060201b331a101fc0321204311100807380903050f00,585) else (0x180d04081d0b060301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803012c01cb2f8502db0f09172850051407150e03378a010603c0010603bc042510040331863b040801991c0c030c090135af018a010918070b0e01061b0b0201c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b0802202002021801022d30fa042d01f00a040109012105070a0307020187120330010310100202329601c03f100c05020801022d01f931c109040631c106031728050431c60417030631c1090b0c21070188070333e5091728030185060333e50642030e7706033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a3105420180702110e050c140b0d070231880180043d3b050402a5318801800437251c080c090230a40482120e15050333ad01cf111c03090807021b02bb1601b119100f07035b33ab5b68031510140c090330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f070230da38780828071107190904049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c04050300,581))) else (if page<4 then (0x3192743b18040432c51b03cd0214100807191f0a0236e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b042005035a33de205137050434a601b730030401c02702045b01f631d10f0907061a60090631e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e08210903019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a17080302905930a302db481828180709052f8502bb01c1030636ff01080619050431d0018c351f012228280811100b036001900f091820010f080333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e8200204019f300c24040334e825020432ff506b20051f060303c51b020437241b0a0e05045b30fc03e312060719070c090301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b080c050700,561) else (if page<5 then (0x36e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e8072218030603028e34e82021010204070237820c2c0202050236ff201803030114070101f931881f1c044537070402a5328804082f202907022f9002f8041f14240f1a080231884f350704323b070331884f350704311b21080331880180043706050631880180043c011f011b080304b33288041b09132501031404080c02028e02a53288045a02010306120107130d0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040608040f038507211c05050915090204b332880c2f1404081d080335a6172a04060e10070201e32fda01c4040810030c1009380206083017080a0710010b1602623707071a1a02040121020f0c010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe090e030501a70a0707020f060334b30198020535b219010e04032d30eb01e8480e010938481007080c0301e0100b0404032d32cf018060220138070232d10180700c0606060301d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270c050c00,654) else (0x38c0441060e07060236da250335040303ad0403082d050301c708111c03050201bb061a22040301bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080131b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a0404019b1c0c1904010512080304b52ebb03a62504182a021311100b0302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18010614050800,527)))) else (if page<9 then (if page<7 then (0x31d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f24070601952801c8010d01091b0411080b03048631d8180841270b1e10090502e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101892c31bb03bf0c0427091206010608110823100101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a022ed302a7287a0204183708110a03019d5b30e672020c2f180f0a0a0302a52fc201c41c1f0938040408301f09080e0302eb33ec03300c0a0604049d329c0204081f28110107100b02318a018040200f05035c02fd31d9780f19170a08044330df7a02040858010e09032f9901ed0c740c141c07180905328a260e0c170505028f59019d30e128024d07020f09170a262024040811130430b0360180210712060711080a0401e233c90201b3080a0707091b0a01318a01801f221622060230fa2837202011103f0a07111a0c0136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c031018050800,639) else (if page<8 then (0x3293441b12040233ce06084f04035a31952020210f30070333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d090101b501b501f7319515042018280720030d2c0e012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060301cc31860c2f090b0c190f092f1808110e0231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236e6240c14040236da301d0328050103ad30ce3017100801a0070230a502f160123e050201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b30180030531b87a064017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0234970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b9180e01210f0a090301b5019d32b926013007030e090230a402f10179300503019d30f12030501f08191f062b0724050e00,615) else (0x36e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050202e8338e10402015010b07090201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f060131ca2907107005022ebb02a7287c0408100f30090201fb31861f1c047c060333d23037030302a72ef102d920180709070401cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a018008381705025b02a531860180044209070332b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f0503318c0180082f1008083c0801432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a32050900,567))) else (if page<11 then (if page<10 then (0x1c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281906022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e60903100848050700,572) else (0x34b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c0211707040301c01722030401c0201801060f020808001e01030e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e0a07013801021801020801023e01031e01030e020803010401011e0102300103101002020e0102380103180802030133fe1903050741060233fb42027c30080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f21060d00,458)) else (if page<12 then (0x2ed802b2018038280504318a01804020190503318a0180570a180b060204b52ef102d9011f1f12432306070b0231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f3806025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160a10080336d7010803910f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f08032ed702bb101f090b151807690a0530e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f02080b00,606) else (0x1e302d12ead1902b80315200703070a0d12221c0d04060e140232934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a030401b93709030401e70a08060505025d2d34a107211705050710201c0620060f0203120201c0300f030401f0080703021c060132fe6709281007080a1f0718280c0233a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d0134880180570a18170601328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c0c080800,642))))) else (if page<19 then (if page<16 then (if page<14 then (0x30100202300103100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a012c5b32b7487a0d19080f09011f0707111829110135a30e0119040536d70f0a0f0807190702018701cb31c02f090c0b09010618123e0811281001348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e080700,505) else (if page<15 then (0x36ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a07013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060204b531a51c0401851728070230a403e3380710050201c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f060102bf01af30200a080d07012f8602b27709404406024330df7a064f1101170803049d329c06084304110107100a030c03038908060102071404030c09080c0f0401f90c33090107070203040c0b0230a103bb1f1b020b1207070507090c0201c12e0907040301e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e080706011731873b20202f11080315050e0213050406110131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050210100202180840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030108380202201808090400,545) else (0x4872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811071f0a0900,468))) else (if page<17 then (0x7c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120a020109070232d16b10086d1206032d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1045c410c080c0800,449) else (if page<18 then (0x20043c0301018001032001031001030208020201f00f020304043803014001021001020220020108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a0711060310010302010331910198283f0a070808010e020f0c000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e0800018001017001031010400d0400,441) else (0x31b20117020f082807032eef03aa08137605012eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a2705011a02d917090111060703061f3b260d0132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e02400f0400,494)))) else (if page<22 then (if page<20 then (0x20200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b026e2f8502bb6858050402a132200717014f07045b319602a12f071c0205170102113c200e0302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b394744040201c00f020601c10e3003061b0602338b01802011040430df03d10408070c060236eb3c03090705022004020202a5328a480f05040810030902379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177100a00,547) else (if page<21 then (0x2023c03015b01f730f00180600102250f09021b03d12903032001031001032d339b1f09170a1818270f080b0202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c001972010110600,424) else (0x39637020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507022d31ba4e01f101af3d0408070203100c0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a01038c0441060e07060250741c1f030e20100f0a27241c0d0301c0011f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903032f32fb0a0e0220180712160a031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e030120010310043c110400,547))) else (if page<24 then (if page<23 then (0x4331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288018302023c010238080202040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a137041410140600,461) else (0xf1012060742060330fa5f2020213f0a0718090130a303a317086110060118050203161f09070104872f88029c0f100818030620070a26410e02172ed902ae1c4603071004040709010a1c25011b1202028e028f2ef02d02e3031b04070a490201030612100230fa01a20204183f0a070402bd019d2e31a604020609010603021b300a26200901071008160131e120018503023288010431db047c030201f7319f38060e70060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f090810070202bd32f518091719080107180f111f11080809110120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f0121160c00,491)) else (if page<25 then (0x28b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f03060818180e00,507) else (0x30a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232c40180402707050232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a1606025b019d31e00f192021070e112010110d02019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c1106190800,543)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x18040201e04024331dc020431df40020431bc207d0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b1c02011130060134d4350321040136dd0105039f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e03040434c9033f02011b03031a090033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a0303200103081030190400,429) else (if page<28 then (0x4331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c0201e011b0600,436) else (0x33ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801032d33ad01fc0c03444c07031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202020e0202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090131a90701102028126b080101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f091506015930bd028928101602170702100807123e0910141201039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d021c0500,472))) else (if page<30 then (0x33c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e09070102bd32f20a011b0213050506090803090409073f0a0f140201b532f518091719090e0a16111f1108080f01308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ad01840c171907060201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe01050408301e0700,544) else (if page<31 then (0x19d319101801828441c070130c0743b141d07180a4c090235f760031c06031a070335f760031c060b12070301b55b33e7600324100b03090232ce023b090b0c1117080a262302011b0f0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090132e102c908018841050230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060301f72fd701dd04180e0110091709200809271f100301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f30040402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c0a0710200700,599) else (0x61082f030331f80b1d1007080605019d31d8070110081829080607071108180a0718070a0a042fb3018d01cf020f1f0901260903202002022f890d2a02810810091729090631ba1f060317050831ba1f05010b0f21080809271f0c0201e331ba1f0917091f090916110f0808200f010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c02020808100301133810700402338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e200700,590)))) else (if page<35 then (if page<33 then (0x2eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c40103383b02032540020120043c0301018008020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c030331d028170901071007090903328a01042eef03b30204329c06020432880105020408030331f5031c0407110703064f0a0231d01f091709010717080431ef200a1b031206032f8602ca2029040631d01f200a1e050504080f200a1b03080a090331d01f06031709011e09090a0332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c082f2020210600,400) else (if page<34 then (0x373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c0182718050427041418096706014302a50915202202090d090227041418040307071108180a07110e0a0a02019d2fb5029c300f0a0710030c0901660d0131c3302047040232b80103432eac03b33740210600,476) else (0x329b0e7203023384101a25630502309b01bd221c03100d14510e0a0101e333cf182011080f1227170a0435de0711201910113a040904018934a91820191008093b0308110c0231fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060101804335060111260700,408))) else (if page<37 then (if page<36 then (0x31fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731030407020f19071921070234aa0731190810060332fd161a030706090801020904090d023288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a13070458070235de071109171910070a3a0408190d0132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710303370920510612060130c702b30130070184060233ad0704057b050233b80e720e280500,531) else (0x36d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c060335aa0809101718060135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f040330a302cb0e1a17091008071216400c0208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905025b33ce07020f091729070a0a0734a9090f0910071910080916111708110f02019d2fac01fd282820081002020b0a1f280e032d2f32c3290e11090116091f12151c01151011022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a06035b019d31a9382830302e0307070b014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a302da3010040233ab0104019d329007090189280600,545)) else (if page<38 then (0x19d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711050433cf0870100807073108012d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee101001871120290800,393) else (0x3e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20c022c0400,396))))) else (if page<46 then (if page<42 then (if page<40 then (0x35af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f6081018050330e601802f14040811070103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f200819050430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808072f0b00,554) else (if page<41 then (0x1ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040134aa07311921570601018858338e104011500701339f1d1040110f09070201f00f03020438060132ac018047183105012d32ab01ff1809170a370f210a025b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b05042d32a501d32b0518140c410f0a0432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f05051720300700,487) else (0x10d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c622154004011004020202023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820310400,426))) else (if page<44 then (if page<43 then (0x1c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a090318019f06182307170118090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f07020280080907200a26070301942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f0307070a10560a360a00,626) else (0x34a20f31482105032d33a901ff080404348821780e0119060334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080331d94e0201fa020518071e021d2b0c0435901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c060020634881810306920060201f8030413020a02041c01370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276360600,494)) else (if page<45 then (0x3801c705132005050717620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d09012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a0a370900,527) else (0x34a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e110a0132a4200180410f0f050c08010230fd02cc06085719070303f17130cd3c1818103f080201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c270505071069370c00,537)))) else (if page<49 then (if page<47 then (0x34c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b30180083820380700,504) else (if page<48 then (0x32b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c040201018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606203b0800,526) else (0x2b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e480801071120281205022f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301041c200301019d329b096c040230a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa0838470418203e0800,571))) else (if page<51 then (if page<50 then (0x318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050234e04b027c071e0e0c080102ea0408090d0b0303092110440c022d32ab335301ff0513095710250b0c0131fa1937091f050234a506780718050333d85101930418050233ef070204019e32a929061f050333d10197071104022f8502b3018040040334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f0a071060400800,531) else (0x34a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d950470402319502953b0920081007080a260b0235d80677030331cd02830816401a200702021e0202041c0202081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db2750190602028f33ce090f05041721011e10110c0233cd0c2f410711081f08012d31bc6f01fb04211750131d0a0101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d001050008018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf01860277210116410900,528)) else (if page<52 then (0x42002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c020208180202101060030101fc0408090d03170a175f0a0132f93d180657050101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060131d240330233050135ab027b1030410600,385) else (0x33d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b90631074405021001020820450300,424))))))) else (if page<80 then (if page<66 then (if page<59 then (if page<56 then (if page<54 then (0x33cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030101f631d807011020281226180a0130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903032d31bb01e01f0603383f08031b03cc021c0403101002022d339b1f09170a181808052d339b1f200a18021616110f0b021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f020332f4180701019105015b35870180480400,400) else (if page<55 then (0x31fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e03022d31bb01e01f0603083052090231bd46019a1f091e06065b31bb46019a1f020502040b0f1a053b12024c110001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d701870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f508780f040233cf06027e040335aa0104038c010433d50277030432fd284f0709050235db01032d35b0020333fe0820490400,530) else (0x1e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101e7090c0309171c454c0900,456))) else (if page<57 then (0x2021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d101890303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e010905032d31cd01ed060e050401ed060c020738404e0800,362) else (if page<58 then (0x1e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f09032f33c70e110904040f0a180e0a270a0e0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e030110041c510400,410) else (0x1800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070906012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852560600,391)))) else (if page<62 then (if page<60 then (0x35a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07026020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc0103041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a0600,426) else (if page<61 then (0x2b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a090201f91f06031a1e010936090101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08031f05010b0f05061f09090e04065b33c70e1104050b0c0a180e0b03011e0a0737080a0702070a07061307111709090a02011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32490810600700,624) else (0x2027c03012008020202060202040478030120100202020e0202040c02020808700301043c020208380202103040030120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c0202080810030131c201890f6104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080204180908030c0a17080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e1103060407070401e01f0909022d013f600900,436))) else (if page<64 then (if page<63 then (0x592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea0180020120027e030120047c610400,367) else (0x18934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020235aa010403940701080401100402020202046904006f2ee50180680400,415)) else (if page<65 then (0x18934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e1008013395201110120f78070001800101020602770400018001012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b020180700500,409) else (0x2d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de20040230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba4031780500,513))))) else (if page<73 then (if page<69 then (if page<67 then (0x18d0401cb040d050531dc01af140c070a06055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e02203207012eef039d022604012eef02da400823050101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f07020117020f0828060309030418081117070301e9070907080b060101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e0100807030186060001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01807c0300,485) else (if page<68 then (0x2be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d100f090101870a00,541) else (0x9100f110810060402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200703040b1d100106050308019f102024050402ca49020501d70a1a0304140c111304050302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f0703011e0504080f220e080302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a040c040b410101870900,442))) else (if page<71 then (if page<70 then (0x5b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020502a407110818050501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719080502ca1f090b0c0908100804018d01d6030709070307031902b120410404019d2eeb4a029c0f10081809190a0407070a0706030807111801020c0d022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f30050307011020280503018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac2237030402cb0e1802170918070402d908200305019e1201ce1f060308011f09050708090729081007080a01870b00,514) else (0x300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a040331a21f090b0c0901071309030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c02718180a01870700,497)) else (if page<72 then (0x1a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c07080430060201f731d7071119072807021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050207020f1907190f070201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a070709071201870b00,431) else (0x18801b629020f050331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070134aa0731030334aa071120040307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807032d32f901df030501af30020502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f05036e01fa0306152021070301c0031d031b050301c00f11070404241f0104170503266401c0071110170a071001180c010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e030401bd061a0a1701051301870900,505)))) else (if page<76 then (if page<74 then (0x19101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070132b32801c8010d010907090f0a032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201f709190f0818060231f3018801b61a0807060408070d0b04110f2201870900,541) else (if page<75 then (0x1b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180f0901880c00,555) else (0x400103200103100202018d04007e01e0110b0309060201e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c0301103002022010020238081003014004020202020c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204033e01880800,430))) else (if page<78 then (if page<77 then (0x1b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e060402ca0711101a011d0704019f1e2a17010906022d02bf043a04052d02bc07033705051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c0440030120023e03012001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c03018d0500,416) else (0x4010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d0901028003050c0420110311090201c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310010302043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e01050438018e0800,475)) else (if page<79 then (0x10021e030101f00f03060734060240010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d92117030302d90818081005031001b01028070907070202060202019f3030040801910600,443) else (0x402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030104080907140c3007015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b050301f30c0907141d060234a6040711090f08111f090140021e01910400,423)))))) else (if page<93 then (if page<86 then (if page<83 then (if page<81 then (0x1c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152904061e01940900,427) else (if page<82 then (0x31ef400202083802022f85038a0203202002022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e1071110380502338e18020302bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a8071110190701170802018b01c02602171110070202d9210e030302d928020430d60a0e021e0a0709070901400103200206030134a6041844040201bb061f011e0502018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030103c00102081010030133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d18060101970600,433) else (0x2b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b0030407290502338e010332fe10180302338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020102ee07010808201117080110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b01990800,414))) else (if page<84 then (0x1e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130019a0700,408) else (if page<85 then (0x2043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b0502019d31d404080910080f111001019f0c0001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d0602018101c11d03160503070102b23c0201041806020202019d030001e01c03030638019c0700,429) else (0x2b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f0302040830070133ca0418050103080708210a01018b01c31c2003060602018b01c03f06031806014f3c01c30319051b07031d02cd0407010907081809031d02cd040809101711080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050229273a01c3040810200a090301c11e2005050710070121171803024e01fd3f051305021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220043c019f0400,495)))) else (if page<89 then (if page<87 then (0x40010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5080403212001a40700,366) else (if page<88 then (0x1820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090f060102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a070707090101f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c01a70400,434) else (0x2a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af010408301801a90400,394))) else (if page<91 then (if page<90 then (0x32862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f201501ac0700,410) else (0x2e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050232b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c0602040809100b040811080132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124040f0a01b00900,492)) else (if page<92 then (0x1f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917090101b7090003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb040301b30400,470) else (0x220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05181101b80800,495))))) else (if page<100 then (if page<96 then (if page<94 then (0x1fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e0217070101ff0301180c050201fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac03900301020240030104202001bb0400,471) else (if page<95 then (0x1e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b01c10700,331) else (0x408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c01c80700,346))) else (if page<98 then (if page<97 then (0x101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e030120080801cd0400,330) else (0x2100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e01d50200,372)) else (if page<99 then (0x404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c030102080202040418030103901001df0300,311) else (0x1e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c030102080801ef0400,291)))) else (if page<103 then (if page<101 then (0x1bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec029d0200,280) else (if page<102 then (0x1a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf02c90200,278) else (0x1a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a40101019c010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab02ed0200,280))) else (if page<105 then (if page<104 then (0x7a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b03910200,257) else (0x3f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf0200,218)) else (if page<106 then (0x1804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014303e10200,224) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df70200,206)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6829 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6829, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨166,0x358fa9b13383e41e40f107403841b40c104c821c092029,69,0xf8731fe00581f880a60e941c58d418a6e099024682890a2903103ef4c4693682c785d8cb6b8cda102c479c99696ee30606a14d441a93352c6a6c6709377229640a091295ff033e0dd4045800f126a307c56491e128c846e42d19a6034c244148879431283a4fb4886928e234c67fcd2b9a6323c8673cb6916d129185e14a57947c⟩,
⟨166,0x1ac707c83c81d00e10640304132087,46,0xc4081614bc48006688f121e6c0298a18910d283a4a388f2146427da67fccf099cf2da452300079a8826ee452ca3c14af2f0a51f047e1a9335222b248d316d11ed035c469e9a8b352c6a6c91291f823d057fc6708c1f⟩,
⟨166,0xd6383e41e40e10640304132087,23,0x6dcc8f0a5e35585220c5a8fd6014c3da06b88d3d11f86a2c8fc000f35266a58d4d922519c2307c8f415ff⟩,
⟨166,0x3e41e40e10640304132087,38,0x7a80e431de00b4406518e73202139428904e90132138c39404c80e226a0c49a9a84010223f8d458d3f35226a540531478229647a0a3e1785295e003cd499a9635364894aff8c1f⟩,
⟨1809,0x2000f907903c41c20c905c0280132087,9,0x11ac251c4b0487711e52f985f84a57910b⟩,
⟨3281,0x6b1f4dc24a08003e41e40e106482e01500a004c821c0c2041,53,0xa6e0b64246844707930ebe2b105c908fc0e946a1012d17511f2e5ea87d5979f2f8a3de495e92c134da683040091ac0bd64530d309416283e508c94711e4236e46488ec90ee23ca60f4c9597e823be6ab080090021eda52bc0079a853510442c3889a98⟩,
⟨3441,0x3e41e40e1064830416e099,6,0xb6917e528e25230a3e14af⟩,
⟨3858,0x34d824a08003e41e40e807083241700a8050026410e061,13,0x4e909901c5c8a6061e23c843b835294af22166a0cd421a8b⟩,
⟨166,0x1f20f20708304132087,33,0x114227ac12609bb05511ff85f94bee97df1e246a10d459a91352a33447b68f682da235c438880a619c2307cd499a9635364894352948c28f857fcbc294af⟩,
⟨1809,0x6b1f3a20f907403841900c104c824010e061,54,0xb1a16592cec2f38b45954c2d2c5ff048d0a5e1b9006dc08b0945033e34f4d4888fc351657fc00798c5352c632cd05146434ac5c4c2d1941f27da5c0cc36178530806144a3e148c295e6a14d44189618c43e08c648fe9204a3db4c8f1aac312e62b4c5280a6⟩,
⟨1809,0x358e0f907403841900c104c824010e061,35,0x3bc0bc180ca0e50132012d071535066a103888801001e631ca32170330d86100c28947c34dc5c4ca57978529186a14d44189618c43e08c829aac312e62b4c5280a6⟩,
⟨1809,0x1ac707c83a01c20c8060826410e061,12,0x22804f2c388948c28f85e147f49025314a3db4c5680a6⟩,
⟨3103,0x6eaf6479d10fe06d82000f306403041780a804e02641200870340184082014,44,0x1564071c8d281150e941b7c2af855b0e6c41f838b1a831154372048d0a2909900c8c08b01b701ec24d41ba819f1a7a6a4447e1a8b2918022c00798c62d906a58c659905323c6ab04009a8535106258c5698a5⟩,
⟨3103,0xdd5ec8c2000f907983601900c1054028013209004381a00c2041,32,0x1de05e0c06507280990096838a9a833508307c400800f318e67fca321a6e2e26168ca0f93ed2e0661b0c20185129186a14d441896315a6294c829aac⟩,
⟨1809,0xd6383e41c20c8060826410e061,25,0x114227c44f2c60f8fd60e22625c7f498c928f857fc81298a5315a5c0cc361785295e6100a461851014c3db46310f82⟩,
⟨1809,0x3e41c20c8060826410e061,33,0x114227b812602640dca09d2013438a9a8306ea067cd4208fe351634fcd489a950e2231887c106a528f857fc045800f2e0661b0bc294af30805230c2880a6⟩,
⟨831,0x358e26707c83841820990438124082029,48,0x67e227c2640f9314520c8c07b01c7077425140cf808b204a632cc64991e3558625c6708ad0159202049c21896315a6294aff800f19b45b5c8f3910d251c4698ce7947c318c67fcb81986c2f0a52bcc20148c30a25b2005316d1⟩,
⟨831,0xd6383e41c20c8060826410e041,45,0x4c801921c54d418a1e0e986a1045e08fc067e336890691e7221a4a386979384234c5b447b40ce128f8416caff800f318c5b20c659896339e67fcb81986c2f0a52bcc20148c30a21c44c829aac312e62b4c5280a6⟩,
⟨2236,0xf007702000fc07083781b40d806a0280138060,4,0x29fa5fe87a88f54⟩,
⟨3103,0x3e41e60e106082640c0040,35,0x531ca6d155a11785d54b2894dc298c31286228c62318e6754d051464346c6900d371713315a6294d3014b5318c6314a0f93ed2e0661b0bc2984030a251f0a4614af⟩,
⟨831,0x1f20e10640304132087,60,0x8cc260016400c931ce64044d484e5013214483a6163c0e50132090691e70e2a6a0c886880d35084a3804088fe35164e108d30ad01a7e6a44b688ac9352a3da019f8ce1183e1c44aff800f2d906258c5698a5339e67fca32170330d86100c2894af28f85230d3094b5318c63140531785⟩,
⟨166,0xf90708304132087,30,0x6708f68183e3db48009a952fc26a4495d0d2d235846a8b68928e28e2442c6c8833f339e5c0cc67985130d86100053148c28f8416cbc294af⟩,
⟨831,0x334810007c83601900b8054028013209004301c0082020,36,0xa240f0046d8d3d35260f60d4b191e320a6a6cd56100520023ff4c5907162e305058a1185a3250e131c84710aa350442accd819ca214a4118d4a9a91215a6990854905b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1809,0x3e41d00e10608264122061,51,0x4c989ee0dc8353631e48028fff20024ef8b19134f2a6854bc84d98ac1f7a4f98aa6189228465d68b8a18552e0c5c60b69147c21546824d2c19c033944294ce390a635304118d4a9a91215a699085480a620b652bca4617851eda31887c1138c⟩,
⟨3103,0x10006c030416e0b0050027c132086,7,0x4f98a0f944121385230ce510a5⟩,
⟨3281,0xa404701c2068030812407803b010007c03a005,8,0x15638c075703f10abe3e087c18120⟩,
⟨3858,0x1f20e90708304160099030812403a005,55,0x5c74c5510351f5e15e819b0ac4183e1d28668812028f86a607c2082e1fac6414ca28375126a28a451003c007c86478d560ffd20026a10d419a82215631887c1019f11b66a4cd4b1a9b200a62c88231a95352242b4d3210a920b652bca46178521543db405315ff⟩,
⟨3858,0x7c83841820990488184092005,51,0xf081b00c791a8c08786e41378282c543038b0f12350442acceb10a535306a147c2138c1fac4004c8f194535583ff41ba83e4126a236cd499a9635364014c590711208c6a54d4890ad34c842a482d94af29185e148550f6d014c57fc6310f82⟩,
⟨4334,0xda76c8b4da14808f038419006803080f804001f00e806802c008,12,0x58038c875485a70b506a54d488d3d07c86a4cd4b1a9b⟩,
⟨3813,0x6d3b645a6d0cc052023c11c07083601900b805002640d006101f00f007602000f8074010007,11,0x157c77285a308964f9815285eb21dc1b047c10f83⟩,
⟨4334,0x369db21d3767443f013609404001f20e105b026409203e01d80e0052007,11,0x52d4c5310371f3621f81a10a6e05662b101ba83e4⟩,
⟨831,0x1f20e10640304132061,70,0xb19137e273c5530a8607161dca1d2860f90ee00003c485e70a20145228ac1e0093506ea236c1f20d3d35266a58ca2992b323c642cc829a9b355840148008ffd31643f58388938c067e3188d42882e1eda3e087c2147c2bfe42a8d0499ca33ac4294ce990a835086a0cd4110ab35304118d4a9a91215a699085480a620b652bca461785⟩,
⟨1809,0x4ce1f80cc04001f20e105c0280132088,8,0x296a508c59f1287251c52bc56496d1⟩,
⟨394,0x1ac8d4de9bb37597707c83c81e00e106c030414009e04e02440e20600248104052005,27,0x3d189ee107f1b9032f00c509d610466a10d419aa035306a5456496d11ed0338448f991e32726460ca1991c3262661cc8d01ca⟩,
⟨2094,0x70033010006c030416e0b00500274132037,6,0x59e93e62a985058a86148c⟩,
⟨394,0x6a6f4dd97707c83c81e00e106c030414009e04e02440c004902080c0052005,17,0x1a9b03140ee81dc808b0b021ca00cf81200e2c6a14d440ad015923da06709a95⟩,
⟨394,0x69b81f20e106082641220600248104052005,52,0x31543ebcb8e81c7206a64782bb1aac14dc40047fe8a201498062809007280e2c6a14d4415ff35086a0cd4110ab35302b40c5916d2208c6a54d4890ad34c8416ca4610aa183e20b89c616d115923da067099ca214a682485480a6295e5e14a3e019f⟩,
⟨394,0xf907083201820990248104052005,34,0x8029a9b123e6a581df1a930314022c56498b22da45b448231a95352242b482d94af215442383888f6819c20cfcce51a6421525e14a3e148c2bfe66c085280a6⟩,
⟨3858,0x34dc0f9070830416e09e04e026409204101b80c0052008,32,0x292041fcb7c8cbc199c2758c98991a323c0d101dc9a8221566a80d4c0fd631645b488231a95352242b4d3210a920b652bca46178521540298d4403e4⟩,
⟨3858,0x34dc0f9070830416e09e04e026409204101b80a4010004,40,0x296a629881b8f9b0b680d08c95991e355840047fe8a2014983c4815982ad0000002c1f215ff35086a0cd4110ab35302b40c5916d2208c6a54d4890ad34c842a482d94af29185e1485500a6⟩,
⟨394,0x7c83841900c104c8124082029,43,0xd10c8f091f35583f94d519a9b352c4098d498f1203143f58b6910aa208c6a54d4890ad20b60e4860f882e271842383889a64291857fccd816d115923da0670833f33944294d0490a9014c52bcbc2947c⟩,
⟨2879,0x7e83e41c20c105b82c0132037,7,0x2cfcbac18d334c8682485480a6⟩,
⟨1703,0x32ee1f807e03e41e40e906c02dc15009e04e010406e028,27,0x1a9c36088ac137626604eb193521001eb8d560fe535466a6c3941a960ebe1c588131a9310461d28d4288fc11f4416cd421a83⟩,
⟨394,0x1f20e10640304132041,46,0x48f82bf1fca40a8d4d9a9607c834f469f018a0d4e2cfc4170c1f271842381c9071131645b4856816d115923da0670947c2bfe42a8d4110ab341266c0ce510a5208c6a54d4890ad34c842a4053105b295e5230bc2833f⟩,
⟨394,0xf90708320182099,40,0x305e5110a0c0a14250e4a68947108e2718297861a0f362ab45318631018a067e51f0aff90a8214e42a8d4110ab341266c0ce51a3e214a4118d4a9a91215a699085480a620b652bca461785⟩,
⟨166,0x7c8384182099,61,0x16452aba6064b2d97cc0efe1448263953f18c44b34419909b315862b87a590a4250e4f98d4298922e0c52c4a118ac42da2236cd4416ff2fca5c04b7e14a01ae2527c0c5104635086a54d419a91338e68f8ce51a58349a6990d4110ad2154429885290a921560298a5797852bfe416ca46147c⟩,
⟨394,0x80030417c0bc05c02dc1640b0053028012c036,4,0x33f8681c558154c⟩,
⟨831,0xdd56b1c1f00c105402800c204902080a4022005,4,0x1e86a104a50cb7⟩,
⟨1966,0xfc84001fa0f407883a01c20bc05d02c015c061,10,0x7bc96a02ea25984d2b9a6d2c66698cd309a65⟩,
⟨831,0x3643ac707c03c81820a8050018409204101800a4022005,13,0x1aa7209c252c19884f1323c6ab019f853b09fe067c1ba808b⟩,
⟨2879,0x34dd9d107c02a00c204902080c0052005,5,0x191e355806dc65b8d8f⟩,
⟨3441,0x33440e106c030415009904b02400c204902080c0052005,19,0xcfc06f0f9431d66aa0d56105420a025084a0894601e814ec27f84c8350651f00531376⟩,
⟨3441,0x1c20d8064030415009904b02400c204902080c0052005,8,0x323c06e8d560b3f196e6a106b880a6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1254,0x6ea82000e106c03201820a804c82400c204802080c0052005,43,0x3e6ca8a8fa81b90323449d05401c5a0b44cca98e934e2646cc8e191e0e2e1c54050839806e213fc27304c81a7a6a0cd4b1a8412b632c4d4d8d401fe632dc8281aa3291851f0053008b26ec3db4d4a8d3f⟩,
⟨2362,0xe106402a00c20480208074022005,5,0x1a961a7a033c2748728⟩,
⟨3858,0x6eac4421fc0ce06682000e106082fc1780b7050027412806102080e0060020,11,0x53d0a6b131927e44b98a8f07932c7854c86070ce1⟩,
⟨4334,0x4001c20d8064030416e0a804c824010e06102080c0052011,47,0x25a87f896ab2d882ac0aa60f1233fc6748ce593ec27d44fbc30f1463282c69c438b87151274096cd4208aa1fa60e5c07b04ff0d4a5230a3e00a601164dd87b68b4a1f06067c49a8d3e352a34fcc8f1aac09cc35c48d3000f⟩,
⟨3441,0x2000e106c03201820b705402641200870308104060029,58,0xb620cd81560553078914160e2c0fe01ff882b11246824d3699d733a067e864d8cb1339c672cce51051251c40a8d4d807800e60e484551a96065c21540dc81e71fa66a2cd421a83099043b8c8f19053558139869f0d71126a067ca46147c014c3db45a50f83234c6a140f4000f⟩,
⟨4334,0x6eab643a9b07083601820a804c818409204101b00c0022005,29,0xd191508019c1138c8b1d426504cca198c31ce63941688d8b01426a9cd420d6b19626a6cd4c8cb720a06a8c0531a9509fe0dc8045853b⟩,
⟨4427,0xd9189281f00610248104022008,4,0x5ce35ac6589051⟩,
⟨4334,0x6a6f2ec0e106c03201820a804c82400c204902080d8060005,19,0x6a100f380a1352c6a6c8a582d6323c63acd5610ee0a760dc827f84c8014c022c6709376⟩,
⟨4334,0x4001c20d8064030416e0a804c82400c204902080c0050005,46,0xd39175f34d86050c0b97481c163e706a40e3b206e3ea0bac02271d422dd4b6f8c6a18c636186388d6b171e32c4802905135366aa0d4b1998328a6a508131a93355823f065b9a84350643b80530f6d16943e0cd4888fe⟩,
⟨533,0x10007083601900c105b82a01320900438184082030,62,0x9ff9519305e5bbc3ac989417cc48843a6079315605330550136928d05b109af164d2cdc5aacaa60f1233fc6748ce593ec27d44fbc30f1463282c1c5c49d04ff171e096c2641a71200a4144d519a83042a632cd4d9a84352c23f069e8d3e21dc23f86b886a5291851f0053000f1eda2d287c191a6⟩,
⟨3441,0xcdd65dc29011c08003841820b7058029813209604a81a00c204901e00ec040005,14,0x3a50cd12a641c580c51416283e5074a46147c16943e0cd419a85⟩,
⟨4334,0xe006d82000c105f02e016e0b0053028012c036,3,0x5b18558154c⟩,
⟨4584,0x1ac70a4047822c10e07c01a00c204d024811007c03b01b009c04001f00c0040010005,8,0x4de1b3c2e48d6106c001946a30012⟩,
⟨4584,0x69b82000e106c030416e0a804c824010e0610248104062029,69,0xc7120a26a6c6e411e8044063c0c718f88322c644c9f9827f0e2c228c66887700e94421cb1e15322dbe43b8cff19cb27d846489f513eb1ae222a802c8b87350a28786c79a880d4a5230a3e001216943e0c8d30a5e145628a43f40a39143424281ba808b001e6a54d489a8b320a642cc8f194533586ab065b9a843506132028900a6⟩,
⟨4584,0x2000e106c03201820b705402641200870308124082029,24,0x1ad622488289a9b00b26a584b99026352647a0c8f1aac196e6a10d4184c806ea1448053008b001e28e450d0215⟩,
⟨4600,0x19d1070830416e0b0054026410e0800308124082028,23,0x2a68aa410372eb05b7c7508c6a1b0c31c46b5905135366a58ccc102635266ab047e0cb728f802985a50f83⟩,
⟨4968,0x6eac2000e106c03201820b705402641200870340184092041,43,0x40dc7508a2c209c3ab8d5380ca00261c5c8d801f2291851f07c18a2b14521fa029d98c9352a0284d4d914b06e4022c67080a6352223f82641a8304b66a108fc11e81472297810a800f320a6514ccc1aac⟩,
⟨5054,0x3591a9bce804001e40f107403841b00c105e02dc16009d04c821c02200f,21,0x1892302a5974b509697301c3828234074c2c7854c8ce59a592a981878a3214630d4a5230a3e1a84⟩,
⟨4968,0x375610007083601900c105b82a01320900438184092041,51,0x695099596a02a645ff01fe9809019c048012d0717277c361c7eb1368090c0b24c8298eb04b66ab0a3e11a614521fa029d98c920506a540509a9111fc2f3850f1a93352c6a6c8a583720116003c2641a83350847e08f40a3914bc33840530215⟩,
⟨5256,0x37ae10007083601900c105b82a01320900438184092041,37,0x7172360004c0f91945320a52307c18a2b14521fa029d80a13536452c1b9008b19c2003c2641a83350847e051c8a5e042a362cd539a99352a6a4447f11e820a04da00531376⟩,
⟨5264,0x3645a9bcd104001c20d806082dc13a09904381e40d00580248104062011,15,0x6658ca18ea1021440dc6e40a2c23605430a46147c001e297851c9a9b⟩,
⟨5280,0x6d3b645ac7133092810007903b01a00b005002480f007002000e8044018005,7,0x6508cca80131d422d541b9008b⟩,
⟨4584,0x10007083601900c105b82a01320900438184092041,47,0x6410ca203fa044e291068c903729403e5c01001200e2e5240a440d8b354e35acd4c905026d00284d4d914b0a760dc82641a83350847e0d4a9a9111fc47a0a3e00a60116003c670937726ec3e0c52f0a290fd028e450d0215⟩,
⟨4600,0x24a08003f41c20da06c03041780ba05b82c013a099,12,0x29aa54c8ce913f22a984fa89f7951e28c65058a46147c⟩,
⟨4968,0x65dc2000e106c03201820b705802a0132080030812008203e01e00ec040005,27,0x159839c01200e2c47e08400bb41db62efc64d905135366414d4b1aac1a7a3f4c65b9a8b35086a0c0530ce1350a6a2069f0bce⟩,
⟨533,0x8003841b00c806082dc150099048021c0c2041,49,0xedb23f03aa084007d017621dc03a605401bbe54c884399741b925530aa41aac2360518ca86105135461c5c8151a9b35086a5847e0d3d1274144829984c826d02f3850f0d3e23d028e43f40a291456297810a948c28f802980078ce1⟩,
⟨4584,0xdd5892833819a07082fc1780a004f027412805b01f00ec06401f,7,0x54789f9108029ac1d7076d9aac⟩,
⟨4968,0x1babd9166eb34624a0ce06681c20bf05e02d814009e04e82500d006102a012408803e01d80e006e008,16,0xb7634542e983611c9e358c8f4074a352a6a44d459a8432566514d560a6e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2157,0x3757b22d90eb233461fc0fd07c033819a08003841820bf05b0274132078034018409204101d80c4052005,50,0x8300bc31db661cc6b08f7918f00194b4e8dc8210e21b49f995352a5a4da07d781f504406a9c7c70ff1209e51f00530ce11eda29785158a2914346a54d489a8b328a5430a0b019f06ea022cd440bce14dc071c5621a93352c6a10c8f1aac⟩,
⟨4968,0x3757b22d90eb2334621d0fe07e83e019c0cd04001c20c105f82d813a099034018409204101d80c4052005,27,0x5994b3a90352a3c421c5ba8352125424b86b5886d31923db451c8a1a352a6a44d459998355854301ba808b15886a4cd4b1a84⟩,
⟨4968,0x6b2334621d0fe07e83e019c0cd04001c20c105f82d815009d04c82400c204902080c4052005,12,0x20a22bb49b40d8f15882878d499a9626ec32dcd4200a6⟩,
⟨4968,0x334621d0fe07e83e019c0cd04001c20c105f82d815009d04c82400c204902080c4052005,14,0x44901aa1ad62514828902a35364da051c991e355832dcd4200a6⟩,
⟨5256,0xce883e016c0a80308124082028,7,0x2bb48289a9b352c6a4c47e08bf⟩,
⟨4968,0x668c2000e106c030416c0a804e82641200870308124082031,21,0x136833946748d389a6b34b255308c913ea27de5190a3194162a185230a3e000f14bc5220d4200a6⟩,
⟨5264,0x364597707c02d815009c04802000d0061024810407c03c01c00c4040005,36,0xb76179868a8e4f06c207d41100f8e1636358c2b281200e2c071c5371a8515882878d441a93352c6a6cd4a9a9135166478c95994533306ab065b837529106a10d41808b⟩,
⟨5264,0x197707c02d815009c04802000d0061024810407c03c01c00c4040005,15,0x35ac449105129200c8c5c3991e355832dc0cf837529106a10d41808b⟩,
⟨4968,0x32ee10007083601820b605402641200870308124082031,14,0x4a48d8f29204da0a441a84350602980078a2b14521fa051c8a1a⟩,
⟨6829,0x6c8b345976125078033819a08003e01c20d806402fc1780a8050027412809003c01c00d006102080f8062005,13,0x14e92aba5ff09f8810603e46414d560ff120a04dd829984c8⟩,
⟨498,0xdebe5d833819a07083201820bf054027413209003c81a00c204902080dc062005,33,0x153529aa2cd0d538edb27e23a845888b1b03e46660a3e1376145628e4c649a95352214cc5e70a1e35266a58d4d914b06e4022c2640ce1014c5430a0b0d6b⟩,
⟨498,0x197608003841b00c806082d815009d04c82400d00610248104062005,51,0x297c7cb822700da6508c92999533242c44d539a99355807c86b59aad26ec3db45158a39143414ecd4a9a910a666a10a440a6e143c2300d499a963536452c1b9008b19c2029828904c827d45530a318a5e2a18690ca32148c33a44fbca0b147c⟩,
⟨6829,0xdd5e74049419c0cd038417e0bc050027813a09402d80f8076032,2,0x8f4074c⟩,
⟨6830,0xd646a6f3a01f00df04001e20e807082fc1740b6058027802200f,8,0x2a40605cb3b16a1301c3828234074c⟩,
⟨6831,0x6c87591a9bce809283f81fa0f806f833810007903c41d00e106082fc16c0b0054027413207803081400760280100044018008,30,0x830107129e861cc9f916612a3c42005e308f7210e54bca9a9aae059266b0cd298eb354e6ab0827105028f80298d4a9a93352c2f38a861416⟩,
⟨498,0xcbb04001c20d8064030416c0a804e82641200610248104062005,59,0x54d4d570b3405920a08c729aa71f1036146c58d731aea6abc6c38fd603e46804d389a6b34b255309f513ef28c8518ca0b150c291851f0009137614bc28ac3f40a1a0a761464c649028352a0284d488533350852205e70a6e143c2300d499a963536452c1b9008b19c2029828904c8⟩,
⟨19,0xd916c8758e26612503e00f0068028012407802000e8044018005,10,0x99945320a6a9cd56104e20a00dc804598c9⟩,
⟨6831,0x1bd7d916b1c100079034016007c03b01b808003a014,4,0x16361594ccc0a6e⟩,
⟨19,0xd916c8758e26612503e0100068030812407c03c01d80e006e02000e8044018005,14,0x5960f9729406a9cd4c9aac355e00806b5801306e4022c29d8120⟩,
⟨5280,0x6a6f34410007c03c41d00e10608270120078030812408203b01900c4022005,29,0x361f36068cb420d63019c1594ca29905354e096812d9aac209c41409bb0a5e145628a43f4053b3192452c1b9008b19c26a540900717⟩,
⟨498,0x10007083601900c105402641200870308124082031,51,0x39143980b1907f0032814118ff1f1036146b98d752940361c7eb001302401c5c0f90a6e11802878d4980a1352c40a0c649a9b35086a548a59488352214641b905120a6613209b400a60024022c0078ce126ec3e0c10a8a2b14521fa051c8a1a⟩,
⟨4968,0xcbb84001f00d8064030416c0b00540280132080030812008203e01d80e0040005,39,0x1d282d615350bb2553019193eb00f0168c5c4057a1f50421c7cb0ad6176824a464d905135366660c95991e352c29b80cf9aac1a7a3f4c56208fc196e6a2cd421a8329186a14d440d3e⟩,
⟨5280,0x1babce8092833819a070830417e0a004e825010007902d80f8076037,7,0x54d48439aad15ac29b8a861aac⟩,
⟨498,0x8003841b00c806082a01320900438184082031,47,0x3e580fa8ae01cba326c75414a033a46660c95954c27d44fbcd561463282c54308289aa30e2e6a6c5371a84352c230047e0d3d1274144829984c826d0287869f01f2143428e43f40a2914562978a46147c014c003c6708215⟩,
⟨4968,0x33a20f806402d81500610248104060005,6,0xdd191e167e6ab0a440cb7⟩,
⟨486,0x19a207083601820a804c82400c204902080c0052005,27,0x372819f81e613c83e50c8298eb35506ab082a1050128425044a300f428f84dd8d499a963536452c1b904c83506022c67080a6⟩,
⟨486,0xe106c03201820b605402641200610248104060005,31,0x6a9c5888cb135324140cca1aac31ce63ac16880a1352a6a4446008fe03cc6a4cd4b1a9b229614ec1b904ff09906a0cd421368014c022c6709376⟩,
⟨831,0x67441f00e106402d81500610240104060005,33,0x78b133822804bf8b880af420ac7d4092c19623e5803c1051111c22281a2102a35362154ccc1935323c6a580cf9aac1a7a3f4c56208fc172432dcd458d3e⟩,
⟨4968,0xdebe6881c20d8064030416c09903c018409004101800a4022005,29,0x9800efa11d471c8ac801ce0b201688d3d114a0284d4b1028353641440530f6d352a34fc27f837131d664d41cb819f011603a4c8f0935⟩,
⟨1254,0x2000e106c03201820b6054026412006102080c0052005,39,0x63907c6026316fa11d42338e2d15900b201688d3d01426a584ac096f19624da019680e9072e6660c9a991e31d66ab01b884e6126a067c009008b1a7e13fc2641a8335080cfc0f300a6⟩,
⟨4968,0x1a9dcd103841b00c104c804401a005,4,0x1b92027804d947c⟩,
⟨6832,0x3757b7dd63e9bb3a02240e004001e40f1070830415009904801e40d006102c810407c03701800a0038005,28,0x26d2593437f00d6139e2cd04568b8813381e883c9878b291851f0053071715a063acccc077d196264d4d5604ff09906a0cd420e2d⟩,
⟨6833,0x33a022c112070028010007883041700a004e825012008002080fc06e030,8,0x29984d78b5589d12a982f98607150c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨6832,0x3647ac7d3767404481c008003c81c20c10540264120068030810407c03701800a0038005,9,0x1ab015f26a88d5190051eda32c482880a6⟩,
⟨6834,0x136088038416c07903481840b203e01c00dc0640300178080022005,5,0x47510fc02bc75c0e2d⟩,
⟨486,0x4001c20d80640304150099048021c0c2041,76,0x846382cbfe180e2aba60d8c21166515e66ac87d00cff35603e7c4e78f9c115a547410b899c14ec1e4c3c59ab126d01df4c9a992b320a63acd540cb1355840708029051354640a8c659a9b352c2b4069e88c011fc1398ce599ca27d84fbcd389a430c3c518ca0b150c0e2a1c5c49d04ff09906a0cd42033f352a34f869f81e603e40854352948c28f802980078f6d⟩,
⟨498,0x26606c030416e0a9050026410e041,13,0xab02d883368af199fa237a6730ce511a61694473490e948c⟩,
⟨278,0x19d108003e01c20d806402e01600a9050026412008703c0184092041,54,0xbcb0db42600601cbf796532d405574c0096832ff8372008b01a31ac650582d19a851aa03b6cc1e93ec35104744cf91a93336c437cd4b194523966a9c7f61a9b355841187f8904f20a84144828000f26ec3db48851a103446690cd2c9a6528da6a54d489a8b⟩,
⟨533,0x3645b21ce885e01b00b805b02c01520a004c821c10007903801a00b0049,17,0x10df23a2588c76d900116362c3c5621a93352c6324d4d910a28da6a54d489a8b⟩,
⟨535,0xdd5ec873a20e106c03201820a904c821c0f20680308124082031,29,0x157c2b22587cc4d9a941f7a2b107c68aed200a0854bac10801f5040c85ba948c1eda07c87c1946d14bc51f05be99983558286851c8d6b⟩,
⟨1254,0x37afb22d646a6c39c0e106d831811c079030812408203700f807402c005,13,0xd080b901db058c8e011c9e37200c28183352a35acc828edb⟩,
⟨1254,0x6eaf3460e106c03201820a904c824010e0790308124082031,58,0x2d9027c14dc14640cc04c80e2c13983a511ac224817aca0b10cf251c4fb0ce71a8532264744cf90ac435103e207cb10df1b0c3f347e78d731aea3f5810b8b7d333064acc759aac29180048007937612f044280f90f8314561fa051c8a1a345251b452f147c35226a2cd420d6b⟩,
⟨1254,0x19a308003841b00c806082641200870308124082031,70,0x9800db12ff841fc39b8ef01b900fe41fa81830e2c132003b00ab00d66508c801a85282c508c2d1999533266660d440d5030963b6c9f60215336c6a4c8e899f21b16472cd4b10df354e6324d4d8ff235323fccd5184e61ad60458d4a9a9135166a10a4600a6001e4ddc9bb0f6d221407c87c18a290fd028e4d219a7128da2978a3e01e6⟩,
⟨535,0x3757b21ce8e6882000e106c03201820a904c821c0f20610248104062011,33,0x717019c1878b4190eb21be36247eb1905042e6ab0352948c221428a4a368a5e28f82f382911a93352c6a6cc649a9535226a2c8a583720116003c67080a6⟩,
⟨19,0x19d108003841b00c806082641200870308124082031,46,0x38b80130c3c362c8759aa71fe46a647f9821731920284d4a8bce35222b10291011635161a94a4613761eda44280f901e61f0651f052f0a2b14521fa051c8a1a35266a58d4d914b06e4022c00784c83506139867080a6⟩,
⟨535,0xcc83a01740b805802a4110087,4,0x33e2436cce699cb⟩,
⟨1847,0x674334411c06c02e01600a9050026410e07903901a40c804901700b0040011,17,0x9907fa1c5c2d190cf0c3c464810b8bce07943e246ba8fd60d4a022c007910a⟩,
⟨1847,0xdd5e74334410007083601820a904c824010e0790308124082031,59,0x2a1053114a00fa05058ceb99d014c81c5cce599ca331a0f281fc060d1f103e247228d191a2a29e00910ea116ea2d681b280ab044e1cdc5be806d2a986660cba1945320a096cd5606a5291833847c1910a14561fa051c8a1a23902978a3e03720116003c29d85170a321320d418d6b⟩,
⟨2658,0x1baad90e7433440e106c03041600a904c821c100079034816009203801700b0040011,31,0xff41e405a3219e1878cc90b5501404fb0ce70b7d203e4744cf9101b21be6a9c7ca0d8b1ae635d47eb06a52918022c007910a28da51f0d541aab⟩,
⟨6127,0x1bd704001e40d006403081400920380100074018005,13,0xe451a3234547508b7d044e0fe00c29998328a64146b58120⟩,
⟨6832,0x24a04001e40d006102c010407803a01c00dc05c02c0100074022005,13,0xb1216b42df40bd9903332e0fa01e583cc079a022c0900099⟩,
⟨6835,0x6eab64217804001e40d00640308124070037,10,0x80d8f94354e2cb05888ea116fa35acd541aab⟩,
⟨6832,0xdd56c844940b604001e40d0061024810407c03c01c00dc05c02c0100074022005,20,0xaf83e1c0d10a5f06ca089cca11925332a6648d598a6e356014ec010012006e4022c04c8d6b⟩,
⟨1010,0x6eab6459d0ca409282000e106c03201700b605802a4140099048021c100079034018409204101f00f007002e016008003a011,42,0x1f9157c0e98507c1600dc81f36433c8dc91921db65a0cd5390eb28d8437c7f91a9931926a54d48897b15906ac0010009902404ddc9bb110a28da0dc8045800f0a766a40d499a96353635ac7f98f6d⟩,
⟨6832,0x3755b210bc02000f20680308124070037,4,0x1f506acc5ba8d6b⟩,
⟨6835,0x6eab6422300cc83c41700b605802a411008704001e40d0061028012407c03801b80b8058008,19,0x3e50b118a5f042e089c0368a6e179c65081e41925332a6648d58008b001e35acd541aab⟩,
⟨19,0x10007083601900c104c824010e0790308124082031,48,0x1fe46a5410b9a9112f62b20d59861e0e2e0fc85310ff30e6e35ac352948c26ec3db488501f21f0628ac51487e814722868a368a5e28f80798d41053b0a2e1464d481a93352c6a6c8a583720116003c2641a8309cc33840530013⟩,
⟨1010,0x1b7dd916b1c1f0078,2,0x82718c9⟩,
⟨1847,0xf804001fa0f1074038419a0b0,3,0x5a80c0497fc⟩,
⟨2658,0x1b22cd107f03e010007c03c41d00e105e02c013809003c01840b004902080f0040005,23,0xd80d18f9b354e0fc86e507372e9e3bc0065018304b41c5c1b9008b0a761320d419905328a6ab08281376⟩,
⟨4833,0x19a207403601820bf05e02c01520a004e8264120087,14,0x98112e127e2537cb2999b6042e4fa89f7861e282c1a94a46110a⟩,
⟨6835,0x66882000e807083601820a904c824010e0780308124082031,31,0x3ab80650a620e2e4b847c18a290fd06964d38946d22960dc804584c8350633847f88f6d320a6ab0aa6025b20a002989bb000f2918472052f147c⟩,
⟨6836,0xdd5eb1b3441fc07d03c41c209c0480184082005,7,0x3728c03018304b41c5cc829aac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨19,0x8003841b00c806082641200870308124082031,48,0x26044fc497514d62a5e58b8ac793fb33a466d8ce513ec27d44fbc30f141635682f382919a91352a4118c63986c2c466accaa6025b1fe2414000984c835061398352948c014c003c67093761eda4720d329a7128da2978a3e01e6⟩,
⟨1254,0xce884001c20d806402e016c0b0054828013208703c8184090041,26,0x6e48737047e39dc5790e5d1d503b6c8e89aac21be3fd88029aa331966a6cd4b0d3d15886a2c0078f6d22146964a368d3e⟩,
⟨6835,0x375610007083601900c104c824010e0790348184082031,50,0x2bd0fa203483e6c2918ac8200234f439b97481d5c6a5806700ca0240033c12d071725c23f5867093761eda28a43f40a3914346964d38946d352a34fc2641a83320a6660d56154c04b66a10273001303e43e0c007948c23902978a3e01e6⟩,
⟨6836,0x4cc24a0bc04701900b604001e40e4068030815009003c0100074022005,10,0x5640b121a7a3ab8d4b03f80194026409000cf⟩,
⟨6835,0x1bab08003841b00c8060826412008703c8184082031,46,0x7fb0ea51c9e2c4858b94a00a462b20ce90d2727d44fbc97094160e2e6ad05ad0b8635665530ccc190504b66ab00078ce11eda28ac51487e8147228688e41a951a7e1320d419a8409cc004c52f01f21f060798a3e148c⟩,
⟨6830,0x8003841b00c8060826412008703c8184082031,54,0xc83044531fe1b04d5703fd0e981c5c2f592a3179c507c2d190cf0c3c4a388dc852327d8673869e99f234000284d4b10df252a6324d4d8ff21fe66a8cd5984c835066a1027306a52918003c7b6910a03e43e0c51587e834b251b452f147c03cc6a5469f8013⟩,
⟨19,0x4001c20d806403041320900438184082031,40,0xe6e0338264025a0e2e6a0c30f1a84339c6a2ccf90d3d21be6a58c82962335366ab08230ff120a24140d571a951a7e004cd329a5928da28a452f06a5291851f0053000f26ec3db488501e6⟩,
⟨6830,0x33a39770a003601900b805b02c01520a004e026410e08003c81a4082030,13,0x10cf339c2758cf90ac43510437c7e68fcf1fac4428d45946d⟩,
⟨6830,0xdebe7472ee10006c03201820b605802a414009c04c824010e0790308124082030,23,0x1e2c60708012a986a14bac0ac317d431a85768b75042a6ab8a4613761eda64d45be9998171e32c46b591c8⟩,
⟨6835,0x69b44601a806402e01600a9044021c0f2069,3,0x437c7e68fd6⟩,
⟨6837,0x1b21ce885e02000e106c03201820b0054827413208703c8184092041,32,0x2cca5478b3a903518d431c48028b75042a6acccf919ca27d84648aa614162a1852300530f6d221407c87c19a8b16fa2e3c6588d6b239069c4a36947c⟩,
⟨3460,0x6eaf3a210007083601900c1058026412008703c8184092041,45,0x98a0f262b1039b8fcf2c4636106e4009a042a6324d4d82d6229614ec1b904ff13c81320d571ab534b251b4a4600a60116003c67093761eda07c80f30f8328f8004cd4a9a91351663ac5be999835582e3c6588d6b⟩,
⟨3460,0x37579d108003841b00c8060826412008703c8184092041,22,0xd498ac4352c2c3cd4d9001200a57a06c2199835584dd87b681f203cc3e0ca3e0cb11ad66a54d489a8b⟩,
⟨533,0x19d108003841b00c8060826412008703c8184092041,45,0x77d0326275840b193431d050588679997332a2b10d4413ec339c0854d4999f21b166a5886f9297354e57a0c649a9b1fe46a647f99aa31b086a54d489a8b2918003c9bb0f6d221407c80f30f8328f8004c6588d6b⟩,
⟨3460,0x6eaf3a010007083601820b604c82400f20610248104060005,42,0xd588ac820021e4cd488dca1b164b989f613ea27de028404f00ab0884518ca0b02d613c807b4ca2993531d66ab0a46147c26ec3db46588b8f1ad613fc29d9a9b22960dc804584c835066a1067080a6⟩,
⟨6830,0x1ba9cd107002000c105c02c014009c040018409204101c00c0022005,15,0x3038aa6078b07f464ccc8018e931cc63ac04c81200e5003fc38b84ff⟩,
⟨533,0x8003841b00c8060826412008703c8184092041,40,0x2ea454783c91ab015906a44c6398c5352a588c7f90fd625c23038aa6150c355c69c48e4146d2bd03fcc6c204ff09906a0cd420215171e32c4a46000f26ee4dd87b681f203cc3e0ca3e0013⟩,
⟨278,0x4001c20d806403041320900438184092041,36,0x1b94411804f0fec05ac4b8429d837209fe55304f204c803da096cd419a8434ca04588e4146d31d657a0d560ff120a8414010a948c28f80298045800f26ec3db40f30013⟩,
⟨533,0x19d108003841b00c806082a413208703c8184090041,12,0x35364014d4b15e81a7a1398d45948c1eda07c87c1947c⟩,
⟨1254,0x1babd63e7402000e106c03041600a904c824010e0790308120082030,46,0x37f00d6166826005640e2d1a76400c5c40b751fec588c7eb107c25c21c5c394099c17d42ec03c7878b181c5530ccc193531d6096cd56148c014c003c9bb0f6d03e43e0c6588b8f09fe1320d419a84239069c4a36947c⟩,
⟨1254,0xd4de7402000e106c03041600a904c824010e0790308120082030,46,0x70080ce09a26400c831930325e1e2c3940c0e0e981c5c8d611240bd64a8ca0f90cf0c3c4a388dc93ec339c4744cf910df31926a6c7f91aa309cc68a4a3686a5291851f00078f6d22146a546588b8f09fe1320d419a84⟩,
⟨3460,0x674049414008e04401c20d805f0280132090044021c10006102080dc06001d,18,0x99419dc090c672805790cf234a38c037d09d101940318394000f09fe1320d419a84⟩,
⟨19,0x4001c20d8064030413209004381e40c2041,48,0x1c64112c05784670ebe1d30a6606fa26bc4fbca0b07171b0824045640d3d352c64d4c85990531d66a6cd5610052008336466d15e809cc13fc2641a8335080854658800f19c24dd87b68978221407c80f30f8328f8004c69f8116⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨19,0x2000e106c0320182099048021c0c2041,41,0x737019c1ca0264025a0e2e6a0c30f1a84339c6a2ccf91a561a7a437ca3691cb352c6414b1415e831926a6cd5603f21fe241448280013352a34fc08b110a03cc1a94a46147c014c003c9bb0f6d⟩,
⟨278,0x6eaf4dd9d107f03c01900b604001f40f2038,6,0x5970b8915886a2cccc1aac⟩,
⟨486,0x375610107083201820b603c8184092038,13,0xac81b062c905ba8b7d1ad6422cbc2103221005e18ccc1aac⟩,
⟨278,0x1c20d80640304152099048021c0c2041,40,0x1fac437c59718c915906a5469e8d3f03cc67c89f6141604b46a1008b146d03e44428a46147c001e3e0c84596bc19c25e1c840178620082e3c7f880a626ec6a4cd4b1a9b200a5e100098f6d⟩,
⟨533,0x6a733a217807c032015008003c81d00c2038,6,0x6b58b751a7a3f4cd459a93⟩,
⟨1254,0x6eaf3a023008083841900c105001e40c20490208044018008,18,0x81b8a3b05a22df80f3053b1ad6422c6700cdf171e40c8840178631d66660d5604ff⟩,
⟨19,0xe106c0320182099048021c0c2041,39,0x3a44b5053311fc6a5469e8d3f09cc01dc04f946409900968d419a84042a0458d4b1998323c40c8d4d9aac171e420080290041fe23e00bc317842116004c7b6948c28f802980079376⟩,
⟨278,0xdd5ed3b645a9b0fe06a033c10007b838417c0bc05d82e016e0a9050026412008704001e40d0060024810406e030,39,0x275890104c829c2613405a151e2eaa3c686e4174d31405ea4ba410e91f36420076d8fa8206440d443c85a01ace2e20750800f26ec2b408851037352a64d4ccc1aac35106a4cd4b1a9b⟩,
⟨278,0xdd5ea6c2000f0070836017c0bc05d82e016e0a9050026412008703c81c00d0060024810406e030,27,0x60c079b174b297a5bbcba09080198a330c08b1001200a4dd8d219a7128dc6738cee19f1339a479cb62121d33f467288e69a95⟩,
⟨1254,0x6c8b5379770fe06782f01700a004001fa0f707083601820be05e02ec14009c04381e40e20680300124082030,27,0x6134901183029c260f8baa97511fba280c6a689d635106a4c76d9a9616206a6cb689a95206a2e2065d903715a02b247b40ce1⟩,
⟨6830,0x1babda86c8c4ce24a0fe06a02000fd07a02f01760a9044021c10007603901c40c8041,15,0x3edc6010ae5210e5d048389755314043a47ce0f8d15925b44cd61aac⟩,
⟨6833,0x37afac8d4d87f02000fd07a038417808003881a00920300120050022005,8,0x2ea260107ee8dc8140602d029e198b⟩,
⟨278,0x37579d108003841b00c1054826412008703c8180092041,58,0xa70151e26c413982641ab135366ab88401aa81f5040c881a88790b4040705c40b8719760458ccc198b326a6ab0053000f15a02b248851a7128dc6770cf899cd14bc3364a19948c234c40dc8f396c42bc6673090e8cda33f46728d489a8b1b1257a08de91cd2da23da0670947c⟩,
⟨1254,0x1bd7dd56c875379770cf038417c0b7050027010e08003c81d80e2068024810406e030,20,0x241054e870509ed1f2e3ea05c409d63330662cc9a8ad0354e6a64d4a9a8835266a58d4d9aa3⟩,
⟨6830,0xdeb6ea769db22d90ea6c3f81a80bc04001ee0e105e02e016e0a9050026410e08003c81c40d0060024810406e030,25,0x19883352280458090862dde351c78d0dc82f525d208748f971f3641fc7d410321db62e205880ad0221440dcd4a9a9b⟩,
⟨1254,0x6eab753b21d4de5dc2000e106c030415209c04c821c0f20710340180092041,62,0xa400f5430605508b77919b210c0f405020a03285c35344eb19343310665ccca9992355c1398a46008b001e2b248d31a4334e251b8ce599dc33e2673452f0cd9179c40dc8f396c42bc6673090e8cda33f467288148ccd2bd046f48e696d11ed03384a3e00a6354e6a64d4a9a8835266a58d4d9aa3⟩,
⟨6833,0x6f5f755ba9d90ea6c4582210fe07802000f207083601780b805902a414009904001e40ec071034018009204101b80c0022005,29,0xf51306c50606d1907827f227b458095911f2e3e6cd5880b41f5040c881a88790b402e2058819ac3330662c5681a9b35466a9cd4c9a95⟩,
⟨6830,0xdd56ea7643a9b08003e01c20d805f02f01700b705902a414009904382000f2071034018009204101d00dc060011,45,0x148027fe5060c4b9830233e5bbc8cd8edb210c35a41e8036d1408280cca11988332a6648d571ab106e414f0045800f348669c4a3719cb339c67c4ce69433234c40dc8f3921d33f467288e69aa320526a9cd4c9a95⟩,
⟨6833,0x369db2111602f01700b205482500f2075,5,0x15911f364fe47d41035⟩,
⟨6837,0x6c8b58e1fc0f004001fa0fa07b83841b40d805e028013a060,5,0x184d30603d50ba5951e⟩,
⟨278,0x19d108003841b00c1054826412008703c8180092041,65,0x13f6314456448748f9b047241fcd5a999333302e20d5894e128d04d88a0b04e609906ab8d538ccd35323fccd5181161b125230053000f26ee4dd85680ac9234c4428d219a7128dc6738ceb99cb33e2673452f15e819b22f3881b91e72d88578cce6121d19b446f4cfd19ca239a5b447b40ce128f86a54d489a8b⟩,
⟨1254,0xce884001c20d80640304152099048021c0f2041,43,0x399cba597412dde2d6c6538b51333032ecd56100535463f60d4d9a961a7a0458d4a9a91351602985680ac934e251b8af40cd9206e479cb6215e33398487466d11bd33f467288e696d11ed0004c670947c⟩,
⟨6830,0x7883841b00c906082a4132087,11,0x509491111ac25826860a36960a2f9857a0a3e110b⟩,
⟨6838,0xda76c8b643ac70bc04d82000d8064830416c0b0054828013208703c8184082037,23,0x2b807cb8c0e1f564a8c64c8ea72202507c8dc8edb307a4fb0ce711d133e4437ca460cb131924a5cb08910b⟩,
⟨6839,0x3591a9bcbb85002380f207403841b00c905f02ec1700a004e026410e080030810406e030,15,0x4770a1717c533b83720ce50183236e469438b09d6001e6a14d44149f⟩,
⟨6840,0x19d1cd188c01e00e807083601920be05d82e014009c04c824010e080030810406e030,37,0xf7a21f24cc8a1719dc339446dc8d284860e9402bc069854909906adc400800f22166a14d44149f353663acc829935355840109bb18c9352a6a44d4590051eda47ecd0c0bce⟩,
⟨6841,0x3c81d00e106c03241820bc05d82c415209d04c824010e061,14,0x98b12e52f8a3de487c99b626c04fa89f7941629184a5c885947c⟩,
⟨6838,0xce884001c20d806082a413209004381e40c2041,49,0x125625823ff0be29748019c1ca012d071709906ae0d5b9ab91200336466d0a5e356c69c4d0c12972c2263248009a9535222b10d45948c001e527c885897803e43e0ca3e1a9b200a6414c95993533306ab08021aae00264dd87b68cb1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6839,0xd90ea6c46010007e83c01c20d806482f01700b0054822010e070030810403a011,17,0x110121be490cb0897482f8a632480080ce352a003c802990535584010d388728⟩,
⟨6840,0x19d012508c02000f007083601920bc05c02d81600a904e026412008703c818408203e,37,0x11b7042e3f581fe8bce1624148c5641a91356e2df43980eae0f160fe0065009902401ca012d07171f06003c8859905326a6660d56100426ec3db46588b8f09fe1320d419a84⟩,
⟨4833,0x8003841b00c105802a413209004381e40c2041,40,0x2c6059d4b9d958f165c2ae49fd907c1a76582c7eb19ca27d84fbc970861e282c6ae0607154c34e24720a3686a5291833846c881f21f0651f0802825b35086ad88021aae00264dd87b6800f⟩,
⟨6840,0xdebe7404940e106482f814009904382000c204101c00c003a011,20,0x33b8672899411b7234a1d302388486015e38c037d078b01940318394000f31d66414c9a84ff⟩,
⟨6841,0x4600f207083601920c105e02c415209d04c824010e061,6,0xd5c960d2bc64fbca0b147c⟩,
⟨4833,0x4001c20d806082a413209004381e40c2041,43,0x22f84e89a912b202f9cd4a93fb20f86324d5c94cc2bc64d789f613ef34e2505838a87173570336852f12e10990096cd419a84356c2e3c658948c28f833840078978200a64d4d561004355c004c9bb0f6d⟩,
⟨4833,0x2000e106c0304152099048021c0c2041,7,0x3fc49709aae014c3db49bb0013⟩,
⟨6830,0x1bd7d37674416c08003c81c80c203e01d80e0062029012008003a014,19,0x21f84468b1916363a9c7228f8d0aca24a47d40e7714dc15e85621a9535226a2cc959998⟩,
⟨6838,0x1babd37674734610007883601920c105f82c01500a004c824010e079030810404001d,34,0xb40107e1b901cd839c055f0e946728d38953223ae51c4d570bce143c16043c5818302401ca0d440cb1171e067c47e000f352a6a44d459905326a6ab06070cde⟩,
⟨6838,0xce8e68c2000f107083601820bf058027013209004381e40c2041,49,0x11d915884400192986b307a69b84bf91dc28ea3e4c4ce0bb012b03f58196878b0f2603a41b8851209901c58d5b0c0e291851f0045910b19622e3c0cf88fc001e6a54d489a8b323c64d4d560cb7014c4b84be60801350a6a20a4f8013⟩,
⟨6841,0x13304001b00d0064830417c0b70580280132087,13,0x1222255a43b855c1a0933f4673894611d7234c2d28a46110b⟩,
⟨6842,0x6f5f4dd9d106082d815009003c8184082031012008003a014,11,0x6ab850f0a2b196223f02c08728171e6a54d489a8b⟩,
⟨6842,0x19d1cbb84001c20c906082f816c0b0054027013209004381e40c2041,29,0x154c34120ffcce700a4236e26284eb078b357404803940716291851f06588b8f033e23f00079935355832dc0530801350a6a20562149f⟩,
⟨6841,0x67442000f107083601820be058027013209004381e40c2041,36,0x2d403f74d2b040e01342670a3a897f1fac1df427700e90a241320d5d0ac4357251f07c18cb1171e067c47e000f323c64d4d560cb7014c4b84be60801350a6a20a4f8013⟩,
⟨6838,0x33a210007883841b00c1058027013209004381e40c2041,22,0x3c585120e50132038b9a83356c3038d5c8801350a6a206588b8f11f8527c0099935355832dc05312e1⟩,
⟨6841,0xd6388743e01c808003c41b00d006482c011008703c81a40cc029,9,0x188d2f5449587c996a024a44b044ac0fd6⟩,
⟨6842,0x11808b044210007883a01b00d006482f01700b00540250110087,10,0x9fd98922b1a5ea892b16a024a44b04d0c1a59⟩,
⟨6838,0x19d108003c41c20d806082c013209004381e40c2041,54,0x5591222159e469495d8c7825d45e7c6e41315210a4fccb2993fb20f84ff4c6498cb2d906318c2017dc2fc03f58d5d19fe33966748d389a1834204fb08c913ea27de5190a0b150c356c5230a3e0ce1293e442c6588b8f196e02989709a9535226a2cbe60013⟩,
⟨6843,0x37579d1cbb84001c20d8068032414009c04c821c10004101c00dc060020,23,0x3bc0aae83f52a8402908439a4013142b94ce6078b236e048039409d60e2c003cd429a88293e6414c9a9aac⟩,
⟨6843,0x33a210007883841b00c105b027013209004381e40c2041,46,0x6d011dc34803e4ca3a85420a8025607eb005101e603a41cb837109906aec4888ac4291851f00459a9019622e3c0cf88fc001e6a54d489a8b31d66478d560cb7014c4b84be60a5e179c5ab8d5b0801350a6a20a4f8013⟩,
⟨6844,0x9981b00d006482f81760b805b8280132087,11,0x48889568ab0157067e8ce516c423ae46985a5110b⟩,
⟨6838,0xce884001e20e106c030413209004381e40c2041,22,0x8ee17e027fa4d809f613ef28c85058d5d9abc2c9a5ab866c8cda356c5f30a46147c1f06527c00992e1⟩,
⟨6843,0x1a6ece884a02380a804e02400d006102d8104070005,16,0x65c2880039856607f01ccc09007280e2c2004d429a88033e132007b08fc⟩,
⟨6845,0x1babcdd668c49419c0cd03841820bf050027412808003c816c076037,9,0x11e80e9454d48438ad614dc6ab0a860c0e⟩,
⟨6845,0x3757b4ed90e9bb3a39a30ce06681c20c105f82a014009d04a01e40d006102d810406e024,19,0x25fc4ce088a0f1621545101abd105624c46709a8819622e3c47e191e326a6660d560c0e⟩,
⟨6845,0xda76c874dd9d1cd187002000e106c03041600a804e82640f2068030816c082024,26,0x5ef8ecb17ce3b4c840108723f05b7cb6b8ac4357a55306708cb1334a6ab065b80a61db654309f5148c33a44fbca0b147c⟩,
⟨6846,0x37afb4ed90e9bb3a20e103c81a00c204101b80c0052027,16,0xf1622804ce0cae12fe3ea03be8f9710562228488893119622e3cc9a9998⟩,
⟨6838,0x67442000e106c030413209004381e40c2041,61,0x13032e904b987cd90801f5040c85c41037156646985621abe1154215466d0a5e357a67f8cdb1a7127d84fa89f79464282c5430d5d90d235063b6c264095101ec6324800896a200a6ad8ccc191e320a6a540cf9aac352223f065b9a8b291851f00530f6d26ec003ca4f910b00264b846588b8f⟩,
⟨6845,0x2000f107603a01b00d006482c0140099,3,0x6958b501475⟩,
⟨6846,0x1babd4de9bb34426608003c41b00d006483041600a8050027013209003c8184082005,33,0x1a712f0251c481a88c016ea2c4807b0fd6357a2df4c0487301d5c3bc006703f801946660c8f190504b46ab06708cb1171e13fc394012001321c5c2641a83⟩,
⟨6847,0x6f5f755b21d4d83e01e20ed03c81840b404101b8074022005,21,0xb7e1f442c647cd8e4f300e1cc057880ce01946660c828cb1171e13fc3941aa735323a9cd4a9aa3⟩,
⟨6848,0x6eab58fa6e08003c41d00d806a03401920bf05d02d81600a8050026410e028,15,0x548086798ab2200625cb2508f72cec442cc649aa334025a84d2b1475⟩,
⟨6849,0x3c81da0e806c03401920b80500264128087,9,0x12522f54686088013ed2324442cc1e91dc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨6850,0x37ada6ece8030417e0bb05402400f206e0308104078037,17,0x76516641e2c3a61086143c54d0b9d8bce26ee32c45c784ff09906a0cd420c0e⟩,
⟨6848,0x6eab537a6ece804001f00f106c03401920c105b02c01500a004c824010e079030810406e01d,38,0x1a2008612b60dc42891ac035846afc6708f6d0116003c6588b8f09fe1320d419a840e5060f476d91dc1fc45a84d2b154c283e6b04d5e98c93546681ca3a97e435326a549bb148c⟩,
⟨6850,0x10007202080f80700290100074022005,7,0x64c4046078b0a241ca00900099⟩,
⟨6848,0x3755a9bd3767402000f807883601a00c906082d81600a8050026412008703c818408201d,25,0x8c035806b08607154c283e6b04d5e98c93546681ca3a97e435324dd8a461029352a13fc2641a8335082e3c658800f⟩,
⟨6846,0x10007883841b00c1058027013209004381e40c2041,43,0x627cb3490ff2a904758a389ac02cec5530a0f9ac12d426958d281a07307a6af4a3a91dc2fc86324d4c9aa3357c5230a3e00a61f064dd8007949f22165f300099a95352213a438b84c835066a10d5b12e1⟩,
⟨6848,0xdd56b235379d00e404001e20e106d83601920be05d82a0140099048021c0c204101c00dc060028,29,0x79101aa1d7cc35874c312e50b892b11ac1c14235896091fb26ee003ca4f910b09fe1320d419a8433bc69b8a3a97e435326a549bb17cc⟩,
⟨6851,0xf007242000e106d83601a00be05e02ec1640a0,7,0x52f8a7898682aba5af4d0c1a13⟩,
⟨6851,0x1e00e484001c20db06c034017c0bc05d82e0140099,4,0x283a4fb4d619a18⟩,
⟨6848,0x33a024a0e404001e20e106d83601920be05d82a0140099048021c0f206102080dc06001d,20,0x1d2256cd6000861eda022c27f80cf001e1ca0d4a9a9109d26ab0d5c04c835066a105c78cb1⟩,
⟨6846,0x8003c41c20d8060827013209004381e40c2041,61,0x32b01aa0dc40cf8fab0e982300c4b942e0a846b0092b11ac1c144b048fd9ac3357858c0d2019de28ea4770bf218c920526a64d519aac35705934b370cd919b42978d5f1a953522033c27487280e2e5230a3e0ce11f064dd8045800f293e442c9708cb1171e13fc2641a8335086ad8be60013⟩,
⟨6842,0x24a11084001e20e106c03241820b00540274132087,36,0x2cd24950a9a92bb25d45a94bcf93152b1c4fccb29964827f64ff4c2017e02fb85f78d5d154c22165f30a86146327d44fb0d081a1834a66964a32148c33a44fbca0b147c⟩,
⟨6846,0x4001e20e106c030413209004381e40c2041,25,0x11dc2fc0534c9fe96ab26bc5934d5d19cb27d84fbc30f1464282c5430d5f17cc0d4a5230a3e0ce100264b84d421ab6⟩,
⟨6848,0x8003841b00c1058027013209004381e40c2041,52,0x143c0ff43c5953f181c5574aa61a40340e4770a3a8fd619345f1480098c91b906a5477803f8352203280c18099024013a43940717291851f0a4f801325c232c45c784ff09906a0c12d9a84356c003cd4d9005320a64d4ccc1aac20086af89bb0f6d⟩,
⟨6852,0x780338100070836c1b00d005e028013a099,4,0x2aba53c8a8d145c⟩,
⟨6853,0xe807083681b00d006482f01700a80500274132087,13,0x13f32f3e4ff4c52984023b849489f513ec282c6840d0c1464⟩,
⟨6854,0x4941e00ce06682000e106e03601a00bf05e028013a094,3,0x53a4aae93f2⟩,
⟨6855,0x24a0cd04001e00e106c03401920bf05e02e01500a004e826412008703c8184082011,33,0xbbe143c42003c9951e1de06b185c09001352a6a4447f00f61fac6b14d62000f293e32c45c784ff323c6660cd29aac20084dd87b693ea282c690ca320c0e⟩,
⟨6856,0x35eda9bce804781b60ce04e826c0c204f01f0080034011,6,0x22584680ee41d30a66984b⟩,
⟨5280,0xdd5edf7645ac7d37674045819c0cd038419c0c105f82f01500a404e826c13209003c8184082031,37,0xb7e206a3a9c9fc94a016685b0846015352a645358d640e0a352214482998a1e28f802986588b8f09fe1320d419a84353c6a6cc8599983558303837d0ce129be4feca461416⟩,
⟨6856,0x1fc0ce06642000fd07903b01d00dc06c03241780ad0500274110087,4,0x2200629cba89504⟩,
⟨5280,0x6eaf6fbb22d37674045819c0cd038419c0c105f82f01500a404e826c13209003c8184082031,7,0x6a54d4894a00a661320d419a84⟩,
⟨5280,0x4001c20d806082c013209004381e40c2041,51,0x4180a9a907129ac61cca7a079329404c5498c94df26044fc897297c52f8e3de4d638c0e33a466d8d389a6b2a984fb09f513ef28c8518ca0b1ac0291851f0670949f00264b845c784ff09906a0c802900304b64010d5f13761eda6a10d5b000f⟩,
⟨6848,0x1ac712508c033c19a07c03c01d20e106d03601920be05882bc1500a004d826410e061,17,0x14961efe572cc18119a24ac49548d290b129aa56f49ab1673221640147b69a49⟩,
⟨6848,0x19a211804a022010007803841b00d006483041780b105402741360990438184082011,40,0x90c0f9899905401efe46946e412e529aa4fcc98b965329066b000509a95352223f807b0fd6358a6b100530ce1001e13fcd4d90051eda297866d1a4327d45230cef19d233ec4fbca0b147c⟩,
⟨5280,0x2000e106c030413209004381e40c2041,36,0x26064b94be28f79358066d89af13ea27de505838a87173570336852f14a0323c63ac12d9aac20086af82641a8335086ad85c78cb1291851f06708f6d26ec003c00992e1⟩,
⟨6838,0x3591a6ece884701e20ed05702a01380900308104062005,14,0x6e401832cb21c58b1a04c8179c144850f1a85351023f0d489a8b⟩,
⟨6838,0xce884001c20d806082c0138099048021c0c2041,45,0x173c2ea458d0c3396610f266ad8b3b0c0e2a98507ca1196a1358269b8d2b1a0723b86af4a3a97e431a024d482788fc291851f000792e135364144be60ff11eda6414d561050294002989bb0801350a6a20a4f8013⟩,
⟨6838,0x4001c20d806082c0138099048021c0c2041,30,0xbf21abd07e46024d4a8dc83522060c27484c804b41c5cd419a84356c51f000792e135364144be60ff11eda004cc829aac20a052800531376⟩,
⟨6838,0x2000e106c0304160099048021c0c2041,15,0x672c8c91aba282c6ad8a46147c19c2004c9708ff1294002989bb0f6d⟩,
⟨6840,0x67442000e106c0304138099048021c0c2041,46,0x3af874a0f260968c359899285c49588d612c1358669b8d2019de15884770a3a9abc2fc8634049a96ae209e23f0a46147c1f06003c88592e120a05f307f894a0014c4dd87b68a5e19b43364d5b0801350a6a20a4f8013⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3460,0x2000e106c0304138099048021c0c2041,46,0xd5e08f711800dc46c202d61dd038c006500990e50126038b9a8335086ae040086a5291851f06708f830116003c8859a853510527c97097cc002663acc8299353558414052f0cda2cdc5934d5b0ff1294002989bb0f6d⟩,
⟨3460,0x1000708360182099048021c0c2041,23,0x6b14d6217e034864ff49f613ea28c850586c2164d19b26ad8be60ff129404b84009948c28f802987b69376⟩,
⟨4833,0x6eac1e20ef07683601820bf053828013808603c8184082018,28,0xe6c32902f99032312c4200b2e966126325320b1815322dae4280ae28ce1214e6a0885599ec2152674c8540cb1334a6ab07ee9676⟩,
⟨5280,0x7c035010007883a01a00c105802bc1520a4,3,0x56fcab996a1⟩,
⟨6838,0x329211e064027813809004001e40c203e01c008002c010,8,0x17043f3c2d41a880e966a1424f84c7⟩,
⟨6840,0x34dd9770a002d813c09c0400104074011,6,0x4eb052215886a20d421a83⟩,
⟨4833,0x6eac2000f107403601a00c806082fc1600a9050027013209004301e40c2041,47,0x3ea05ba8d6b1f2a3f3c69f1ab8356c3ef4c4918510bd6426c9f315342dae2f38ac8941c2c6455c8ad212e12cec5a84b5006a5291842a84178ce1350442accf91a582152672885299c7214c32c45c7990b326a6660d560c0e⟩,
⟨4833,0x6eac2000f807883601a00c806082fc1600a9050027013209004301e40c2041,24,0x2dbe2b106388aed1a4e6258c648b872c42587cb118fd625c23db48551a95352242b4d421a83350442ac6588b8f⟩,
⟨4833,0x375610007c03c41b00d006403041600a9050027013209004301e40c2041,31,0x35ac6938b75170e3f58a5010322c604200b9d16542eb05668aa612e133306ab0a460f6d214e42b4cf91a0934b042a4d421a83350442ac6588b8f⟩,
⟨6840,0x1b4ed90e9bb2ee0c105f82ec1380790308124082011,11,0x6650c988b1135702b10a9a16d7179c6a10d418cb1⟩,
⟨6844,0x1baa07883bc1da0e805c02b4152086,9,0x18972b8a5974ad219f221526a54d4890ad⟩,
⟨6840,0x369db21d3765dc1de0c105f82b01380790308124082011,5,0x1634357059d8d421a83⟩,
⟨4833,0x10007c03c41b00d006403041600a9050027013209004301e40c2041,34,0xa5016662b345530d5c1abc098e6a14d440d3d35266a58b5096a0354e6a6c7f91a9935464b84a460f6d26ec67c8d049a5821526a54d4890ad35086a0cd4110ab⟩,
⟨6840,0xdebe9bb3a222406082fc15803b0100074022004,7,0x2b102709670001658c0a968bce⟩,
⟨6840,0x3757a6e07883301820bf05802a413809004301e40c2041,38,0x5ee073620644200b308fdd25ea563cd5c05220f1603383940716098e6a14d4410a9214e20bc6709a91215a6a10d419a82215632c45c7930133684294c829935334a6ab06070cde⟩,
⟨6846,0x69bc2c00ce06603201000790308140070020,11,0x1f406ef8e151ad637247059a9617043f3c69f1a93⟩,
⟨6848,0x7c035010007883b01d00c105802bc1520a4,3,0x56fcb539573⟩,
⟨6840,0x6eac2000f106703301900c105c02c01520a004e024010c07903801840a0041,38,0x6b58b751a4e3f58d600fdd19481cd88190cb021005998bac159a0e2c5530d429ab835106af8cd2999832e86ab04178ce133e46824d2c10a9352242b4d421a83350442ac6588b8f⟩,
⟨3184,0x6c841f006803281840b00500268124082008,3,0xd946768c70⟩,
⟨4833,0x2000f107083601900c105802a413809904801e40c2041,49,0x5a016ea1340ccb1900328665001b40d091f2e31c03940716098e6a146c58d6b351034f4d4983921b903828d4b1295354e6a6c7f91a9935466ae0bfe180e1c864b84a46147c014c3db49bb10a5350442acd4a9a91215a36106588b8f⟩,
⟨4833,0x10007083601900c105802a413809904801e40c2041,43,0x2c06505630e66307c5f505a00e2c131c5620b75350a2c446b59a881a7a6a4c5c08b89352c6660c829a9b35584004802900425c22e3c658947c1eda4dd84178ce1352a6a448569a8435066a088558d84⟩,
⟨6840,0x7903c41de0ed05c02b4152086,8,0x31245714b2e95a433e442a4b1190aa⟩,
⟨6848,0x6eaf4dc0ef06082fc1580860308104078011,17,0xad00eb22b10291173b2dae2f383a516302a5a59d88539a8435066a088559a88⟩,
⟨5280,0xdd5e9b82000f207883401820b805802a41400860308104078011,18,0xa5016662b345530d601ab82d425a80cf91a0934b042a4d421a83350442acb1190aa⟩,
⟨4833,0x8003841b00c806082c015209c04c82400c2041,49,0x2a40592000021580ce1b903828bfe180e29401ca029d8716098e6a141f21a88072434f4d499295352c6414c75962335366ab08230ff120a24140970948c28f802987b69376214a42a84178ce1350442acd3210a9352a6a448568d84⟩,
⟨6848,0x69b82800a804e024010c08002080f8070020,10,0x3c587280a241c582639a8511b66a20d4110ab⟩,
⟨6838,0x3e01b00d406402a014009c04c824010c079030810407c020,35,0x14483c59ab629102fa8a21129816ea399c76d8b5a1ad66a585c10fcf1a7c6a4cd600b8f1962642cc9a9998355832dcd421a83350442ac2f5928e211c66c0ce510a5⟩,
⟨4833,0x4001c20d8064030416009c04c82400c2041,38,0x29d84f1098e6a147e988db351034f4d499a9635364144d5b0c0e2a985060a0f92873558423865b92e1291851f005310ad105e3384d0490a9336067288529a8435066a088558d84⟩,
⟨6838,0x3757a6e08003c41c20d806803201820b0054827413208603c8184082011,40,0x16ea3a947e68bbe294014888190be70f264200a8f0ef0358c20bc67099d6347c4294ce990a8352a6a448569a8435066a088559416181c5530a86147c291868248548cb1171e6660cd29aac⟩,
⟨6838,0x1babd3704001e20e106c03201820b0054827413208603c8184082011,44,0x18da34f47050e0b1db611a0a6a874a0592511ca6f844227e44b947bc980e1c866ad8053082f19c26758ce990a8352242b4d419a8221565530a861a0921524f981c91287282c51f0a4619ca214a6a20c759aac⟩,
⟨6838,0x1babd90e9b82000e106c03201820b0054827413208603c8184082011,31,0x5b7c8438ac419162c446b58d3d352c6a6c5c49001200a6ad8ccc1aac1eda6a54d4890ad35086a0cd4110ab2a985430a3e148c341242a46588b8f⟩,
⟨6851,0xdd569b849410007883a01c20d806803041600a904e8264120086,24,0x29ac4d74a969abc2d425a80d621a5833ac68f885299d321506a10d419a8221565058aa6150c28f85230d0490a9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5194,0xd3704001c20d8064030416009904801e40c2041,45,0x144a21405714b5395a42632592098112e52ff83de4d618ff21fe66ad82639a85351033847b69376215667b0cf91a5833686758d4a9a91215a5530a861a0921524f988471287282c4b84a3e148c339466c08528d84⟩,
⟨5194,0x4001c20d8064030416009904801e40c2041,34,0x9f914d52a3c54d4b9d8c6a18d66a6c76d8d6b352c2e087e78d3e204c6a4ca250b8f1962029867099d6214a674c85414162a985430970947c291868248548d84⟩,
⟨6838,0x1babd3704001e40f107083601a00c105802a413a0990430184082011,18,0x8400be72a3c5280d630ce133ac68f885299d321505058aa6150c28f85230d0490a9⟩,
⟨4833,0x2000e106c03201820b004c82400c2041,49,0x74a288e13449f90e0a1ef26038d5b04c7350a6a20d499a9632166a6cd5610461fe24144828144a211c17ac607128727cc5530a0b150c25c25230a3e00a61eda4dd8d321a09215266c0ce519d6214a6a0cd4110ab352a6a448568d84⟩,
⟨5194,0x3e01b00c905802a414009904302000e0038,15,0x2e1c6938fd625284b5485699f2215267288529a8435066a088558d91⟩,
⟨678,0xdd5e9bb3a21c008003041700b005001e40c2041014808003a011,30,0x15302c8072e10a843a098c177200006520bdf0e6c034881910802eb05530607078b0e5032c45c7851206e20f90c759905323c64d4cd29aac⟩,
⟨678,0x8003841b00c906082c013208603c8184082011,48,0x2f9825a8d63032e2a3c21dc3c9878b181c5530a0b150c0e2c0a98c9a991e06e21448d5608db196e51285c78cb1291851f00530f6d105e3384d0490a933ac68f885299d321506a54d4890ad35086a0cd4110ab07c86a14d44149f⟩,
⟨6851,0x6eaf69db21d6469b82000f207883b41a00c105c02c0140086030810403a011,24,0x1f52329039b0cb21f364200c0398091b900b781b8851211b65280394082f19c26a4485683e431d66694d560fdd⟩,
⟨678,0x10007083601820b004c82400c2041,51,0x1e4c28909352a3c303846d9ac62a986ad8a0b150c0e2c6b0cd5e9aa72fc05f30d4d83f2208c3fc48289050054c131cd429a88293e4b84a46147c014c3db49bb10aa105e3384d4110ab34c8682485499d6347c4294ce990a8352a6a448568d84⟩,
⟨4833,0xf0064024010c08003c81c00c2038,29,0xd1906d03e5c29d83721f50131c5ba8ea1350a35ac1f21a881a7a6a4c5c49a9633306514d4d9aac20024014802137621566a54d4890ad⟩,
⟨6838,0x34dc12807c03c41900c1058824010c038,20,0x56426141a080000a180dc407484c7350a3f4c46d83e435106a40d421a83350442ac52f15e8⟩,
⟨6855,0x10007c03601900c1058828013209004301e40c2041,41,0x17612e82513ca280c6a18d660c4d4d8edb1ad66a585c10fcf1a7c4098d499ab628306478943928e3558423865b96ab2bd04b84a460f6d34ec42a4cd819ca214a6a10d419a82215633686588b8f⟩,
⟨4782,0x1b21d36e5dc4601c80d406601c20d806483041620a904c8184082011,28,0x1b90134039412ae320a1c589538d3b35366ab0a0b141c0b4640048029004250e57a096a948c28f83db4d4a9a911b226a14d44149f⟩,
⟨6857,0x34dd9d1088018409e03a0180080022008,4,0x5b0109c1680542⟩,
⟨6858,0x23011407c03c01c808003c81e20e807083681b00d406783341920a0,10,0xbfc18922f485e64aae978e30205ebcc1697cc⟩,
⟨665,0x6b1f4dd9d109403cc0f203a01c00c0052011,10,0x14c800012ca03c4c6498ad314a40941b883e4⟩,
⟨6069,0x3591a9b11808a03e01e00e607202000f207883841b00c9050023009c04c,12,0x2f6a36d0aae978e2ffe5e60d650da01c143720be617e0⟩,
⟨6858,0x6f5f5920e103c81840820300148080022008,9,0x8921c5a0d04278896f20546a6c658991e⟩,
⟨6069,0xd646a6f34997711808a03e01e00e6072031811008003c81e20e106c03241580a004e02400c204e0180080022008,4,0x2f6a0b789800716⟩,
⟨6858,0x2000f1070836018209904801e40c2041,65,0x1760302e60503ac874a17ce5330a70908026ba4da4a0b17b51c140a64d648bce2d565934b3710a8214e6960d3b19b4343c68f8d4a9a9119b433645c798eb323c6b281b883e4355832dcd421a8311b64ab8d0999ca214a67c88549a82215a42a89bb04c7350a6a20a4f9ac7014c51f08558a5e054c20bc6c20ce1⟩,
⟨4782,0x100070836018209904801e40c2041,35,0xe604b5100135946478d5608db196e4ab82639a8507c86a20a4f9ac728f802987b69376215467c885499ca34264294d4a9a91215a6a10d419a822156361052f02a6⟩,
⟨678,0x8003841b00c104c82400c2041,70,0xbb0181730281d643a50be729985384840135d26d25058bda8e0a35920dc4d5b04c7126a6a1446d83e435106a4c5e71a96323c63acb55964d2cdc57a0d4d9aac208c3fc48289050255c336466d0a5e054c6a10d4a9a83352268f8d0f1a13336869d8d2c1a64350420bc85690aa214e42a085290a921563610a46147c014c33847b69376⟩,
⟨19,0x7083601900c104c82400c2041,10,0x970801321162e3c7f89784054c02989bb0f6d⟩,
⟨3460,0xd90e7442020e106c03241820a904c821c0c2041,37,0xe871caa612c5920aef21f2490c54f0ff428da51f0b5e0ce119c03dec7f880a62006421cbc39a9e33306ab08021a93352c6a6c885901c20506324d4a9a9135164014bc20f6d⟩,
⟨3460,0x6c873a210107083601920c104c821c0c2041,32,0x17ae3ab84a8895012d423f06c21001352a6a44d458ce11f06422c843978717ce40c884017861fe20298ccc19a535584010d499a9635364014bc20f6d⟩,
⟨4782,0xd90eb1c4601a807803241700b0054822010e070,5,0x10df2c2263248009005⟩,
⟨6069,0x36422300d404041c20d806483041520990438184082011,31,0x2ed42918eb00f0c2cc85920ae515906a44d4a92ae03e45230a3e0f8321165af06708ff1014c421cbc390802f0c66b0d5610042f083db488584ff⟩,
⟨6855,0x358e101070830415009003c81c0082031,28,0x1f403e5c5f10b6f16ea2f205d90a1e1456338484590872f0e2e3c5f3903221005e18ccc1aac20084dd8d499a96353640148009784⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6858,0x1ac70708360182099048021c0c2041,63,0xe7047e8fd6136a6b145d6919a299a53308d28bb8138a1d303c98759358e40046700f811ef6421cbc38b8f1fe202985f39080323c6ab01f21a93352c6a6c80284ff33b867289f913ea19be50587c017b533e2673430f06a528c8096880217841eda5e18007947c29181320d419a841b08004c1531376⟩,
⟨3968,0x708360182099048021c0c2041,44,0x23f638e87eb02d601ec0dc429988fe35226a54d6517b533e2686004f84ff339a5190264061e04b46a0cd420d84001e1a94a46147c2f0c3e00c75991e355840109bb03e435266a58d4d90052f080a987b68013⟩,
⟨19,0x3841b00c104c82400c2041,33,0x39c200225a8d4a88db3522131ca2510ad21563e000099a8507c86a20d499a96323c6a6cd560b8f200a40107f896bc2f08422c153147c014c33847b69376⟩,
⟨678,0x17c06081f40f206c030810406201d,3,0x28b439b1032⟩,
⟨3968,0xdd5e9b446010007c03c41c20d606a03401900c105801e40d2061026010406201d,17,0xd3d18da37246e4073721000a9876d8fdd305e5a807e68fd6334a6ab0d489a59⟩,
⟨3968,0x1babd3688c02000f807883841b80d606a03401900c105801e40c2058026010406201d,16,0x2f0260248400dc8206440d47338b7516b43e00d388cb1171e6660d561a91⟩,
⟨5194,0xd63e9bb3a22310bc03581a80b0054828013208703c81840b0041,11,0x3954d4f0b1715f02d685620fd6238847286588b8f⟩,
⟨6069,0x6eaf4dd97711803c41c20c1054827013209004381e40c2041,51,0x5d24d03169d20fc4200aa60dc81fba0fe41fd83f6081c02900d0098a15884730607078b1f00060c09007280e2c2004a46147c014c3afca4d0f7e2942528c7bc0f7c0026003c6588b8f2bd06414c9a9aac350a6a20d489a8b35086a0cd2c9a71⟩,
⟨6858,0x1a6d11804001e20e106e03581a80d006402f01700b0054828013a099048021c0f2069,17,0x168226044c64a3412e533b066d8cf711cb305e5a80d598fcd1fac4428d2c9416⟩,
⟨6069,0x3757ac7d3765dc1e20e106082a413209004381e40c2041,34,0xa2e19d829ea472cc17975220f84200819103516ea6b28a8617b534e25128d459a8435065230a3e0ebf29343df8a5094a31ef03df00098cb1171e57a0ccc1aac⟩,
⟨6859,0x11088741fa0f207883bc1da0e106b03501820ba,5,0x167a2c5c5d24b309758⟩,
⟨6860,0x1babd3688c02000f107083581a80d006403041740b8054822010e0790348184082031,21,0xdc81dce3774516903221006b2c7ee968333de67b8b5016a135663f347eb15e8334a6ab0d489a59⟩,
⟨6861,0x3757a6d0fe04001e20dc06b03501900c104001e40d006102c00e0022005,16,0x1b90602408517811a7a4200d4b1032206a399c5ba8b5a328a6660d561a91⟩,
⟨6860,0x3757a6ece888c02000f107083581a80d006403041700a9044021c0f20690308104062011,4,0x179c6b302911a8b⟩,
⟨6862,0x99846022d110887438010007e83c81e20ef07683a01c20de06e03641ac0d406082e0152087,17,0x17e92988486c90f14df2e7e6278b3f174935961cdc91717582bd06874d2c982f⟩,
⟨5194,0x6eaf58fa6ece883c41c20d906082a413208703c8184082011,51,0x421cbb08c0b20e240dc5f10c0e191e40c85f3879321006b38d661a071fba67c8cf799ee23965a80b509ab31f9a3f58d669a7734e26964a251a8b291851f06708f831d7e52687bf14a129463de07be0f7d001e32c45c7910a2bd06660d5604ff⟩,
⟨6835,0x6eaf539a6dcd108c02000f807883841b80d606a03401900c105802701200790308160082005,8,0x3da34f47c018eb03061c5cc829aac⟩,
⟨2245,0x34d99d011805e023810007e83c41c20dc06b03501a00c105e02a414009c04d022010007903901840b005401d808002800c,21,0x1acb2c7a5984cf799ee0e6e5a80b5092b41fac2c4856408c507fa2f384bc15e807f01c5cd421a59⟩,
⟨2245,0x6eaf3a023007883841820a904e026412008703c8184082011,50,0x7eb1ab40e6e47300670c0e1a7e1e2c0f68523118a6accd2c947c014c3e0ca4d0f7e2942528c7bc0f7c221457a0c75993516fa666075f8013171e32c412d825a0240026437d00c619c21cc00651905355813fcd4b00cf001e1ca038b9a84⟩,
⟨2245,0x37579d007883841820a904e026412008703c8184082011,30,0xbf78fa835682dd47eb11c4239423143980e3001940264394071728f833847c1949a001e57a0c828b7d33306ab075f8013171e32c427f9a84⟩,
⟨6835,0xdd5e9b446010007883841b80d606a03401900c105e02a413a099048021c1000790308160070011,7,0x6b28d66948c28f8003caf41a71⟩,
⟨6836,0x34d826608003bc1da0e806e03641820bc05d02e01600a90500274128088,10,0xb1a9676263259f89729a0833ae67c4cf792b4⟩,
⟨6858,0x23007903c41c20d905e02ec1600a90500274132087,6,0xcec1468239660bca5094a3⟩,
⟨6860,0x6eaf58fa6c11803c41c20d905e02ec1600a9050027413208703c8184082011,23,0x5d8460709e80f1e5d48c64907c318e6318c629aca0a462f3875f8f7e1ef83df45c79935355813fcd389a77⟩,
⟨6836,0x34d82660f804001e20e806e03641a00c105e02e81700a90500274128088,4,0x35685a80b5095e8⟩,
⟨6835,0xdd5eb1c4600f107083041780a904e826412008703c8184082011,28,0x206441f05ba96231fac6ad0d661ab334e26964a46147c1f063afca4d0f7e2942528c7bc0f7c002632c45c7910a2bd06660d561416⟩,
⟨2895,0x1babd63e9b81e20e106082a413209004381e40c2041,45,0xb4f0ed861b076d85a729aa1d30a6f8c0e0df446942f596282cfc4fc894291ca3414676ccea99cf35665058462825b3508512827f84c82f6a5230a3e0ce11f064dd87bf0f7c0026003c5c7910a2bd0642cccc1aac⟩,
⟨5194,0x3757a6c11803c41d00e106c83041780a904e826410e0790320184092041,33,0xe4517b02cb01160b16191e40c85f38ab920f86b287ee9ab42d405230a3e0f831efc3de07be000f221457a0cd28b7d33306ab075f8b8f19625058d2c9a71⟩,
⟨5194,0x1babd3608c01e20e106c83041780a904e826410e0790320184092041,13,0x103220f82dd4b118fd6289469c475f8f7e19622e3cccc1aac⟩,
⟨2245,0xdd5ea681e20e106082a413209004381e40c2041,49,0xedb29aa2c485ad14df234a2b207eb167e27e44a148e211ca3414676ccea99cf2894505803688c50a760dc8264025b35066a10d458d3f35225230a3e0ce11f0652687bf0f7c0116003c88515e8328a2df4ccc1aac1d7e004c5c78cb1⟩,
⟨5194,0xd3783841b209904001e40c2038,7,0x52a076d9a9617043f3cd49949a⟩,
⟨2245,0x6eac1e20e106082a413209004381e40c2041,7,0x6a545a788c528942e3c6588013⟩,
⟨2895,0xdd4ed3b645ac7d3688c01f80f107403841b20b004c81e40c2041,38,0x6a216931caa36506e40e721bba38c0652103233406518ca9907f33266648ccc0d3d17166a44a4d14a1294632c45c79a9e352c6a6cc648edb294e3f88b508fdd2d4069647bc0f7e⟩,
⟨6069,0x1baadd4ec87537a6c0bc03f01f00f1076830417e0bb03c81840b40580208074022005,6,0xd5f8b2315905cecb6b8cb1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6835,0x6ea769db21d646a6c4481a908003f01e40f107683a01c20ba05802b80f20610208074022005,14,0x65119a320fe3e6cc8199050e5c59740670dc82c605a0c7ee8728⟩,
⟨6069,0xdd56ea769db21d4de9b04481a908003f01f00f207883bc1da0e8070830417e0b003c81840b40580208074022005,11,0x1e4829197b5179c6accb3b0c0e171e6a6cd5184ff⟩,
⟨6069,0x1ac7d4d83c41c20c1054826412008703c818408201d,63,0x2d345728e1720643ebc705108620fe59e8b3e1678357e599c564154c23985ed405313761d7e003c6588b8f35363b6ca538fe209906a0cd421a8b169e6b38cf79a07239651f0cf716a02d4269647bc19f221be63248850f7d1ef8528ca508f7e1f0652308f81aa735323fc87b69aa3118a57a00099377⟩,
⟨6835,0x6d3b643ac703c81840b40580248104022005,8,0x328466540358c9a0a760dc86c5808b⟩,
⟨2895,0x6b1c1e20e106082a413209004381e40c2041,50,0xd5a1aca282c543038b97b51a7e6acc2641a8335086a2c5a79ace2d405a84cf919ef33dc681cd2c90df23963b6c8f81aa73192529c7f91a99291851f07c18f6d26ee4dd875f949a1efc5284a518f781ef83df4009800f221457a0d5188c5⟩,
⟨6069,0x6eab34423007883a01c20d906082a4138099048021c1000790348184092038,46,0x83f8258359c66605aa99f233de67b8d038b7d203e437c8e5901b1f286a9c6ba8d8b291851f07c1937726ec5284a518f7c1efa4428d541aab0040026475f81200e2e0dc82641a830116003cb5096a01ef03df8d2c95e8⟩,
⟨6847,0xdeb6ea76420fc03c81a00c20580208074022005,5,0x1904332e0348646907f⟩,
⟨6069,0x23007883a01c20c1054827013209004381e40c2041,37,0x1941320201940c18dca0e6e6afcbf797b526ee4dd87bf15e8118a13fc29d9a590040026475f81200e2e0dc82641a8335086a2cd48808b001e34fcd4a8b4f2934004c5c78cb1⟩,
⟨6069,0x11803c41c20c1054827013209004381e40c2041,36,0x2eb05d48d5f98c7318a5fbcb118fd62f6a008004c81200e2e4ddc9bb0ebf1efc3df06588b8f09fe0dc8045800f0a761320d419a8435166a4469f9a95169e52680099a71⟩,
⟨6860,0x1b50d3608c01e20e106c82f01760b0054828013a099048021c1000790280124082020,24,0x5ac02acc7419421b0a6654cc90b0e157262b4c5290250a466b285e713761d7e0dc82641a8335086a2c045800f⟩,
⟨110,0x8c01e20e106082a413209004381e40c2041,62,0x53705230ae20b5809101a201560d94c741942332a664c8190be7161c41fcba30ab900dc5884b0f96231fac6ad0d6614162a185ed4d389a5934925230a3e0f8326ee4dd875f8f7e1ef03df06588b8f221457a0d541aab118a13fc1b9008b001e14ec2641a8335086a2cd488d3f352a2d3ca4d0013⟩,
⟨110,0x1e20e106082a413209004381e40c2041,55,0x29b82918a5f05ac3e50055806d06d063a0ca11925332a66485870c0e15905890b10961f1fac59f88e291c423946828cf999cf00dc14ec1b904ff09906a0cd421a8b1a7e6a44d4a8b4f35506aac46295e8291851f07c193761d7e52687bf00130116003c6588b8f⟩,
⟨2245,0x34da17807803841b209904001e40e0038,5,0x1001352a2e2cd489005⟩,
⟨2895,0xdd5ed3b537a6c0fe04001c20bc04e02400f206102080f8048005,23,0x3ea02af0f9b0a465d203c580ce018c0480394071704b44dd86588b8f320a64d4d5604ff09906a0cd421a8b⟩,
⟨6069,0x6b1c1c20c105802a413209004381e40c2041,68,0xee4169c99f874c235844902f594ed299a1be894293f2282c2d3c607167e34106738ceb99f133e467bcd389a2921be47c0a46147c34f833847c18f7e29463de07be0f7d22146a78c85825b09fe63240d20d3f35661320d419a84351623145c78cb1001e3afca4d0fd619343b6ca538013200a6660d56100426ec40040370f6d⟩,
⟨2895,0x3757b4ed4de9b03f8100070836c1780bb04e02400f206102080c0048005,22,0x23b80af130038c02070fdd01940264394173e169e1c5c12d18eb320a6ab027f84c835066a10d458bce⟩,
⟨6860,0x6eaf4d80e8070836c17c0bc05d82e01620a9050027413209004382000f2058,16,0x2b2e52f49538b2123542b2094291ce33e06730ced136029a651a0a0b110a⟩,
⟨2895,0x358e0e106082a413209004381e40c2041,47,0x2744564120f239e69b0d388728169e1c5c12d1acc1202336852f17b51fac34fc64d1ab31db60690a539001291851f075f949a1efc25e0802993504b6003c2641a8335086a2c4629998355840109bb006e171e32c40098f6d⟩,
⟨6069,0xd9083c00f207203801a40c8049,6,0x80e0f94200e35d46c59009⟩,
⟨110,0xe106082a413209004381e40c2041,35,0x40707ca10071f2e34641b40ea12f6a01b429d83721a7e6a545a784c835066a10d4588c516fa6660ca29aac201240100370f6d26ec3afca4d00130116003c6588b8f⟩,
⟨2895,0xdd5eb1f4dd9d107c03581a80c806082a01400790308160082005,27,0x2c5c5620e5514586a7844901aa2eb034f40f39080352c40dc8190e671d422dd45ad0fd311f86a2cc8f0b7d33306ab05c78cb1⟩,
⟨1145,0xd646a6c29814a0a4044019806c02d01600a00490100044010005,8,0x8f20d7c1648d97043c026c0848dc8⟩,
⟨6863,0x3757ac8d4d892846010007903c41d00d005801c80cc06403081680b00490100044010005,22,0x722822c1a8842006ca1693301237c023c8fe21fba5a84b5018eb328a6548cac1aac34b214ecca40f89⟩,
⟨6864,0x6eaf537a6ece808c02000f807903c41b80db0680304150099048021c0f20690308160092041,36,0x8cc1d301e5043013382ec005782d600a4336852f1acf1f1231b46b98d750a7602044a30ce10116003cd4818eb326a2df4ccc1aac171e32c427f84c835066a107eb0edb⟩,
⟨6864,0x1babd36e7404600f1070830413209004381e40c2041,46,0xbf81790300c6024840179604963eac6e48f8d047e2dbc73b8e6735366a5869e9ad0305e3f34d669a71344668400530ce129343df8a5094a31ef03df0007944a00dc2df4ccc1aac1d7e004c5c78cb109906a0cd421a91⟩,
⟨6865,0xd37674049419e08e04401bc0a805002701320900438184092041,19,0x4ca48d2848607fa1be81648a1e018c026409000ff0e2e13fc040800f0a761320d419a84⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6866,0x6eaf64426611884001e20e806f03641a00cf06503041780ba05c02c014009e04702000dc061027010406201f,16,0x206e28b05fe07702a40421cc0b96781bf83038b3f0ebf33586ab0d021a0a⟩,
⟨6866,0x3757b2213308c42000f107403781b20d006783281820bc05d02e014009e04702000dc061027010406201f,2,0xb561ad2⟩,
⟨6867,0x3757ac7d3683c41c20c104c824010e0790348184092041,62,0xd6909b11c1411a023b04860e980b5816494ed299a11089f912e528d05058d6899831f12529cd4d8d731aea0b9c29d8081291833847c18f6d1efc3de07be0f7d31d664145be99983558096c27f84c835066a10d4899e133b66b405a7806e28942e3c658800f29465284a4d0ebf00260298a3e0fd6⟩,
⟨2362,0x1babd63e9b41e20e1060826412008703c81a40c2041,47,0x4200b4a024b1b923e3411f8b6f29ea5ab073b93f228d0505873394a835361c5cd4b093a1a7a6b4c7eb0f7e1ef03df05be99983558096c2641a833508676cd680b4f00dc51285c78cb1001e528ca50949a1d7e004c053147c⟩,
⟨2362,0xdd5eb1f4da0f1070830413209004381e40c2041,33,0xe551a2a6a7811382e70a7634f403b9a961cce3a845ad093a19c26514ccc1aac09906a0cd420b4f00dc51285c78cb1001e528ca50949a1d7e004c053147c⟩,
⟨6864,0x69b32ec140093044010006602801040600270100044010005,6,0x13f877d08ea00e40578012⟩,
⟨6867,0x6eaf4d823008003c81e20e806f03701b60cf06683041780a6050027413209004001e40b0041,14,0x55d0b2133f853149b014d32c6a5934b370cda2d265230a0b17eb⟩,
⟨2362,0x6eaf58e0f1070830413209004381e40c2041,69,0x793181c5a50b3f14f52d584fc8a341a0a33b66b4c7050dc80a841500d681917115450587c60d3f1fac6324a5383220e2e25604ad096f128c03d80cf80ed06e214cc27488fe127413fc264025b35066a105a78b7d333064d4c8f18eb35585230a3e00a61f063afca4d0f7e2942528c7bc0f7c1efa022c007944a171e32c4009806e⟩,
⟨2362,0x358e0f1070830413209004381e40c2041,30,0xccb991d170203d84ad88fe1a7a6acc2641a831db66a58d539a84294e6a6cd4c8cb7354624e80530f6d26ec3afca4d0013001e32c45c7806e⟩,
⟨6867,0x35340c806082a014009003c8184082005,9,0x4c801e86a0c4a31a8411fc6a2c69f9a91⟩,
⟨110,0x70830413209004381e40c2041,26,0x47f096b1702231480e0edb33306324a53902835584004802900412746a54d69806e171e32c4a3e0f6d26ec5268009800f⟩,
⟨2362,0x66932ee1600a4047013809003e81840b00570280124082005,11,0x34501af87d0015401cc39b03f902401c584008cb2⟩,
⟨6867,0x2000f207883b41d00e106e03641820a904e8264120087,16,0x26044c64b4192e535945058a8619b633b0472ca3e10df23e057a0885148c⟩,
⟨2362,0x1ac8d4de5dc4601600a404702000f207883a016009c04801f40c205802b8124082005,11,0x5a4c7050dc81a90060c49d0716350a6a20d499a96⟩,
⟨6868,0x6eaf69db21d646a6f3a22240d484001f80f207883bc1da0e807082fc16006102080e0040011,18,0x7cd8c782cba3720b181683179c14883c59676181c64d4d561a93352c32c85f39080⟩,
⟨6869,0xd3767444941a908003f01e40f107783a01c20de06e036c1820bd0548270132087,22,0xa6114c82e6e5fa48d2967c2cf05a0c94296662e74507ca46110a33a4686cd3411cb28f857a0ce719f2⟩,
⟨225,0x1babda76bdb591ac7d3688c04481a908003f01e40f107783b41d00e106b03501900c105f82c01380900308160082005,29,0x16931c14372007080b414341670d6a01a30a76132049d0e55045834f4d489376320a6514cba1aac21002004d429a8835266a58d42025a⟩,
⟨225,0x1ac70708304152099048021c0c2041,50,0xd4580e12cfc6b54d42025a35a66b38cf919ef33dc5a84b5010df34ac681c8f811cb2c506a9cc6483f220745230a3e0ce11f063afca4d0f7e2942528c7bc0f7c1efa004c0079050353c6a4cd4b1a9b20a24428af40ff100dc02989bb0f6d⟩,
⟨2362,0x19a211804001f00f107403841780b004e02400f006102c0124082005,9,0x72814c41c5c82884ff09906a0cd2c9a71⟩,
⟨2658,0x10006f030417c0bb05c02c013e09d,2,0xa6614b6⟩,
⟨6836,0x4600e80708304152099048021c0c2041,52,0x13a232c85310c0e0f26148c5680be72ea42f3855c907c318e6314d5a1ad3282c24e8b50148c28f83e0c75f8f7e1ef03df07be993535584428af40ff11eda34fca4d001304b6414003700a626ec003c27f84c835066a10d459a91352a0384d2c9a71⟩,
⟨6836,0x2300708304152099048021c0c2041,47,0x297c5370f940a4628ac5680b4a04400b5855c8365044e02ac7f60fd6356851f07c18ebf35504150c75992b328a6ab082815e81fe201b805313761eda13fc29d837209906a0cd421a8b3522022c0078d3f352a0384a4d0013⟩,
⟨225,0x708304152099048021c0c2041,54,0x52f8a6e1f22148c11002d606ca089c0558ad0181c5884b0f8fd6159059f88e511c434146ad01b9053b09fe132012d9a8335086a2c69f9a91352a0384af4148c28f83e0c75f949a1efc004c045800f1fe23db4d54105431d664acca29aac20a001b80531376⟩,
⟨3441,0x69b72ee0e10608270132090044021c0c2041,58,0xcee120033941be83a510c71ae246980bb8cd129201c58a3e0ce11efc6414d429a8814bc28ac51487e8147228780f388aa00b2647849a88fc1c6001ac7e99a8435063afcd5383f21db640e8d4a9a91010234f4a4d001301c26a4cd4b1a9b20a26514d56105000dc02989bb000f⟩,
⟨6836,0x7f03e01e808003f41f00f107483701a00cd06402c015009d,4,0x2d3a5724c04951d⟩,
⟨6867,0x34db9771180384182099048021c0c2041,62,0x8950e062f58605c8438bc621006ad06b88df72d2669c4d2c9a49345269f06708f7e1ef03df07be8ff11eda6694cd618c914bc28780f3991e2fd638286a4006b354e0fc876d903a352a37200328fd335086a0c04080e1352634f4d4b149a001e3afc0099945355841409bb1a913536414403700a6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3441,0x34db9770708304138099048021c0c2041,55,0x4ca437d074a220a46980bb8cd11ae2524038b147c19c23df4c829a85351024d447e0a2b14521fa051c8a1e03ce6478718006b1fa66a10d418ebf354e0fc876d903a352a6a440408d3d2934004c0709a93352c6a6c82899453558414003700a626ec003ccf09ad3⟩,
⟨3441,0x1a6dcbb8384182099048021c0c2041,71,0x7d47278f8e0d5229b80e38ac62ce01d284c99633299a1be89f9967e27e45058a860d713414676cd698bce1c6437204838a1e0fd028a452f006b00ca24d40f38fd311f86a10d41948c28f833847c18ebf1efc3df0c85991e328a6ab0828137635206a200408d3d29340384d499a963536003c76d903a00266a9c1f91a953522414403700a6⟩,
⟨5264,0x369db21d3707f02000fd07883bc1da0dc05d02a013a028,5,0x167a11ee6260b30951d⟩,
⟨5264,0x3757b7cd90ea6f4dc23008003c41de0ed07083701600a804e8184076028,16,0x2cba23dcc4c967c3156421c5e3108029202f38cd299ac35586a9cd2c9a71⟩,
⟨2362,0x35379a2cbb08c02000f807883a01c20dc06802f01600a804801e00c20580248104050005,30,0x2348e0a115a5a4c04d0dc8015e0b584f20a1e29205a84b50093a31d66ab0828137601026a4cd4b1a9b07e46324d4a905109fe14ec2641a59⟩,
⟨5264,0x1a42ce865d82200f106e036c1820b104c824010e0610280104050008,12,0x1ac22c03a6009a08600b5866d0a5e001e13fc2641a84⟩,
⟨2362,0xd368384182099048021c0c2041,67,0x3f886fe1ad21c1411a051c84860e980b5816494ed299a1108a2e12e828d06b44ced99e11274524012d9a841296363c7eb006b0a7613fc2640d71354e3b6c1f9103a01026a5469e9a91291851f06708f831d7e52687bf0f781ef83df4009800f1fe23db4c759905328a6ab0828137635206a4cd4b1a9b20a201b805300e1⟩,
⟨3441,0x1a6c07c02400f006903081240700300148080010005,23,0x160880c0bb001446a9c01c82d612960ca829d9aa820a863ac2641a8335086a2c191191e355841409bb019f⟩,
⟨5264,0x6eaf591a9bd3603c41de0e703081040700300138044010005,17,0x78b17702ec001c8cb30a84421c70518ab302a63acc9a9aac35066a10d4584ff⟩,
⟨6865,0x1a6c0f804a02000f107703a01b60d006082f014c0a004e826412004101600a4048008,13,0xaba33f80c949b009802c6a59b85e68cda2cb65a84a461416⟩,
⟨110,0x384182099048021c0c2041,69,0x78b0b3a38e4607001d05ac59f822116ac25d051a0d0519db34b26b44a480cff01ce3ebc6921aa720500fc881d1a951a7e35c44550fd606440cb438b80f60a6613a403b84ff0990096cd41819f126a6a1047f1a8b12740384d4b1935323c63acd4d9aac1fe24144828006e001e5230a3e00a61f063db49bb149a1efc3de07be0013⟩,
⟨225,0x1c20c105482641200790308124082005,44,0x359e35cc6ba9acd35326a9cd5996231db66324a53902835360b9c1b913761d7e3df8a5094a31ef03df0855082f19c269c08549a95352242b404595e825c252687b684c7350a6a20a250b8f1962004c855806e⟩,
⟨225,0xe106082a413209003c8184082005,43,0x59d8b1a167e357051a0a8616a12d401c587fb00d12950632cd4d9a961a7a03842639a85351057a0a2512e1171e32c4a460f831eda52687bf0f78002642b4d049a58215267588529a8435066a08855806e⟩,
⟨225,0x7083041520990480184082005,50,0x22102d125d028a438b14a035860dc829d84c7350a6a20d4996a0352c63acb141aa72bd06324d4d9aac07e434ac7f8905120a00384045948c28f802987b693761efc3de07be0013105e3384d4110ab34b042a4ceb10a5352a6a44856806e⟩,
⟨2362,0x1babd3704001e40f106803041700a905002180c20500208044010007,16,0x5460b604bf8a2913382ec0c7594a0355820bc6709a8435066a0885595e8⟩,
⟨3441,0xe106082a413209003c8184092041,39,0x6508cca82c01716362cd539a9912743b6cc6494a705ce14ec14e148c28f833849bb0ebf1efc3de0d4a9a91215a4b84a4d0f6d00000f9007084c7350a6a20a250b8f1962004c855806e⟩,
⟨3441,0x70830415209904801e40c2041,49,0x16342a0a59d884007162cfc6ae05f3872817da5a84b5014a01fec6a8cc659a9b352c34f46b884c7350a6a20af4144a25c22e3c658948c28f83e0c7b6949a1efc3de07be0013215a69c0d049a58215267588529a8435066a08855806e⟩,
⟨225,0x3841820a904c82400c2041,31,0x24e829d829c098e0000d4283e435106a4cd4b18c9353634ac7f8905120a035c4070948c28f802987b693761efc3de000990ab352a6a44856806e⟩,
⟨667,0x38418209904801e40c2041,36,0x65c144843c829b098e2dd40001a85169e3f4c46d83e4351051285c78cb128f83afca4d14a12946004cd4a9a91215a6478ccc1aac196e03840531a8435066a08855806e⟩,
⟨19,0x1c20c104c82400c2041,34,0x29d82c0098e0dd4d4288db07c86a20d499a96354e3b6c6c69a9b07e440e8695905105366514d560cb701c26a10d4a9a8335226a0885690ab00dc3afc00980a6⟩,
⟨110,0x3c81e20e106c02e01600a90500264122087,11,0x4a38ce7112433e449d086f99c22c46472c966146d⟩,
⟨225,0x3757a6d08003c41c20d805c02d81600a9050026412208703c8184092041,32,0x3061c5c6e4107c350860188190ac418d42dd4c4b0b0d31923f34c6598c7315a6294037000f34e251b4d4a9a911b2264145be9998355835ac5c78cb1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨225,0xdd5e9b41c20d806082a413208703c8184092041,38,0x6a402271c1434648a40f9721a23ea076d8ea116ea3268c649a9b1712400480280e1333065140f31aac29183db49c612cc0026003c0f90f8328f832c45c79a98352a6a446c88d6b⟩,
⟨667,0xdd56b1c1c20d805c02c01520a004c824410e070,4,0xdc63248011aa3⟩,
⟨668,0xd3683c41c20d805c02c01520a004c824410e048,5,0x1a96319634f40371169⟩,
⟨225,0x34da0e106c030415209904381e40c2041,17,0xd3d22ca6a5869d9a9b200a0a70070829b352a6a44a460f6d28da4e30009947c⟩,
⟨668,0x6eaf58c1fc08003cc1820610208074012005,10,0x83f0dca07f20fec0c18722320a6ab00398078⟩,
⟨2362,0x1bab0fe04001e60e1060827413208703c81b00cc0640308124082037,19,0x37685650ca4045840c86e5107c22684e30009800f19622e3c6b598c915da6660cd29aac⟩,
⟨3441,0x1babce807f03e00f307883841b00c104c821c0f20690308124082037,31,0x2b280bd90800e984f0889c0dca030a060c38b893a1fba5a806b98d751fac51f09c6000f19622e3cd420d6b2f084f8800998c915da6414ccc1aac⟩,
⟨3441,0xdd5e7403f81f007983c41c20d8060826410e0790308124082037,21,0x1831b941c5cc03107c210040c85ba8d7133306414d56000f19622e3cd420d6b2f08631cc648aed⟩,
⟨6851,0x1ba9d6367403f817907d03c41c20da06c03581a80b0050026412208703c81a00c204902080dc05001d,43,0x26e45d404a41cac2f7c2c480a401541e48764073607f240c8668875f02f641fc3a61806227037280c181200e441ca07b68550001e32c45c78d6b15da6660ccb19a633326648c8019a033266508c911995⟩,
⟨2043,0x3c41c20d806082a413208703c8184092041,65,0x7d00ed43bc07061ac60e881fec8a40d4633a46708ce50dca27d44fbcaa6061e22685058a860717358665c86c2999633242c38d541aab1ae26324c6898cd318e62b4c52985130d84094c20006e27c45e10352948c19c225e096611c834866964d38946d2718004c6589a84351635ac5768ac801c207c87c1947c⟩,
⟨3441,0xd6383c01c20d805c02c01520a004c824410e08003c8184092037,7,0x66605889aac20020a6cd4c0f6d⟩,
⟨4413,0x1ac6d3604701e40e807083601820a904c821c0c2041,21,0xdca030642f838b96530c3c44f4ce719f221be4378352948c2598003ca36938c002651f0d421a8b⟩,
⟨486,0xdd583c81c20d806082a413208703c8184092041,48,0x1ef25d3493997c3224e48788ba975821a247448400e5720642c5c5ba8b5a1fac44f4ad11a9d1622401c80e00a61eda4b30d249a7128da35c43fd8ac801c24e30009948c03cc07c87c1947c1b2264145be9998355835ac5c78cb1⟩,
⟨486,0x6eac1c20d806082a413208703c8184092041,17,0xb0e319a62b4c5281e633306ab06588ac801c207c87c1947c1ad640243fd8f6d⟩,
⟨6851,0x3a01c20d806082a413208703c8184092041,31,0x2d6858919941db664048e8913d21be4b30a368b8f1ad635c456400e103e43e0c658938c002651f0a46102c1b18401880018cd200807983fd8f6d⟩,
⟨6861,0xda605e01000790340160070037,5,0xf9916583ea07508b75⟩,
⟨6863,0x6c8029011c03401840b004f024810403a005,5,0xd08080c089c0558d48⟩,
⟨6865,0xda66b182900e106c03041520a404e826412208703401840b0049,19,0x3ec4684921e1c18089c8ba91481a8c67c8ce10dca27d84fbc89a1416291851f09c6000f⟩,
⟨6866,0x8941b00b00548280132087,3,0x471ccf819cc⟩,
⟨486,0x1c20d806082a413208703c8184092041,37,0x717359e6b44ca11900332a664cd66900620005688c668e0c1fac40106b89ac303cc1fec6b5948c1eda003c8a419c235a44e300098cb1171e2b200f90f8328f86a10d4580e1⟩,
⟨2043,0x6eac1e20e106c030415209904381e40c2041,65,0x71725140fdc2cd8b301d5c5cec57e0fd62c6a45d89c419f1339a1be8aa6128e08961da83af87503060599c7051a95224e449024304420e98632cc28986c308042f069f92742230458403713e22f0845a4a460ce11eda4b308e4114833846b489c6001319622b200f90f8328f86a10d4580e103cc6414c859aac⟩,
⟨3441,0x1ac8cd1066032011c07083601700b005002641220880438184090041,8,0x1a38060c8920717251c1878352800f⟩,
⟨6851,0x19d00c804701820b0048822010e06102d810404001d,6,0x221074307f005ec090000f⟩,
⟨6867,0x37579d00c803841ba0b0050027412208804381e40c205e02d810406e020,9,0x6ea0d564200939951e1ef2642ccd29aac⟩,
⟨4782,0x6eaf58e0e106c030415209904381e40c2041,75,0x40c88400b2b30e63e5c7bd8fdd044641c4939842408361ad435584420df44ba09f91ad31b2a372089a14160e2e6b0c7168eae1056385457b8c9a1c143f5869f90df255c4004c649a9819c2003cd38946d33b045206588ac803e43e0cc859952333042fcce519b633e267346b89a9b200a1fec7b6990535580798d421a8b01c26708d6912cc2718004ca3e148c⟩,
⟨225,0x37560e106c030415209904381e40c2041,67,0x1b48764044b28385e7c72b076a0ebe1d40ab8985130d8610058b8b5a0e98449c243160d1fac4aec8b0122f223845ec8a393d61a7e3830d4a92ae33e242fcce699ca1ae26a6c80287fb3330642cc829aac291833847b692cc34206860a3699b633b04520ce11ad22718004c6588b8f159007c87c1947c35086a2c07081e6⟩,
⟨225,0xe106c030415209904381e40c2041,16,0x1a5058348bd8d3f352a0a6cd519aab01c20798a460f6d28da4e30009947c⟩,
⟨486,0x1ac707c03841b00b805802a4140099048821c0f0070,5,0x6e1fe26324d4c1051⟩,
⟨498,0xd6305301e20e106c0304152099048821c0a0049,47,0x8782108dca26443f7477816a52aba59a4a92973b2c6a4e20cf899cd271c4a38b33912722481108c56985130d842f093a111822c201b89f1178429184b3000791c8347a690cd299a5928da4520ce11ad228f84e30d489a95⟩,
⟨667,0x6f5c1c20d806082a41320870308160092041,33,0x717359e6b440079a8435166514ad11006203040b07eb113d319a3fc40f90d481c184520ce11ad232a46414d489a9503cc03849c600131eda0298a3e148c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨498,0x37ae0e106c03041520990438184092041,45,0x41b0884365410f125c1b94449c8d5113422ea1c5c8e89ac31db63594757082b05365688c668ff103e435206708f832598003c706114833846b48d421a8b35226a540f300e12718004c7b680a628f85230c829952⟩,
⟨486,0x1bd707083601820a904c821c0c2041,25,0xff422f648c469f8d7103e4641496619c235a44150d4d905135086a2cd489a9503cc03849c600131eda0298a3e148c⟩,
⟨110,0x7083601820a904c821c0c2041,16,0xdc40288240fef20a46ab00f300e134ca51b4a46147c014c3db49c60013⟩,
⟨225,0x4cc10007903c41c20de06e03641a00c10548264122087,29,0x14c0263e537cb9e13132cfc6b2885f962e33dc42f088b96a022d6437cd0399b6338460bcb1191cb29184b30a5094a334b244f8a3e138c⟩,
⟨486,0x6b1c3f810007983701820790390160092041,6,0xba9175818d46324c6398c5⟩,
⟨498,0x6b1c2f00e106082a413208703c8184092041,27,0x2d9c6c390071db60384c17901c03cc02987c18f6d1efc5284a518f7c1efa69c489f0f7828f84e300098b7d171e3afc0370cb1⟩,
⟨667,0x3757ac60fe07c02000f307883841a00c104c821c0f20690308124082037,26,0x5ee0736206442009e10dca03061ca038b893a1fba5a806b98d751fac4e30009800f320a6694d560cb135086a2cd489a95⟩,
⟨667,0x6eac1e20e106082a413208703c8184092041,30,0xba91758210040c85ba829b1572631cc6280e11f063afc7bf0f7c1efa6964d38913e1ef001b8a3e138c002632c45c79a91352a07c8ccc1aac⟩,
⟨2043,0x1bd7da703c81c20c1054826410e0790348184092041,67,0x116c2f30d94080c11243970717181c1f40a0b167e0ed41d406a4128534106738b3384420e983830ca41124090c67c4cf910bc222e45808a40f8911d2437c86f0d731aea362c7eb148c1f0625e09660f7e320a642ccac197416fa2e3c75f8cb135086a2cd489a9503e4666076d982f227c3de0a3e138c00265284a51806e⟩,
⟨2043,0xdeb83c81e00e106082a413208703c8184092041,34,0xb181670152e5b5c8e191bb159040dc5890ea116b41fec76d9007305e40707b68f7e2942528c89f0f7828f84e300098b7d171e3afc0370cb135226a540f91998⟩,
⟨498,0x37560e106082a413208703c8184092041,20,0x161c2ae4c6698ad314a1fec804829b35226a540f9147c1eda4e300098ebf00dc6660d560cb1⟩,
⟨667,0x6eaf591a9b0f803c41d00e105802440f206c030810403a005,12,0x17b81cd88191080278437200c18728320a6694d560cb1⟩,
⟨2043,0x37560f1070830415209904381e40c2041,44,0x2c845d48983111122685058a86071705363f74b500afc35082ae4d458d3d352c6324c6598c7318a62940708f831eda003c75f8f7e1ef83df4d271a5934e244f87bc147c2718004c6589a951a7e07c8a4d006e⟩,
⟨498,0x1bab070830415209904381e40c2041,61,0x173f2ea458b8840019907f21ca038b94162846168c9428750339c599c22111240e9867c8cf710bc222e49cc8b010df21bc3f585b39a841db66a2cc6494a73536400446290050ff66a5469f81f2171e32c4a460f6d2598003c75f949a1efc3df0d38913e1ef001b8a3e138c00266414ccc1aac⟩,
⟨2043,0x8941d00b00548280132087,3,0x4724cf819cc⟩,
⟨2281,0x2000fa07b03c41d00e607083781a00c10548264122087,17,0x173b2ec258c0b34916b21784520ce107fb2d424b30d299a5934ee44f8a3e138c⟩,
⟨2362,0xdd5eb183f81cc0e504001e60f107483841bc0dc06803101820b0050024410e06102c012408201d,28,0x2246381468d17ed315e67001b083631b6836e088c00aa08840fe484018061b94060c14e01200e44003cc829945355861b0c638fd6⟩,
⟨2362,0x37560f107083041520990438184092041,56,0x224637f47060d091a343e501138c781a8c5fa86e517522268543038b893a1fac23a4d42104f2f2c6324c6818c7318c6314c5698a530d803847c1800f1d7e52687bf14a11ef83df4d081a1d344668a4d38913e1ef001b8a3e138c00266514d561051355041500f900a6⟩,
⟨4079,0x3757b2007403841820a904c821c0c2041,46,0xb9f9752217c42006e503f903061c5ca0b14230b464a143a819ce2cce1108892074c33e442f088b927322c0437c86f148c2598003c7bf0f7c34e244f87bc147c2718004cc829aac319a52a40371a8435166a44d4a9a98⟩,
⟨4413,0x1bd7d9007381c20db05c02c0152099048821c0d006102c012408201d,16,0x22ea67c091119c21c0045208918e0c1b946b3c0c1800f320a6514d4c15a2⟩,
⟨4782,0x1700b0054829014009904a024411e087,7,0x67c4ce69175250a449c89212cc⟩,
⟨2362,0x1bab07083041520990438184092041,41,0x8f328d067c0ceb99c2338249cc9571136282c543038b913d1fac3fbcd421a8b35226a54a5495a235303fc449d148c014c33847b6897825983afc7bf1a29227c3de0037147c2718004cd5601f2⟩,
⟨498,0xdd583841820a904c821c0c2041,19,0x3847f898c935306a5469f893a20a207c80530f831eda004ca4d0f7e1ef03df07be806e⟩,
⟨2362,0x6f5b753ac60fe073039417c08e03e81e20e106e0368188079030810403a005,14,0x6dc0fdd0884329039b03f9206441fcc030dca030604803910cb1⟩,
⟨225,0x7883841820a904c821c0c2041,77,0xd971a12366c20d8f941942089c6ee8c77206408786a3107f08843728ba3111122685058a86071712746508ca699a032006518cca9993332466605871a8415726a2cd488cb11fac6a548280d4011d25e58c6498d1319a633cc6398c6315a6294c3600e1014c3e0c0078ebf29343df8a508f7c1efa6840d0e9a23349269c489f0f7800dc51f09c6001335466aa0d5581f2⟩,
⟨2281,0x6c802380ce03401840bc05a02c013c09204100e8038018005,7,0x1178684193f080c6b3c0c18d48⟩,
⟨2362,0x6ea82f00f807802000e006102d0160092038,10,0x7280b5a16a636308031000319a4010829100a⟩,
⟨2899,0x3641ac613f073829011c07083781b60d005c02c0152099048821c0d006102c012408201d,14,0x8ba99f02444670899f97eb2290448c7060dca359e060c00795a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨110,0x3841820a904c821c0c2041,56,0x11e651a0cf819d73384670493992ae226c5058a86071716a66508c801995332624e86c61a84200c6a2c76d90001a7e6a445c78cb129525688c669a9520a44010801100a01c207c8d14913e1efa3de07bf149a1d7e01b8a46147c014c69f06708f6d271825e09660013⟩,
⟨225,0x8003e01e20d806082a414009904882180c2041,33,0x10a02cea31c46588d2725244a989c718c9208c4094a0e141f2c42588c943928e252a52307b692cc214a42a8849938c34c867b0cf91a0921526a54d4890ad⟩,
⟨498,0x10007903c41a00b0054823c110086,12,0x2b8a42809ac12aa25625a84b1190aa33d867c8d2c10a9⟩,
⟨225,0x3c41c20c105482640c2041,28,0x3cc40e869e9a96319661b081281f21ef8526875f80e124e84f88bc2147c014c4e30966001334e042a4ce010a5352a6a44856806e⟩,
⟨110,0x1c20c105482640c2041,46,0xa22182f15883b6c5888b812830349c7eb1287251c4a54d4988c533306a585c78cb1355863248141a9b1fe24004801100501c26a60d421a9535066a44d411093215a42a885290ab00dc4b30a46147c014c3db49c60013⟩,
⟨225,0xdd583c41c20d8060826410e0790348184092041,47,0x10847780442358c446010f0d4633a467086e413ea27de4e3889a1463282c543038b829b35226a107ee8f9611fc3f4cb500d731aea25187e78fd6014c3384037000f2f08690cd2c9383271851f09f1001329183644ca91aac⟩,
⟨2833,0x1f00c806302000fd07883a01c20b00500270122087,5,0x131322d64f089f11118⟩,
⟨2899,0x37ae0e103c81a00c20490208074018005,12,0x1c605fbc1fb8722320a16807d40b751ad62e3c6589998⟩,
⟨3512,0x12508c043a10007e83d01e20dc06d02fc1780ae,7,0x4180b9e10712cca5d48d359a71⟩,
⟨4079,0x4940fd07b03d01e40f107083681b00c104c824410e061,22,0xc151438307c3dfc6dc19ca251c44a889210bc24e84e3886890d2220c5e109c1938c28f84f88a461758⟩,
⟨4243,0x7f03c010007e83d01c20db06c03401780a0,4,0x30d45d48aae9867⟩,
⟨225,0xdd5eb1c1e20e106c030413208703c8184092041,54,0x47b81aa2e7659f0bb096612d4222a07bf8c712eaa6258ae48f9303cc6324c6398ad314a3fbc8499758210040dc7d41032206a3a845ba80e116fa6660c8f1aac014c3384037000f2f08690cd249a5934e269dc9c1938c28f84f88009948c19622e3c6c88d6b⟩,
⟨4413,0x6c8b58f9d00c8052023c11c07883841b60d8060826410e0680308160092041,41,0x5e61c9e112411387301dc838c01fb8120181c1c5c9c71ac4217e6824ceb99b50ea06738ce599ca0e984a388901124090c110893a1118001e4418bc21a4327064e30a3e13e200265230d420edb⟩,
⟨4413,0xd6383c41c20db06c030413208703c8184092041,62,0x6a81a91015628841fc8cd10f2441fc3910728181c424c3a60717271c508c2d190cf358868249f794733398675cce219c2338244f4ca11900320c6654cc999923330326476d800f220c5e10d219a7127064e30a3e13e2002652305c79aa01ad66a6cd519a84196e02980370d8b354e6a640709a98⟩,
⟨6127,0xdeb6c842f00f207883841b40d8060826410e07903401840b0041,10,0x7f79037206a32347508b7519c2004c6588b8f⟩,
⟨6127,0xd6383c41c20d8060826410e079030812408201d,55,0x179822482271cb21cc07720e301d900fdcd61994232006418cca999333245fbc5a98120001e35ac6c59aa735326a602211118090c1d403a61120196e02980370c0e271c42fccda99cb33944a38892127427184344bc210d2227a441800998c935460384a3e148c⟩,
⟨225,0x6b1c1e20e106c030413208703c8184092041,57,0x16422d3a627cb6794382e7660bcb1815161efe4570d63128a226844d8a0b07172fde53589c710bf33ae66d4ce819cc3396672894711202254449085e127421a2434889e9a84319232dcd5180e1014c33847c1806e220c5e10d219a4e34b2697c9c1938c28f84f88009948c⟩,
⟨4413,0x19d107c03c41b00b805802a0140099048821c0d2048,4,0x1fa634f889f8fd6⟩,
⟨6127,0x23007903c41b00c90608264122087,3,0x5f808a3138c⟩,
⟨6858,0x19d107c03c41b00c805c02c01500a004c824410e0790308168090041,5,0x1a96193634f489e9a8b⟩,
⟨6863,0x1babce806401e20e8070836c1b00c104c821c0c2041,35,0xfe409010800e2e2c44a34173a33ae66d4b170750339667283a6128e22404490221116b217849d088c000f220c5e10d2c9383271851f09f1001329186414d561a84⟩,
⟨678,0x1babce803c41d00e106d836018209904381e40c2041,34,0x15310800f261c888498c0e0e2e508c9c71ac434124fbca3999d733886708ce09acf1fba5a80bc21a4334b269c49c1938c28f84f88009948c171e6694d561a84⟩,
⟨6863,0x37afac80c803c41c20db06c030413208703c8184090041,45,0xa210f160fc40900728181c1c5c9c71ac40ea06824ceb874c339c672cb339120088435c485e12742230003c8831784348632c45c79905326a6a10d650edb00dc029869e9a962fde61b09c1938c28f84f88a460013⟩,
⟨678,0xdd583c41c20db06c030413208703c8184090041,48,0xf7428846e4079303061c883940c0e21261c5c9c71423358868249f7947333ae6710ce119c1359e34f4d4b0c9b1fac0a98d421aca1a7e5fbcc360edb014c01b80079784348669c49c1938c28f84f88009948c171e6414c859aac⟩,
⟨4079,0x37579d107903c41c20d8060826410e079030812008201f,52,0x1fde5b14b648a8616940cfc51010800d9e1bcc375044b0ea033847c1800f1962642ccd29aac090c449c70a8e0b1a7a6a2c8a41aca00dc0298607138e2ccc42f069f17ef27064f88bc210d233f46728947112424e84344a4602a627184418009947c⟩,
⟨6863,0x4700c205b0208074018005,3,0xfe00900722⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨4079,0x1babce883c81e20e106c030413208703c8184090041,33,0xa20179c0cfc85d91360e2e6b3c3a50fef22401108d44127422306b2869f10d12fde0298670806e001e4418bc21383271851f09f1001329186414d5602a6⟩,
⟨4079,0xdd5eb1f3a20f1070836018209904381e40c2041,58,0x4500272115001e03c58855065c28805df0ea51d5c20ac5c40b7520642f9c84018062f3e4aec8a3819f1a7a23f0d4b18963196631cc5698a530803fbc89e9a8b014c33847c1806e220c00480079a10343069c49c1938c28f84f88009948c19622e3c070991e326a6660cd29aac⟩,
⟨4413,0x6eac44221d0f806402000f106803201820bf05802b81500a0048821c100079034818409001f,20,0x352c34f44b78ac811802cc85fe0770210e5cecb1e162e1fc445acb508fd633586ab069f0c0e⟩,
⟨6858,0xdeb8320150079030812008203e00f8074018005,13,0xd3d14426a583c583f607e204803940cb1171e6414c9a8750⟩,
⟨4413,0x1babce803c81e20e106c030413208703c8184090041,55,0x40dca1c0b88305e40c8a8b0f7f21006b1894514160e2e6b2889e94d6181c4e3885f99d7336a6740ce599ca0e984a38890112a2248110885e12742230434486917ef19c23e0c037000f220c5e10d219a5927064e30a3e13e2002652306588b8f33306ab01531a84⟩,
⟨3512,0x37579d00c803cc1e20e106d03601820990438184090041,41,0xdb81de042001fb83f90e2e50582d1938e27f642fc3a81a0924fe66d43a619ce3396672889004421ae242f093a111819c201b8883178427064e30a3e13e200265230c829aac35086294c6298cb⟩,
⟨6865,0x1ac808f04701c20d80640304132087030813009004101f00f0062020,9,0x7ba1442372069e8d3f2718004c0371a96⟩,
⟨678,0x6eaf58e0f1070836018209904381e40c2041,57,0x103220fc2dd4bcf8fd625764518d68878b03061ca03a80c0e0e2e3a943a611ac271c187830690cf251c6824a3999cc338867086dc18cb314a610089e9a841fde0a98ccc193532166414d5606a51f06003c883178434206860d389383271851f09f10013291832c45c780e1⟩,
⟨3512,0xd6386401e20e106d836018209904381e40c2041,55,0x6b443c581830e50303838b938e35881d40d0499d70e986738ce59667224035c485e1274001e4418bc21a4319622e3cd420cb7014c6418cc91900332664d0ccb8c991db625b847f0d3d2fde63249c1938c28f84f88a460013352c6a6cd5180e100dc6a9cd4c82a6⟩,
⟨3512,0x6b1c1e20e106d836018209904381e40c2041,54,0xd68879203061c883940c0e21261c5c9c71423358868249f7947333ae6710ce119c11b706400c8319933324326476d800f2f08690cd388b8f35406a60d420cb7014c25b847f0d3d2fde63249c1938c28f84f88a460013352c6a6cd5180e100dc6a9cd4c82a6⟩,
⟨4079,0xdeb6c8b58fa9bce807f032011c07883681820b0048822010e061020808003a00c,15,0x5dd8734073020fe372076403f707f2060cd619aa035306a6c090000f⟩,
⟨4079,0x369db22d63e7403f819007883681900c105802a012208804381e40d006102f012008203e00f807401c00c,17,0x6c212a4112ccca1906320263fc7f79aca001e32c469f88fe1a7a6a58d4d8750⟩,
⟨225,0x358e0f1070836018209904381e40c2041,76,0x20641d606570be9206e50e03c9173b305e2974b1715161efe4570d63128a282c1c5c7f794d633ae6740607076a0ea0672cce5138e0e984a38b3391202254449024304421c1442f093a1118229043448690db812dc23f869e8d3f2fde6a58d539a8431926a6cd4c8cb735460a980709aa0353002986708f8300dc4418bc21a4334e24e0c9c6147c27c4004ca460b8f⟩,
⟨678,0x1bd7d6303841b00c104c821c0d006102c0124082038,23,0x1ee86e50a21145228ac1908065065c6514c8f190b320a51f09c60013033e0dd447f1a91352a01b8045800f⟩,
⟨801,0xc803c41c20db06c030413208703c8184092041,49,0x1b7010c2b2052e96d7261242f86e5004d0e2e4e38d621a0933ae1d40ce719cb0e984a38b339120224842f093a111819c24418bc21a4327064e30a3e13e2002652306588b8f35086a2c0cf894606ea23f8d489a9501c201b8045800f⟩,
⟨801,0x3c41c20db06c030413208703c8184092041,66,0x6ad812b20fe61a439b155d0fa060040e28dca0af81da8564004d0e441ca0849874c234c17ac38b94230b46433c9471ac427de51ccce619d7338467041908d481c1845040531a7c19c24418bc21a29348669c49c1938c28f84f88009948c19626a10d45819f06ea022c00782a6128c23f8d489a9500dc35ac0708b8f⟩,
⟨2414,0x1ac60c803841820bf05802b81500a0048823411008704001a00c204902080e004001d,17,0x1b7010c2b2052e96d7261242f86e5004d19c2067c1ba88fe35226a54045800f⟩,
⟨801,0x3c81e20e106c030413208703c8184092041,56,0x32e265083e800651de03728d631134282c1c5c4b719d733a01da83a819cb33944e383a6128e1a90599c89011241c1842f093a1118229043448690ce1220c5e10d219383271851f09f10013291832c45c79a84351635ac4a3037511fc6a44d4a80e100dc022c0078321⟩,
⟨3512,0x69b03200f107403981c20d80608264122087,23,0x68249c719ce2e764a38b1a96692cce44908b590bc24e845208831a532d4269649c1947c27c452309c61784⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨801,0x1e20e106c030413208703c8184092041,66,0x52e87922cb260186e50b0e009a1d405641676181c1c5c3a611a6271c1878867928e341251ccce619c4338436e0b5016a12b926344c6698c7315a62941909aa835566ab01530375128c35ac6c886a5014c4418045978434926964d389383271851f09f10013291832c45c79a843516067c47f1a91352a0384037000f⟩,
⟨2830,0xd3606401e20e6070836019a0c50608264122087,24,0x271c6824b9d99ce2cd24a38b52966722484c7885f10bc24e844608a411062f08694cd2c9383271851f09f1148c⟩,
⟨3512,0x1babd3603f01c20d80668304132087030810407c038,16,0xf742884c8599050f266ab003707fe28f81ca038b91342718004cd421a8b⟩,
⟨4079,0x65d81e20d006682f01600ad0520280110010,2,0x2611659⟩,
⟨4413,0x27e0f807803bc1ce07883841b40d806b034019a0c6062830417e0b0057828013c08e,9,0x15252aba4d00bd2179e2d4a59d8b3a9784⟩,
⟨225,0xf1070836018209904381e40c2041,78,0x1fa0073162e2d6819707920f16021852e913d1fde30385641124271c476494711b9341251ccce619c433842c3809007280e2e601889c11340ffc5e7cc6898c730a261b081298402fb85f787eb12bb2fde45188a38d3f06426a0c0cf9a8411fc6a2cd489a9501c22e3c6589a7c19c2154003711060116003cbc21a10343068a4d1e9a4334b269c49c1938c28f84f88009948c⟩,
⟨801,0x6d3b645ac7d4de68c32014808f03c41c20c10540264122087034018409203e01d80c4040008,17,0x6cf08961d2870a9120090c0d607051274229051f09c6110635106a4cd4b1a9b⟩,
⟨2046,0x1b4ed916b1f5361e00a404001f00e106d83601400680308124014008,5,0x2c01ac2354076d9a9b⟩,
⟨801,0x6b1f3a20f107083601820990438184092041,48,0x33258d019090bc223043443ff0bce14401fa05148a2b06ea6a440f388fc1fa66a2c03711060116003cd219a93352c6a6cd5383f220a25fbc823178434ca4e0c9c6147c27c45230009990532166478ca29aac20a06a6005300e1⟩,
⟨2830,0xdd5ed3b645ac70f806402000f106803381820bf05802b81500a0048821c0d206102f013c092041010006c01c00c,31,0x167c727801d03461f406598d08071a33a068706ec210e117c230173b1fc423dc8b596a112963f580079a93352c6a6cd4c194532b065d0d560d48⟩,
⟨4413,0x6eaf3441fc0c603e81e20e106082b013808d0308104062005,10,0x84018060e6c0ff009013130e2e6414d560442⟩,
⟨4413,0x358fa9b0c803c41c20d806082f01320870308124082031,66,0x3760d61083c1f4010f0ef01b906b1889a1416227a5cf0b188199147228a4670800f348669c49c1948c320a6548cba1a8421784f882211118339a6740ce519b533ae672c6a4044b0ed438288a41a9b20a230389c71a09339c4a3889217840ea0642cd5610503530029807084860e98448093a147c220c4e300098321⟩,
⟨6858,0x1babd646a6f3442290fe03c41c20bf057024411a061020808003a005,13,0x18062e784200b188dc807f206640c181200e506414d560442⟩,
⟨2830,0x1ac7d4d86401e20e106c03041780990438184092041,59,0x2b403c988c0251444d838b9aca036e44f458706fa08961da87050ce11f0601b80079a5934e24e0ca461a93352c6a6cd5383f220a2642cc8f1aac20a06a6005300e13508452085e13e20884446024319cd0ea01d308900321181c4e38d0499ce251c449093a138c220c51f0bc20013⟩,
⟨2830,0xd6386401e20e106c03041780990438184092041,30,0x5e00358123606dc4a5837511fc6a445871274229051f09c6006e220c004c045800f354e0fc8828990b323c6514d561050353002980708321⟩,
⟨801,0x6b1c1e20e106c03041780990438184092041,64,0x126a36e047f1a911b4435406a407d00ed8393c39b017e196442000c18722181c424c3a607171ac24e38a1190cf3588450476d9a0927de6730ceb90d133886708ce08b0e34f83384037000f220c68a4d219a7135364144823178434ca4e0c9c6147c27c4004ca46190532e86ab08281a98014c0384d420321⟩,
⟨2830,0x6c03401820bd0500264122087,10,0x85e19c22c644fb0a39973a2ca8507ca461106⟩,
⟨3408,0x358e19007883841b00c104c821c0c2041,59,0x29743c9915c25141be838b844b359430389c7076a0ea068243a619ce339a448089204861c1435c485e1274223045206708f83001e4418d38990532166ab08281a981a7e6a10d45893511fc34f41908b0e352c6a6c82880a62fde4118bc200e134ca4e0c9c6147c27c45230009806e⟩,
⟨801,0x1ac707883841b00c104c821c0c2041,51,0x6b443c981830e441ca060710930e2e4e38a119ac434124fbcceb90d133886708ce08d50126a6a1047f1a8b1a7a0c84c85990535585fbc8281046353001b800791062f08690cd329a7127064e30a461a963536414407080a6161c4f88009947c⟩,
⟨3408,0x6f5f4d80e1054018408203e00f8074018005,12,0xf163ba051083f707e20480394093511fc1d40c829935⟩,
⟨4413,0x6eaf4d824a0c803c41c20ae054026412c09104381840bc04101f007c01c00c,18,0x52e879322b84a2838b8d500df4112cc859aac1f06003c8831a84351624d447f0750⟩,
⟨4746,0x6b183200e106082fc15c099046821c0d0061024810403e01d,24,0x2e7642f865a8dca12dc3540026947c014c4e308830013126a067c1ba88fe35226a54037008b001e11083a80c0e⟩,
⟨4413,0x3200f107083601820990438184092041,61,0x107f0f1e64780dc01b714ba54788ae1ac6282c1c5c945094c35484148828113d181c4e38d0499d733a01da83a819ce339667283a6128e2240449024304421c1842f093a11182290338400791062f08690c9c1938c2918415407080a6161c4f88009947c35086a2c49a88fe35226a54190806e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨4746,0x37560f107083601820990438184092041,42,0x868907e212642146dc1106348669c49c1938c126a508c9f78c0e271c6824ce21784161c4f880098dca009a1c5c30f19cc338444f4352948c28f86a10d4583750116067c47f1a91352a01b80078321⟩,
⟨678,0xf107083601820990438184092041,66,0x3e80736196a0db083f98690ed43520153155d1c1835944a610933002450476d9aa430644148828128a1b9401343a807170e985060a11861e21a6433c9f799cc338444f41ba86a534f83384883008b2f0868a4d219a7127064e30a46105501c2029858713e2002651f0d421a8b126a067c47f1a91352a0c84037000f⟩,
⟨225,0x7883841b00c104c821c0c2041,41,0xa2b10aa64786dc08aa35586018bcf8d2d2090631cc2017dc1fac4aecbf79146228e34fc153019f126a23f8d489a9506420384d389a65343068409c1948c28f84e30037000f220c5e109f10013⟩,
⟨678,0xd63e7441c20d906082641000790308104070005,10,0xa250b4f28f83afca4d14a1294632dc053006e⟩,
⟨801,0x358fa9bce885201f00e106c833815009903c0184092005,17,0x37500d623f07e98d4835263828d4b1aa71db66a6c1f9103a20a2022c75f949a⟩,
⟨801,0xd63ea6f3a20e106c83381820990308124082005,15,0x51285a78b8f19620c84ca29aac196e51f0053006e1d7e5268a5094a3⟩,
⟨4413,0x6eaf4db9a207883841b80d606a03201820bc057026411a0790308160092041018808003a005,25,0x173c271c5a50b199a0a1fac42006e401991f002d4c1fc818307ec0480053138c2f084f88009844235226414d560a29⟩,
⟨4407,0xc803c41c20d606a03041780a804e8264122087,18,0xa34182f2c62673cce692842258457089b9416291842f09f1112424e851f0883138c⟩,
⟨4413,0x3757a6dcd103c41c20dc06b03501900c105e02b813208d03c81840b0049020807c03a005,29,0x174111ee5a503ac89461fac44f45a98b8f271801b8bc213e20332004c6e40183352242001fc9a93352c0fd8c829aac0ea01ca02210120⟩,
⟨4413,0x3757ac7d3683c41c20d906703041780ae04c82340c2049020807c03a005,48,0x2e7e23dcb4a094b1fac089c6841aa71c9e0fc881d1051227a6a4c84007301c6037200cc8e0a352c0fe41fb9acf03060fd8ca29905355802989c6006e2f084f880098ebf29345284a518f7c35301108d42032135221d403940120⟩,
⟨4413,0x1ac7d3683c41c20d906703041780ae04f027013208d0308124082005,34,0x7278d080e60089c1fb994232006654cc98d481716362c76d8e0a171e32c4d5394a735364140d4c9aa3227a048038b87500e986a101909a91014c3afcd4c0442⟩,
⟨4417,0xdebe9b01c20c1054018409204100f8074018005,23,0x9c87320322065a0ed00db821f0ebe28ac1f883f9003a3540c8f1905002424d40cf837511fc022c3a80120⟩,
⟨856,0x6b1c3200f107083041780990438184092041,47,0xd601989942323666545b38edb19626a9ca53895b20a06a64d519aac22821c5c1ba819f126a1d30d4208fe351644f489b80a61eda01b8045800f1d7e5284a5180e13530452085e13e208844460890127428f844189c60013⟩,
⟨4413,0x2000c105e82c015c0a004c8258110041,5,0x128c2c5c3378b9d1654⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<108 then (if page<54 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x7c11e401e803c007600e8d680039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b0015002800480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfa01f014e007b00f401e403c007700ec01d403a007300e401c4038006f00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a011002180420082010001f9490 else 0x17002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029c05280a4014602889b400a10140027c04f009d0138026c04d00990130025c04b1acf16a645046a800950128024c04900910120023c047008d011823a4045808a011202200438086010a021004180820102020003f807e)) else (if page<4 then 0x1ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038006f9ab201bc037406e00db01b4036406c00d701ac035406a00d301a40344d5f80d0019e033806680cc01960328d6100c90190031c06300c50188030c06100c1018002fc05f00bd017802ec05d00b9 else (if page<5 then 0x26c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022a0450089811202220440087810e021a0430085810a021204200838106020a04100819ab30204040408000ff01fc03f407e00fb01f403e407c00f7 else 0x2ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a0013f027c04f409e013b027404e409c0137))) else (if page<9 then (if page<7 then 0x36a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c581890310061c0c30185053606100c18182030206000bf817e02fa05f00bd817a19a205e40bc0177 else (if page<8 then 0x3e807cc0f881f003de07b80f681ec03d607a80f481e803ce0cfc0f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c40386070843681c1038006fc0df01bd037806ec0dd01b9037006dc59f81b6 else 0x46408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c02160428084c10902110420083c5a7820e041a0830190820b041408241040207040c081410202a63576080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fb01f5)) else (if page<11 then (if page<10 then 0x4e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233 else 0x56a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a505480a8c15102a105400a7c14f029d05343b9414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a0273) else (if page<12 then 0x5e40bc417802ef05dc0bb417602eb05d40ba417402e722960b9817282e405c66b2417102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16307fe058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6 else 0x6660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c88190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f3)))) else (if page<20 then (if page<16 then (if page<14 then 0x6e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d18e00d701ad835a06b20d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cf819e833c06760ce819c8338066e0cd819a8334 else (if page<15 then 0x7680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb0375 else 0x7ea0fd01f983f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b5)) else (if page<18 then (if page<17 then 0x86a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f6 else 0x8e811cc239047108e011bc237046d08d84ef8235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436) else (if page<19 then 0x96a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f011dc23b0475 else 0x9e813cc27904f109e013bc27704ed09d813ac27504e9356e13a027384e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c7f784c20982130025f84be097a12f025d84ba097212e025b84b6))) else (if page<23 then (if page<21 then 0xa6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c0a64286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f835a813dc27b04f5 else (if page<22 then 0xade15b82b6856c0ad615a82b485680ace1598d5785650ac86ab82b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a9a15302a5854a0a9215202a385460a8a15102a185420a82150029f853e0a7a14f029d853a0a7214e029b8536294014d429a0533 else 0xb5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b88570)) else (if page<25 then (if page<24 then 0xbde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b0 else 0xc5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f0) else (if page<26 then 0xcde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c83188630 else 0xd601abc35706ad0d581aac35506a90d501a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c83388670))))) else (if page<40 then (if page<33 then (if page<30 then (if page<28 then 0xde01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b1 else (if page<29 then 0xe5c1cb4396072b0e541ca439407271f001c9839287240e461c883909ac312dc1c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f1 else 0xedc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d748f4075c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6c1cd439a07330e641cc4398072f)) else (if page<31 then 0xf5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb8f120f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f else (if page<32 then 0xfd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db1abe35801ed43da07b30f641ec43d807af else 0x105e20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b101420244040807100c201440208031004200440007ff0ffa1ff03fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed))) else (if page<36 then (if page<34 then 0x10e021bc437086c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830 else (if page<35 then 0x116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc4390871 else 0x11e223c047788ee11da23b047588ea11d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0522046788ce119a233046588ca1192232046388c61188230c35388c21182230045f88be117a22ec45d08b9117022dc45b08b5116822cc45908b1)) else (if page<38 then (if page<37 then 0x126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f2 else 0x12e425c44b8096f12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b26ae44ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127224e049b8936126a24d04998932) else (if page<39 then 0x136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba0973 else 0x13e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3)))) else (if page<47 then (if page<43 then (if page<41 then 0x146228c05179ac7145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f3 else (if page<42 then 0x14e229c05378a6e14da29b05358a6a14d229a0d568a6714cc29945320a6314c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32 else 0x155e2ab85568aac21dc06285558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a72)) else (if page<45 then (if page<44 then 0x15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305659acd15946ac05648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0 else 0x165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485880b0f161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee) else (if page<46 then 0x16de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5412742d485a88b50169c2d346dc0b4c16962d285a48b48168e2d185a28b4416862d085a08b40105c2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30 else 0x17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c61ab617162e284628b8917102e1c5c3144a042a4b845c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b70))) else (if page<50 then (if page<48 then 0x17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab else (if page<49 then 0x185630a86148c28184e30986128c24184630886108c20183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb else 0x3cc31a46340c6718cc35c46328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c)) else (if page<52 then (if page<51 then 0x1950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc639035818e204586378c6e18da31b06358c6a else 0x19c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a63348668113d199e33386668ccc199633286648cc8198e33182730cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc037001301c2361065b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca9) else (if page<53 then 0x1a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce4 else 0x1ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d24)))))) else (if page<81 then (if page<67 then (if page<60 then (if page<57 then (if page<55 then 0x1b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b917b51ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d65 else (if page<56 then 0x1bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da6 else 0x1c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de7)) else (if page<58 then 0x1ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e27 else (if page<59 then 0x1d4a3a907519acc1d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e67 else 0x1dcc3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea6))) else (if page<63 then (if page<61 then 0x1e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee7 else (if page<62 then 0x1eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e726ad479c0f3711783cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f28 else 0x1f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023dfc7bf0f7d1ef83dec7bd0f791ef01eb87bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f66)) else (if page<65 then (if page<64 then 0x1fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa6 else 0x204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fee1fda3fb07f58fea1fd23fa07f38fe6) else (if page<66 then 0x20c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a00fc8827904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199ab1206440c4818102f205c40b4816102b205440a48141027 else 0x21426ae0d5e10a0213e427884e909c183e426c84d10992130425c84b1095212842488489090211e4238846908c03e4422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c8331065)))) else (if page<74 then (if page<70 then (if page<68 then 0x21be437886e90dc21b6085c86d10d921b0435cd6410d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a2 else (if page<69 then 0x255c447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87690ec21d643a887490e821ce439887290e421c6438887090e0 else 0x22c0457c8af115d22b8456c8ad115922b0455c8ab115522a82c448a9915222a245408a7914e229a45308a511492290451c8a3114522882c388a19142228044fc89f113c227644e889c9138226c44d489a1137226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120)) else (if page<72 then (if page<71 then 0x233e46788ce919c233646688cc9198232e46588ca919423264648d6091912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b11161 else 0x23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647283fd91c935a447208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c0d5d11af358a46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0) else (if page<73 then 0x243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923ce47988f291e423c647888f091e023be47788ee91dc else 0x24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fcd67123e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e))) else (if page<77 then (if page<75 then 0xe224a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d else (if page<76 then 0x25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d else 0x263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8096f92de)) else (if page<79 then (if page<78 then 0x26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f else 0x273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936726cc4d949b2136326c44d849b0135f) else (if page<80 then 0x27c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0 else 0x283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f4358c4fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e1))))) else (if page<94 then (if page<87 then (if page<84 then (if page<82 then 0x28c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420 else (if page<83 then 0x293e5278a4e949c29365268a4c9498292e5258a4a949429265248a4880a6291e5238a46948c29165228a449487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a381abd28de51b8a36946c28d651a8a34946823f0519ca33146528c8518ca311461 else 0x29c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a1)) else (if page<85 then 0x2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a146ad0a8495082a0e5418a8295042a06540853115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e1 else (if page<86 then 0x2aba5570849955b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f else 0x2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e))) else (if page<90 then (if page<88 then 0x2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e else (if page<89 then 0x2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de else 0x2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e)) else (if page<92 then (if page<91 then 0x2d385a6cb4d16992d305a5cb4b07372d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e else 0x2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d) else (if page<93 then 0x2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd else 0x2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8d65972d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d)))) else (if page<101 then (if page<97 then (if page<95 then 0x2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c else (if page<96 then 0x2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c else 0x303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd)) else (if page<99 then (if page<98 then 0x30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e else 0x313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e) else (if page<100 then 0x31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e else 0x323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de))) else (if page<104 then (if page<102 then 0x32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e else (if page<103 then 0x333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e else 0x33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e)) else (if page<106 then (if page<105 then 0x343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de else 0x34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e) else (if page<107 then 0x353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e else 0x6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6720 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6784 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6848 : ∀ i : Fin 15, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6863) : wantedMask i=outRhs i := by
  by_cases hh54 : i<3456
  · by_cases hh27 : i<1728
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
      · by_cases hh20 : i<1280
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
          · by_cases hh18 : i<1152
            · by_cases hh17 : i<1088
              · have h := outPg1024 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := outPg1088 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
            · by_cases hh19 : i<1216
              · have h := outPg1152 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := outPg1216 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
        · by_cases hh23 : i<1472
          · by_cases hh21 : i<1344
            · have h := outPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · by_cases hh22 : i<1408
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
          · by_cases hh25 : i<1600
            · by_cases hh24 : i<1536
              · have h := outPg1472 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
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
    · by_cases hh40 : i<2560
      · by_cases hh33 : i<2112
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
          · by_cases hh38 : i<2432
            · by_cases hh37 : i<2368
              · have h := outPg2304 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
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
      · by_cases hh47 : i<3008
        · by_cases hh43 : i<2752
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
          · by_cases hh45 : i<2880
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
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
        · by_cases hh50 : i<3200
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
          · by_cases hh52 : i<3328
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
              · have h := outPg3392 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
  · by_cases hh81 : i<5184
    · by_cases hh67 : i<4288
      · by_cases hh60 : i<3840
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
          · by_cases hh65 : i<4160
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
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
      · by_cases hh74 : i<4736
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
          · by_cases hh79 : i<5056
            · by_cases hh78 : i<4992
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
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
    · by_cases hh94 : i<6016
      · by_cases hh87 : i<5568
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
          · by_cases hh92 : i<5888
            · by_cases hh91 : i<5824
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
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
      · by_cases hh101 : i<6464
        · by_cases hh97 : i<6208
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
          · by_cases hh99 : i<6336
            · by_cases hh98 : i<6272
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases hh100 : i<6400
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
        · by_cases hh104 : i<6656
          · by_cases hh102 : i<6528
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
          · by_cases hh106 : i<6784
            · by_cases hh105 : i<6720
              · have h := outPg6656 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := outPg6720 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
            · by_cases hh107 : i<6848
              · have h := outPg6784 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg6848 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6829, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank62677) j)) : ∀ i<6863, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
