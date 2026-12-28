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
    let pair : Nat × Nat := if page<108 then (if page<54 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x3c008291304032d32cf020238446012020807290c04019d5b2eab02bb552b4020080501c3041910040430a302bb685820050631d703a337190f190808080401f630b61a1601901a160f11090601f630e601c0160a09070f0803019d5b30e6018040160a10010e0a035b30fd03d9111403081113090436f21c25030503c520020518031d0704042a03061201020c07032d01cb2f8502bb2f091721074920140c041b02a201d920010f040b0803048632a9640a0c0614070432a60304190c050b070436fb182403090309070201b50309032118080808090430e301c92a01960807040c060502080b0902060c040903040816025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020535ad01971c0d04060e070501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,601) else (if page<2 then (0x202002021c010201e531ca01fc0d32602024080334e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40200704028f01cc31d21d192a06082f2011100c0301cc30b6301f30102110300f050410080e03715b30e61f30102140200907180c0203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c060201b331a101fc0321204311100807380c032f8501eb04400c307f090107201f0c0301e32d2f32fb0208018620090809160903050f00,605) else (0x338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803012c01cb2f8502db0f09172850051407150e03378a010603c0010603bc042510040331863b040801991c0c030c090135af018a010918070b0e01061b0b0201c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010201fb01082d01f931c109040631c106031728050431c60417030631c1090b0c21070188070333e5091728030185060333e50642030e7706033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a030435f6681107180824070302eb338b201947180822080402eb338b394720031f02110902110e050c140b0d070231880180043d3b050402a5318801800437251c080c090230a40482120e15050333ad01cf111c03090807021b02bb1601b119100f07035b33ab5b68031510140c090330fa01b60c36070901060809030a09080305039b3a0807150305070234844e6607030402090608240f02070e0106010133d973450107071f070230da38780828071107190904049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08672004050600,584))) else (if page<4 then (0x1c02702045b01f631d10f0907061a60090631e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e08210903019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a17080302905930a302db481828180709052f8502bb01c10619050431d0018c351f012228280811100b036001900f0918200605262f2b3d1008081b06010502010f0e0333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e82002042d018834a50183110709170804019f300c24040334e825020432ff506b20051f060303c51b020437241b0a0e05045b30fc03e312060719070c090301c0201c03040e3103060f0903070301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e11806080c050600,561) else (if page<5 then (0x2a5328804082f202907022f9002f8041f14240f1a080231884f350704323b070331884f350704311b21080331880180043706050631880180043c011f011b080304b33288041b09132501031404080c02028e02a53288045a02010306120107130d0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040608040f038507211c05050915090235a6172a04060e10070201e32fda01c4040810030c1009380206083017080a0710010b1602623707071a1a02040121020f0c010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe090e030501a70a0707020f060334b30198020535b219010e04032d30eb01e8480e010938481007080c0301e0100b0404032d32cf018060220138070232d10180700c0606060301d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f011904052d5a34ce1807020f083009025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270a023192743b18040432c51b03cd0214100807191f0a0236e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b042005035a33de205137050434a601b73018180c050700,643) else (0x39538040612030315080131b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a0404019b1c0c1904010512080304b52ebb03a62504182a021311100b0302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e8072218030603028e34e82021010204070237820c2c0202050236ff201803030114070101f931881f1c044537202913050b00,541)))) else (if page<9 then (if page<7 then (0x30fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f24070601952801c8010d01091b0411080b03048631d8180841270b1e10090502e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101892c31bb03bf0c0427091206010608110823100101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a022ed302a7287a0204183708110a03019d5b30e672020c2f180f0a0a0302a52fc201c41c1f0938040408301f09080e0302eb33ec03300c0a0604049d329c0204081f28110107100b02318a018040200f05035c02fd31d9780f19170a08044330df7a02040858010e09032f9901ed0c740c141c07180905328a260e0c1711060430b0360180210712060711080a0401e233c90201b3080a0707091b0a01318a01801f221622060230fa2837202011103f0a07111a0c0136de180c0c2c050201e32d31ab01ff0907311f180d0b200c0336e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c0441060e07060236da250335040303ad0403082d050301c708111c03050201bb061a22040301bb061f1d04032c3b7907180d011b0102180b0133d160100309062f070236de241a03140916070101c0201c030315050700,643) else (if page<8 then (0x3a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060331d91719120e47190711090231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236e6240c14040236da301d0328050103ad30ce3017100801a0070230a502f160123e050201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b30180030531b87a064017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0234970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b9180e01210f0a090301b5019d32b926013007030e09020189015902a52fa7020a5402019a1f20020919042110071808060a08180230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0205019d31d9504718050501885b34ed02080708110724050b00,615) else (0x1b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050202e8338e10402015010b07090201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f060131ca2907107005022ebb02a7287c0408100f30090233d23037030301cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a01800838040301e459019d31d922020c071908271809170e025b02a531860180044209070332b206083809020c070201f92f8502b301804f05032c01ca31f0080b0d2838080433d4371803032f8502b30180400f0503318c0180082f1008083c0801432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e9404128060201f631f0081828190718200903019d31a90c740c0c2807061a090b022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f04035a31952020210f30070333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c090329050436f2101904062d050700,582))) else (if page<11 then (if page<10 then (0x4d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281906022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c021144050700,584) else (0x2a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e0a07013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe190305074106022c01b531d5502a023b091010180731072302011b010215150231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d7502806010504061210060b00,485)) else (if page<12 then (0x5a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f38060231d902d2019718083006025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d7010803910f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f08032ed702bb101f090b151807690a0530e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b075008022c5b2c31bb01984808170603383807180e0333fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c0211707040301c01722030401c0201801060f020808001e01030e0103060240070400,600) else (0x5b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a030401b93709030401e70a08060505025d2d34a107211705050710201c0620060f0203120201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d0134880180570a18170601328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060204b52ef102d9011f1f12432306070b0231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e05130407050c080b00,622))))) else (if page<20 then (if page<16 then (if page<14 then (0x300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d326034867050234880180370719050234a9019003040908030408390a0101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f0807190702018701cb31c02f090c0b09010618123e0811281001348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f29070509051c080900,550) else (if page<15 then (0x1af30081107051a07013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060204b531a51c0401851728070230a403e3380710050201c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f060102bf01af30200a080d07012f8602b27709404406024330df7a064f1101170803049d329c06084304110107100a030c03038908060102071404030c09080c0f0401f90c33090107070203040c0b0230a103bb1f1b020b1207070507090c0201c12e0907040301e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e080706011731873b20202f11080315050e0213050406110131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050210100202180840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f01090400,514) else (0x1c020020501cf1c02181c050401eb021804140403070301e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080101af121e120e050330bd02b81e0140284107051a0a0b00,474))) else (if page<18 then (if page<17 then (0x8180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120a020109070232d16b10086d1206032d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb251c0309080c0800,473) else (0x1bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc02313302018607022d01cb31d00e0109070917050507130412761002202002022d31fd019f411e0109670803201e020230010332ac01c03f0a0711060310010302010331910198283f0a070808010e020f0c000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3180d0400,466)) else (if page<19 then (0x2eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a2705011a02d917090111060703061f3b260d0132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c0301018001032001031001030208020201f00f043804014001021001020220020108180f0300,446) else (0x2a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b3947440402018630eb02b0030d0f090f0d0408072101170f2024120201c00f020601c10e3003061b060230df03d10408070c060236eb3c03090705022004020202a5328a480f05040810030902379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d2806023185210209318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f31100b00,539)))) else (if page<23 then (if page<21 then (0x2e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b025d2d592d01ca2fad7b01a9040a0102020507220f4f20091815026e2f8502bb6858050402a132200717014f07045b319602a12f071c0205170102113c20100f111100,480) else (if page<22 then (0x34b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507022d31ba4e01f101af3d0408070203100c0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a01038c0441060e07060250741c1f030e20100f0a27241c0d0301c0011f011b050301b55b34c70711101a0304170a0336fc1d020633a40287018c1c0216030912090302e9019d329b3607071123030307080504030f0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903032f32fb0a0e0220180712160a031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031001032d339b1f09170a1818270f080b0202060202040438030132ef0408301070060232c51b02ce7c10201030080102bd32ee0e01210f090807091a2520052b0f0132ac245b20081949070231f06f1009170a26070133c47720110400,598) else (0x1a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288018302023c010238080202040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a10105039637020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e10140700,411))) else (if page<25 then (if page<24 then (0x329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f090810070202bd32f518091719080107180f111f11080809110120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e160900,451) else (0x432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f1012060742060330fa5f2020213f0a0718090130a303a317086110060118050203161f09070104872f88029c0f100818030620070a26410e02172ed902ae1c4603071004040709010a1c25011b1202028e028f2ef02d02e3031b04070a490201030612100230fa01a20204183f0a070402bd019d2e31a604020609010603021b300a26200901071008160131e120018503023288010431db047c030201f7319f38060e70060231df40037a0403401073030301c0201f030204180700,583)) else (if page<26 then (0x32c40180402707050232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a1606025b019d31e00f192021070e112010110d02019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f85038a200189180500,545) else (0x39f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a3373721190600,443)))))) else (if page<40 then (if page<33 then (if page<30 then (if page<28 then (0x240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b1c02011130060134d4350321040136dd3c0309181a0600,429) else (if page<29 then (0x4100202020e0202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f070102be30bd02b0080710050602040807113718090c0b10141401028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c030638070230c0745b111f090126061a210b0232b601af20020f0206080f0405010718071808091803140104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f091506015930bd028928101602170702100807123e0910141201039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe01090813050204401b0300,518) else (0x2043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ad01840c171907060201ff021606260418070132e101ae0201b922031c020109390b0536da22020501091b1d030913070132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010220010304023e030134d66b040739050120010304083803012010301d0400,476))) else (if page<31 then (0x35f7630c10061d030a11090132e102c908018841050230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060301f72fd701dd04180e0110091709200809271f100301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a256002019a1f2002030517030933200f0402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e09070102bd32f20a011b0213050506090803090409073f0a0f140201b532f518091719090e0a16111f1108080f01308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120043c1f0400,601) else (if page<32 then (0x4004020202021c0301018008180301018a01020180010340100202020e0202040c02020808100301133810700402338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c06031a070335f760031c060b12070301b55b33e7600324100b03090232ce023b090b0c1117080a262302011b0f0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502328f019202044807181118090232ae01980c0c0a063f03060902432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517200800,621) else (0x3c401032540020120043c0301018008020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c030331d028170901071007090903328a01042eef03b30204329c06020432880105020408030331f5031c0407110703064f0a0231d01f091709010717080431ef200a1b031206032f8602ca2029040631d01f200a1e050504080f200a1b03080a090331d01f06031709011e09090a0332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f0303019d31d8070110081829080607071108180a0718070a260b03202002022f890d2a02810810091729090631ba1f060317050831ba1f05010b0f21080809271f0c0201e331ba1f0917091f090916110f0808200f010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e03010180041c210400,452)))) else (if page<36 then (if page<34 then (0x38080202040425030033a74f0d071031060136da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c0182718050427041418096706014302a50915202202090d090227041418040307071108180a07110e0a0a02019d2fb5029c300f0a0710030c0901660d0131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a04034003151803072640210900,476) else (if page<35 then (0x32d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c04250300,367) else (0x32cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f0267080130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731030407020f19071921070234aa0731190810060332fd161a030706090801020904090d023288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a13070458070231d9420e4718050335de071109171910070a3a0408190d0132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d13050133b20971030337092051061206012eff01fc03070911210f0a025b0a0f0d0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0135de0711201910113a040904018934a91820191008093b0308110c0231fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff01057132901001830204280700,562))) else (if page<38 then (if page<37 then (0x2d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f040330a302cb0e1a17091008071216400c0208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905025b33ce07020f091729070a0a0734a9090f0910071910080916111708110f02019d2fac01fd282820081002020b0a1f280e032d2f32c3290e11090116091f12151c01151011022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a06035b019d31a9382830302e0307070b014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb2069280400,517) else (0x2be32f408285f050235b2721d030235d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030131aa2d2801c80f1908071928010e10033d0f0110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711050433cf0870100807073108012d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa0809101718060135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f290a00,421)) else (if page<39 then (0x1f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a75f40290400,405) else (0x34c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f6081018050330e601802f14040811070103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f200819050430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e0109382e0600,513))))) else (if page<47 then (if page<43 then (if page<41 then (0x19d32b810180403180a1503031030020233c62020191817092f080231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040134aa07311921570601018858338e104011500701339f1d1040110f09070201f00f03020438060132ac018047183105012d32ab01ff1809170a370f210a025b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b05042d32a501d32b0518140c410f0a0432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919021d300900,523) else (if page<42 then (0x1c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003db2f8601ae0201b922031c020109390c0436d703041e040436d70107038c030919040436f8010503ad041d03090501452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c622154004011004020202023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f3010310600,431) else (0x2bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f07020a01b63f0306010707053f0302040105020a060a0a0231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a090318019f06182307170118090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f07020280080907200a26070301942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a5010240010204080201404004330400,609))) else (if page<45 then (if page<44 then (0x35aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080331d94e0201fa020518071e021d2b0c0435901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f8071107181101370a0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c1060360800,514) else (0x35aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d09015b32cf01f80708171107022d33a901f80721050333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070234a20f31482105032d33a901ff080404348821780e0119060334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837080a370800,523)) else (if page<46 then (0x1f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d040334b201800870100f07020f110a0132a4200180410f0f050c08010230fd02cc06085719070303f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a080202bf32f01b090b0c281226200306380d002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad0201831131370600,542) else (0x19d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f0139060032c63007290710210a4e09012c01b531f501970840190741090131bf0450280a3e060131f501880f084019070938090131f501882848071031070101f80703020c050231d9780d030301f807060b300501338e0840190718060201cb30d90180302028070513090228380a0607090f29080133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050234a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae1065190f20380700,519)))) else (if page<50 then (if page<48 then (0x38010132df02ce0183030e2b0601404002023c040201018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e3a0600,515) else (if page<49 then (0x1993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301041c200301019d329b096c040230a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c9018803393d0700,568) else (0x31cb01fc0d171b48071a080301ff0503190f050203d930d90180030531a831080199040301f90611110e08060102a6308a08743b092008100708090126190f0234b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f9262002180f51400900,541))) else (if page<52 then (if page<51 then (0x28f33ce090f05041721011e10110c0233cd0c2f410711081f08012d31bc6f01fb04211750131d0a0101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d001050008018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050234e04b027c071e0e0c080102ea0408090d0b0303092110440c022d32ab335301ff0513095710250b0c0131fa1937091f050232b7019f102005231226080334a50678071818060231d11f0917181009090e19170b0233ef070204019e32a929061f050333d10197071104022f8502b3018040040334a506780e040434a70183071a0f08410700,561) else (0x32d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c020208180202101060030132f93d18065705013f040d020e07030e47090101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030131d11f091007181009090e0a0234a30e6f08040202060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d9504704022018103804022028092f0402100917030502d031d020090f0828120803319502953b0920081007080a260b0235d80677030331cd02830816401a200702021e0202041c0202081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db2750191f410800,458)) else (if page<53 then (0x3393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306440800,377) else (0x34e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002022d339b1f09170a181808052d339b1f200a18021616110f0b021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f020332f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c480700,427))))))) else (if page<81 then (if page<67 then (if page<60 then (if page<57 then (if page<55 then (0x1802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e03022d31bb01e01f0603083052090231bd46019a1f091e06065b31bb46019a1f020502040b0f1a053b12024c110001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d701870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f508780f040233cf06027e040335aa0104038c010432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134b177070207051b070130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf070110490500,400) else (if page<56 then (0x1ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c0309184c0600,541) else (0x3af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e010905032d31cd01ed060e050401ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e03012001031008780301200103104002020838404d0400,398))) else (if page<58 then (0x187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f09032f33c70e110904040f0a180e0a270a0e0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d101890303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f03020408500800,414) else (if page<59 then (0x33d47a1807015906002d2ec50180030132e102c91078040202bf338407061d02010307080903040909070721120134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070906012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f3020180540400,406) else (0x41c040301018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6180701590500,396)))) else (if page<63 then (if page<61 then (0x1e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08031f05010b0f05061f09090e04065b33c70e1104050b0c0a180e0b03011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07026020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc1c045d0400,535) else (if page<62 then (0x2d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080204180908030c0a17080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e1103060407070401e01f0909022d060302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906035b31cb1c01e00303031607021c1c0c030f02a10e030905070208220e030c0231e901e0280831023d07010401dc041b0304020434043c0b0101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a090201f91f06031a1e010936600a00,572) else (0x801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea0180020120027e030102027c03012008020202060202040478030120100202020e0202040c0202080870030101f9030903090725020a024d0b01043c020208380202103040030120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c0202080810030131c201890f6104001c03ea020134c0010234970180600300,352))) else (if page<65 then (if page<64 then (0x34b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020235aa010403940701080401100402020202046904006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331008650b00,395) else (0x33fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030232eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf08780602700600,426)) else (if page<66 then (0x1fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de20040230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e1008013395201110120f78070001800101020602770400018001012f3583067508050104020603012d31f502f0040609151b0802040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4730300,472) else (0x2eef02da4008040201020235040435b9020205300b0423080101c0300807040201c0010538060121040102cb26190908101a07013f05050711050328170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f07020117020f0828060309030418081117080b090101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b0400,498))))) else (if page<74 then (if page<70 then (if page<68 then (0x18801b60207019f0a3003050289010730a901087901c0020701b12e020807050301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c090360030199030b06040c040f0d0f0d03150f022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d050531dc01af140c070a06055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e02203207012eef039d022601860500,515) else (if page<69 then (0x80705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f0703011e0504080f220e080302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f01990711100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c0020632fb01b60a300807210101870900,497) else (0x1af1120070a050301c0200717010e0602028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719080502ca1f090b0c0908100804018d01d6030709070307031902b120410404019d2eeb4a029c0f10081809190a0407070a0706030807111801020c0d026004018c030c09073110040a032d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402cb0e1802170918070402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030402ca46030711050412200703040b1d100106050302ca49020501d70a1a0304140c11130404019f100b021305140b04090302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e020801870400,498))) else (if page<72 then (if page<71 then (0x1b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020502a407110818050501bd0a160a180503019f10380a0e0a01870700,519) else (0x1c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a040331a21f090b0c0901071309032902a10f10090f0811080b0a030a07070507050307070208070d04100803040b0202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07051c0f01870a00,409)) else (if page<73 then (0xe0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807032d32f901df030501af30020502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f05036e01fa0306152021070301c0031d031b050301c00f11070404241f0104170503266401c0071110170a071001180c010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e030401bd061a0a17010513080101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c0708043006021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071118071201870a00,515) else (0x281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070132b32801c8010d010907090f0a032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201f709190f0818060231f3018801b61a0807060408070d0b04110603018801b629020f050336030c045d01c0030b010202050703020303021309140331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070134aa0731030334aa071120040307020f19071921070120010230100202380103080802023e022001870400,502)))) else (if page<77 then (if page<75 then (0x6f60019807182906042f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c03020401880900,554) else (if page<76 then (0x201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c0301103002022010020238081003014004020202020c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d1120703021329071101880b00,466) else (0x2001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020010f010e05070101c020100f040301cf1810080302018c0700,410))) else (if page<79 then (if page<78 then (0x2e80b11030502e0100c03030604019008001e0240030120010310010302043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e060402ca0711101a011d0704019f1e2a17010906022d02bf043a04052d02bc07033705051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c0440030120023e018d0400,431) else (0x2f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d92117030302d90818081005031001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c03090401900b00,516)) else (if page<80 then (0x2b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030104080907140c3007015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b050301f30c0907141d060234a6040711090f08111f090140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f19100f01910800,409) else (0x2801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b08026a4402019a1f05040811031c0b0301bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f030203104001910800,402)))))) else (if page<94 then (if page<87 then (if page<84 then (if page<82 then (0x1b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030103c010020133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103001950300,459) else (if page<83 then (0x338e010332fe10180302338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b06011820020201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e1071110380502338e18020302bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020430d60a0e021e0a0709070901400103200206030134a6041844040201bb061f011e050202ca031c07021705020307130b02018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f0201990800,450) else (0x1fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c01990400,374))) else (if page<85 then (0x1c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c03080927060140010204200201100102030c0918031d031008010c0801e8030507080d0c030518080b0e0101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d0602018101c11d03160503070102b23c020104180602221d030303081107020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f2106014020019b0300,449) else (if page<86 then (0x1e01f0302040830070133ca0418050103080708210a011c01e0030913060308141c0a01018b01c31c2003060602018b01c03f06031806014f3c01c30319051b07031d02cd0407010907081809031d02cd040809101711080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050229273a01c3040810200a090301c11e2005050710070121171803024e01fd3f051305021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b0502019d31d404080910080f111001019f0c0001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e0700,509) else (0x20010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a10400,368)))) else (if page<90 then (if page<88 then (0x28910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a070707090101f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc0904033001a50600,421) else (if page<89 then (0x2d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090f060102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd100807190701a90700,424) else (0x40838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073001a90700,391))) else (if page<92 then (if page<91 then (0x1f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c0602040809100b040811080132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc010414060210083801ad0400,486) else (0x501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917090101b7090003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f0505172001b00700,430)) else (if page<93 then (0x319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e010302a607031502190208080101fe0105011b200701b70800,490) else (0x4023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e021706020402a00b0102020c0b0213070b014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c2001b80700,492))))) else (if page<101 then (if page<97 then (if page<95 then (0x18010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e0217070101ff0301180c050201fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a00,417) else (if page<96 then (0x8041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c0401c50400,325) else (0x1c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110041c01c90400,356))) else (if page<99 then (if page<98 then (0x818080301200206030120040202020204030133d018020302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c01d10400,333) else (0x34a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1001d90400,354)) else (if page<100 then (0x284010101ff010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a6080b01e40400,301) else (0x1f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c028d0200,278)))) else (if page<104 then (if page<102 then (0x1c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae02a90200,280) else (if page<103 then (0x19901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d90200,278) else (0x18101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a40101019c010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d02fb0200,280))) else (if page<106 then (if page<105 then (0x6501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e0101018901010185039f0200,231) else (0x3101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd0200,216)) else (if page<107 then (0x2b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013503f70200,263) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f70200,67)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6863 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6863, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨528,0x6b1f4da0e106c83041380990308120082005,18,0x392818e359c6a987481ac504203a00d5e8ba419906ae06a38d591db252e8a6014c2⟩,
⟨153,0xdebea6f4d8100070830415c0a604c825811a087030810403e01d,23,0x687056512ae2cae1dc061181a308000264c9394ac293a4eb0668912519a01130d531aad0ec01ce4094800f⟩,
⟨153,0x1ac70c803c41c20c104c821c0c2041,74,0x3b8028e11181e702350a2e1c9236b81fe0401031a6558c9e992232d065d4c9a19b9336e66d4cda0cb01dea388c3c18cc8298c6af4d6009691ab841acd629ace013204a439c87600e4a250c3ae1aa612186ab41080d5b191045506761140228e4510248044c21b44a5c89b9167293a52c07c393ac19a24494009000f2f50500466814ba298053086679aba⟩,
⟨541,0x358f9d1070836418209903c8184082005,12,0x43a2e605d20cc8293a3b64a5d14c029843348a580cd1⟩,
⟨3208,0x1cc07883701a00cd06502b412204c,3,0x374c995167b⟩,
⟨6863,0xd63ea6f3a20f1070830417e0990438184092041,44,0x2d30594070f8c88301c37840338fed17c60e00516890a03e66ad4d5c1abd20a841b010e9967328038fc8a19ace04323348a581a9e19fa3344046800f2802334076c94ba1f2e3e606679a4633c46904cf18099⟩,
⟨1847,0xdd5e9b44600f807883841b80d606a03401900c105801e40c205802080f803a005,11,0x1e7039b818d0e641ce4bd40cc81748649ccab9ace⟩,
⟨1847,0x1babd63e9b41e20e106082f013208703c8184092041,57,0x7810b6e42883b016970eb817ecb2a14ec0e124c9c954148828f644c0a1b07250e6e531063f8b8d337464b4d6714ac293a52c067e93ac001e4494a008ed929745300a610f97199e6788cf399f9351e678ccf719e418466a98d6793ae2f503340d1599e601326acc6640ba4⟩,
⟨6864,0x35edac70a404701ac0d403401840b004f024810403a005,9,0xe6e0e8234902008234016435903990129⟩,
⟨6068,0x1b7cd7b6b2358fa9b12508c039c1cc0a404702000f207883841bc0dc06d83581a80b0048821c0d006102c012408201d,17,0x17cd2f6862ecc6897de1c3e3864b5a980e2286388cd680de1031a003ca009aba⟩,
⟨1847,0xd63e9b41e20e106082f013208703c8184092041,69,0x27d0ec027703ae05fb2ca853b0384932725505220a3d9130286c1c94bda196432446404c9419b7336a66d05cf8da5359263aca631abd35806aecd62873717483320a56149d19fa15789d611250024003ca008ed9298053087cb8f98199e6ae8cf39a4633c467e4d2099e333dc67906119aa6359e4eb8bd40cd03456679804c9ab3⟩,
⟨6068,0xdd5edf35edac8d63ea6c4942300f8073839810007903c41c20de06e036c1ac0d4058024410e06102c012408201d,22,0x65d8fbc0e8e33247da909b30523fdc9f096c31fe03784bda018d001e5004d5d1ac9324e659cce39ace⟩,
⟨1847,0x6b1f4da0f107083041780990438184092041,60,0xb6e1e0c3b013600eb847308a205fb2a1853b038492a828f650d839297b4325a6b38c759abd358041ac835105420d81cdcd531acf18464eb8a56149d29606a7867e93ac224a5ea0a008cd01db25300a610f971f30333cd5d19e7348c6788cfc9a4133c667b8cf21a2b34f4679804c9ab3⟩,
⟨4893,0x358e23011408743980fe07883981c20d9067030417a09a04c81e40c2049020808003a014,36,0x3244101022619b533744c745bb17cd1fe05a90c14980c3168538877a98eb298c321c5d20cc829604eb0bd4140119a03b647cb8f9835846ae8d1d975b2ebc5df067e9a88⟩,
⟨537,0x358fa6d07883841820990438184092041,60,0x2f6863acd5e9ac020d641a882a106c263a04a43b007250eb86a9810c969c2d345a78a739358239445108e29650255033e8baf152d2cec50fc39b9ab329585274a580cfd2758003c8928cd02f503b64a6014c21f2e3e606679aba33ca679ccf91a4633c46904cf199ee33c869e8cf30099⟩,
⟨1847,0x37afac7d3603581a80c105001e40c20580248104052005,24,0x164e2b607370a5235804144450977c1d742e3402d81c210de0d74cdd194019fa6ab44a181a9070002346640953⟩,
⟨4893,0x674049419e0a404701c20de050026412208703401840b804901e00ec04001d,9,0x134a22804714384875c0ad2060c094800f⟩,
⟨1847,0x358e0f1070830413208703c8184092041,68,0x8b439b8a760ad8005251ec8ab952d08661c9498e82781ac8392448c0915145c1fec51b0a3800da019c0e11964327a63f4c911901325066dccda99b417223bd4d6494c635806aecd629ace0e6e254c664149d19fa157866800122f503b64a6014c21f30333ccff19e233f2678c04c9aa6355a250c1c0090c04323344046800f⟩,
⟨537,0x1ac707883841820990438184092041,62,0x9b011cc228854306de12a828f64554a1b152d0e4a4c746b20e49145c1fec51b006d00ce0708cb39940324e2560d671ac91dea6af4835906a20a841b039b8380354c2430d56821929585274a581a9e19fa4eb06689125011a003ca008cd01db23e606679aba33fc6918cf119f933c667b8cf20099⟩,
⟨1847,0x32ec22c078834019a0c105f82f01740a004f8264122087,9,0x4cd2ca844e0aa81140238a15789d61125⟩,
⟨4893,0x1bd6d63e9b028011c07903c41c20cd06082f0132087040018408201d,38,0xb60182b2eda42683a3856d0eb81cdc5f18a2e0f38308c9d7149d27585ea0a008cd0298053086679ac23574678cd159a7a33cc02644a1890c19a26a94d531aad0e721cc8094800f⟩,
⟨4893,0xdd56b1f4d80f1070830413208703c818408201d,50,0x53e03d403122b6005609dc2134439420216892ef850fc98e8de1031a04a4399149d224a33400469ac2357467b8cf200991ab606a40079abd31d666e8c9119b532ac66e45c88ef5298c6b144b48f871ab852e86678219128624306688cc8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨4893,0x6eab58fa6c078838418209904381e40c2041,57,0x27d0ec027703ae16570bf6308ca760709264e4aa09d7148828f644c0a1b152d0e4a4c74c80992833682e4477a94c612d23570d6294ac293a33f47c3855e27584494009000f2f50500466814ba1f2e333ccfc99e333dc6790d1599e601320864d531aad128624306688cc8⟩,
⟨6068,0xdebec8b58fa9bd3608c043a10007883401820bc058028010007902c013007c03b018808003a014,13,0xa5215b041442ba8eba1fe05a906f098eb357a6ab4cdd0be3⟩,
⟨6068,0xdd5eb1f537a6c118087438010007883401820bc054028013209104001e40b004c020808003a014,19,0x5c088510ad8170e24e84b997b4145c1e7061193ae2758655c5c699ba359c250c4860739⟩,
⟨6068,0x3757ac7d4de9b046021d0e006602000f106803041500a004c824410e079030816008201d,24,0xb1426348258ad80158277084d90e5080a5a24bbe143f2f6806340948732224a250c0d4890c001e3320c939ace⟩,
⟨4893,0x358fa6c078838418209904381e40c2041,58,0x1260e901bc239a035c9abd1dea1d7049d14f50e12471456c141125504eb88aa9157286c54b439297b4171a66e8c969ace263a3320a56149d19fa4eb000791252f5050046680ed91f2e679ccf919e233f2678ccf719e43456679804c8d5b043252e86679aa6355a250c4860cd1⟩,
⟨6068,0xc884001fa0f207883841ac0d406803341780b0,6,0xb60182b2eda678cd3d19e6⟩,
⟨6863,0x3757a6c0c883c81e20e10668304178099043818408201d,33,0x7370eb82f8c2b68a2e0e8e1e9084d97b418464eb8a4e93ac2f50500466814c02984333cd1599e6128624306689aa5354c6ab4c939ace0e721cc8094800f⟩,
⟨6864,0x358fa6c0788384182099043818408201d,41,0x56d0eb826343a391c50158277084d92a8080a5a24bbe143f359e37840c681290e641ce4a56149d001e449466819ee33c802646ad82192974333cd569abd31d641b0c939ace20d64c74a581aba⟩,
⟨153,0x1ac7d3603c41c20c104c821c0c2041,53,0x5b70f061d809b0075c239845102fd8c232a1853b038492a8275c51eca1b152d0e4a6b40c969ace358041ac82a106c263a6a98d5694ac293a52c0d4f0cfd224a5ea0a008cd029843e60d5d1a4633c467e4cf199ee33c868accf300991ab60864a5d0ccf⟩,
⟨153,0xd6383c41c20c104c821c0c2041,22,0x1261ace1d206b146f10e80357a4554d5c02101a8e356404c8219275833400078ed929745300a610ccf⟩,
⟨528,0x197611603c41a00cd06082fc1780a004f8264122087,2,0x39b9555⟩,
⟨537,0x65d84581cc0e204701e20dc06a034019a0c805e02c015c0a0044013007602000f8074028010,8,0x2b7c3740266967b089859501fe0be3⟩,
⟨1847,0x100068024810407c03c01800a4040005,5,0x1954327a1e700e10943⟩,
⟨537,0xc884701e20e106082f013208703c818408201d,55,0x2b6059119b8277c1d04cb282190ada060c5170737030a1d701080c23275c68acd209a2e33cc678ca4e855e27584494bd4140119a053007cb9aa5354c6ab44a987320b1804a466409431db21ce46f1804f0700356ca5d0ccf011a06a44861ab3356e33440078099⟩,
⟨1839,0x3200f1070830413208703c818408201d,40,0x15940220d0e01c2255c29ac8a391440e5e4ca886e10da252e44dca56149d19fa4eb089297a8280233404a18cc812a61cc86f1804f0700356ca5d0ccf011a06a44861ab3356e33440078099⟩,
⟨2762,0x6c881e20e106082f013208703c818408201d,33,0xad806b629485c2905106ae66d85b2992532460864a4e9aad070002344a98d5b297416300948cc8128606a44861ab3356e0264668800f1db2333c39c872f⟩,
⟨4893,0x358c21d0cc03e01e20c105e82a0140099048821c0f206102c012408201d,46,0x84d192d0e8e35d82db87e302680744368077b1ac828b871287372d345a783b813580eb82b608e511c50bf6450487292a82d1233e8bbe143f29584eb08929aad12a61cc82c601291990250c0d4890c35666adc0078739⟩,
⟨537,0x6441e20e106082f013208703c818408201d,5,0x1ace358a649c5650219⟩,
⟨537,0xf1070830413208703c818408201d,16,0x4324c74cf719e433c41cbca4e94b019a0334476c8d5b356e0264a5d0ccf⟩,
⟨537,0x78838418209904381e40c2041,32,0x170a0d6ccdc196500ce378c56c115522ae1c9410c8953199033f49d60cd02f503b64d531aad12860e004861ab319a2356cd5b80992974333c046800f⟩,
⟨1839,0x1ba908e03f01c2068030812407803b010007c03a005,6,0x84d19670e8e060c2b68129⟩,
⟨2762,0x6ea41f8068030812408203e01800a403a005,7,0x426866499400e6e070839c8732⟩,
⟨4893,0x6ea83220f10708304178099043818408201d,61,0xbdd0d7842688509921324e5a5c3978a7c0da029ac5170aca15b059784ac84cd2f686b18ae218ef20da41ac2af13ac224a5300a611070043252c039c873233c6308c3ae0210275c68acbd419e61bc6013c1c00d5b2974333c04681a9121833440079aa5354c5004668149d355a6accd5b8099⟩,
⟨528,0x3220f10708304178099043818408201d,46,0x2b68a2e0e8e0cd884c9940324e6b3cd67131d0eb808409d71a2b351e6798cf1949d2f5050046680943354a6a98d569aca20de0864a5807390e6404a46f1804f0700356ca5d0ccf011a06a44861ab3356e33440078099⟩,
⟨154,0x1900788384182099043818408201d,47,0x238c9189591dea0d5cd6314c8208a41b48359ace01341dec3ae0a6b22801240995044c1c4a436894b913722ce5274a5813ac224a50046680ed9355a08646f1804f0700356ca5d0ccf011a06a44861ab3356e33440078099⟩,
⟨1839,0x3753a6c08e03f01c20a8034018409204101f007c03a005,6,0x517072f1594243039c8732⟩,
⟨4893,0xda808c043a100078834019a0ba05801a4092029,5,0xfae2d4825384a78ff0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨154,0x788384182099043818408201d,60,0xb6e64a03681921145c1cbc565131d0ef63894b4d077026b01d708e511c50bf62b608a092a821ca5a2467d175e2ef850fccf7021033ce6790cf1009a1bc6013c39914ac293a4eb089297a828023340d5681a907002430d598cd11ab66adc04c94ba199e02340079070359441bc10c94b0⟩,
⟨153,0x3c41c20c104c821c0c2041,71,0x658cc9500670b6e3fc03bd96c41c4a1d80b4c136018461d70b2a11cc228817ec9d714ec29104aa0a859a7a34565070cf71a46283a1c24cf319e433c667889938de3282245308aa113022aa50d8a96872501340e00d53090c355a356cd599ab701323e607cb94c2298052e876c8ccf28025ea0a56149d353c33f49d60cd1224a3340046800f⟩,
⟨154,0x358e0f807801c80e00610248104052008,12,0x6b866e8ca00d8619906b3880009542034406cd5d0943⟩,
⟨528,0x1a6c12506441c20cd064030417e0bc05d027c138099048821c0c204c,33,0xdce2f745430b3d133a269e4d2826616571f303e5c89c14462aa045608a011c5295852742af13ac224a6a94d531aad27f667f8cf11a2e3482678ccf719e4⟩,
⟨537,0x34d819108e03841820bf05e026410e079030812408201d,38,0x5b199b8359c6594cb38183030a1d701080be3145c1cdc6118cfd19a01d243990dab355a378c04d058e12861ce409480991f0e52c00278380011a06a40078cc812a624306688d86⟩,
⟨537,0x1a6c0c884701c20c105e026410e079030812408201d,37,0x7780e5e1d708ac0ca01f325ea8bd5956d043252b0a4e93ac19a06b2c8119aad1bc602682c709430e7204a404c8f872960013c1c0008d0352003c4a9890c19a23618d1599e6⟩,
⟨2762,0x3645a6c08e83041780a004001e40e40580248104052008,13,0xad806b629485c2905106ae66d85b2992532466ab44a18953⟩,
⟨142,0x69b01c20c105e026410e079030812408201d,43,0x40740471ace0ef6026c3ae044c228012407128730226c4a588b38219159436184a98cc8293a4eb0892901e0e646ab49fd8de3013416384a18739025202647c394b0009e0e0004681a9121833440078cd0⟩,
⟨142,0x34d80e106082f0132087030812408201d,52,0x26a667f81081140238a67883ae0f9821b8060c3e68be3145c28e00e1095532ce6500c96992720626b38c77906d201402386f1809a009e16381c001a912862430d56949d296033f49d60cd1224a3340046902301323e1c3a487390e6404a40078dab⟩,
⟨142,0xe106082f0132087030812408201d,41,0x8ce2ad243c004d10a21dea01d06510cb016402e7404d99ba1b0c2e906640da5359c4000c7590412034406cd5d1ab735660238a56149d29604eb0668800f224a3340d5a9ab8357a407804c8f87⟩,
⟨155,0x358f9d00cc03e01e00e104c822010e0800390184082029,12,0x298c187477a992712bc6b384ba101b0d6a3e7480f0f87⟩,
⟨528,0x1a6c125047015008003e81a00c204101b807c03a005,13,0x88069e28b803a056d08061d1c04687390e6404a44a1890c⟩,
⟨537,0x7f03c00fd07a03841b60d806803041780a0,2,0xabe97aa⟩,
⟨1565,0x24a07e03c010007c03c81c00d006102d00dc052024,9,0xe69164e407443799ba21364268d659023⟩,
⟨528,0x69b03220e106082f013208703c818408201d,56,0xb162c9c5b519b63246084030e82191dea43bcc6795ed28862b603ae17cd1fe050388fe91d925ba52588b313f52974356cd5b809b34c669a0d1b99ee351e6794cf219e329585274a580cfd27584494668008e355a16384a18f870e7206a44860cd1013204a40078cc8⟩,
⟨1997,0x7f01fa0ec070836c1820bb,2,0xbb117aa⟩,
⟨1565,0xd3604701c20c105e026410e079034018408201d,72,0x2ad22b603b4061d0f9a3b844ae18cf1d0657b499f87411d9068ac8c612dd231a100c20099f0145c6a4cd359a3a089831e85f193a3226852e886e11b72fd0356c3ae0de3356e45008a5114412bc34e0398018d29585274a580cfd1f3a4eb08928cd03596408cd5e901e0e640238d531aad0b1c250c7c387390352243066880990252003c6640210⟩,
⟨528,0x69b01c20c105e026410e079034018408201d,57,0xa780d742f54368858b0b042dc87e10fb72f9a1dec96e92e30eb868e88a013a3203e44ec8b313f5297440646ad98ef1c4a6adc5b5101d203666d8c941ace32466484c93861d295852747c3912501321ce43990129011c6ab44a181a9121833440078cc822ce08409d60cd0⟩,
⟨528,0x34d80e106082f013208703c818408201d,30,0xd1d0ccd254a4598a5d19211ab63e84d5b896512d025e07f80210295852749d6112519a002382c709431f0e1ce40d4890c19a20264094800f⟩,
⟨1565,0x6eaf4d81fc0f006441e40e106683241820bc04c821c0c2041,23,0x2d743b8021915b0510c8fe940e33dc43bccf214ac224a250c4860cd127ea1d708ac13ac19a05274a5d1aad⟩,
⟨528,0x1a6c0708304178099043818408201d,50,0xc2887cd1d6a426c2080403267e113086e11340c3a5ef096e9a9334ca68e86f18ccd031a45989fa94ba324e356cd671ab731de41b4800100a042016380d48943121852b0a4e94b0275833448928cd0204602647c387390e6404a4007808e⟩,
⟨142,0x708304178099043818408201d,38,0x89a044c21de027077a8cb01fe04b8ccdd192734746b389d1900031d6410480d101b22cc4fd4a5d1ab71ab26acc108008e29585274a5813ac001e44946681ab8357a407804c8f87⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨288,0x34d80e1060826410e079030812408201d,48,0x24029f0c929921145c1cbc39b87700eb82b608e290e5255067b8cf210dc1bc602680278d8612a60e00a56149d29604eb08928cd0011a6b2c8118732287e5df0baf008e355a16384a18f870e7206a44860cd1013204a40078cc8⟩,
⟨528,0xce808941f00f007082f4140099044021c1000720308120082029,6,0x6ad9ab72974026ca4a19ee⟩,
⟨1565,0x89043a0c105e8264122087,3,0x45a4cec19e4⟩,
⟨288,0x1a6c070830413208703c818408201d,26,0x1080120199052c0d56858e12863e1c39c81a91218334404c8129001e187494511412d124494b3b0749293a4eb00470cd0⟩,
⟨288,0xd360384182099043818408201d,49,0x72f12aa649c6ad9031359c6adcc77906d2000402809007700eb82b608e294ba21ca4aa0a4a19ee0c3a4a282c711410352250cb44890c355a52b0a4e94b0275833448928cd03596408c04c8f870e921ce4094800f287e5df0b3b008e⟩,
⟨142,0x384182099043818408201d,27,0x4fec8b10de1173a02b4cdd0ba419901014d6710002082406cd5b9ab3024002380948732293a52c0668000f357a407804c8f87⟩,
⟨288,0x1ac707c03c00e00610248104052008,3,0x268820901e⟩,
⟨528,0x1f00f006601e40e00610248104052005,25,0x28c06b622dc48c0eba170a016c19e99b8327e64d0cb2996632c2019c6f181201b0c254c1c00012011a250c0d48cc8⟩,
⟨1839,0x674049421d0e006703200e106d034418209d04c824410e061,14,0x3c214f50ea85044ab68f941f2c52b0a4e93ac224a54b4a1b19f2⟩,
⟨2762,0x1ac8d4d853019c0cc030816c08800c,6,0x6d784251be637987118de1⟩,
⟨155,0x1ac7d36038418209904381e40c2041,70,0xa7e141628225f30be217c32f9a56b896e92e31ab62b28041033a2ca828b8993844c17aa452889b129621b41cbc8b394c6345668e0cf29a2e33f265d0ca0192d1dea67c0cf799ed33d86b384af009b12e8410480d94ac293a33f48929abd203c250c0d4952d286c332010811550e4a6a98d56808e275833404860cd10132003c7c394b0⟩,
⟨2909,0x7083241820a804e8264122087,34,0xa7e141628225f30be217c32ca85f34ad7132725ba4b8c86d1134347468c8cf799ed33c8502ca0611b2281250388b313f5297452b0a4e91252a5a50d88aa93ac⟩,
⟨288,0xd3603841820990438184092041,49,0x72f252c67b0cf20bd51dea46c8a04940a281c360076c8a2e00ce07084aa9967328064b48189ace31de41146f1906d20140480108038029585274a580cfd224a0234007902301323e1c4860cd1286c45543929aa6355a02389d60cd0⟩,
⟨155,0x69b01c20c104c821c0c2041,17,0x9b20004104d5b8d5b02402d743929aa6355a52c06680cd1203c02647c3808e⟩,
⟨288,0x369dac8d4d85e02900f207083601700b0050026412208703c8184092041,20,0x1ac808d07118d3522ce3ec48778fc21dea3ae85c28cb01b0c3694007912535746adc6640ba4⟩,
⟨142,0x1c20c104c821c0c2041,87,0x5d80c4a965421364ca899f19f00df22b289580455089845102480c230eb4436889a113b22ce55b47fb915921de43c0765083c04523f08af30ef512b83ed4801895e2f9a34807f8090a199c4b749719aa6352668e839293a322c42d748b313f51ab204805ce99c7337465d0cb3992d17483320d67100031d6410480d101b35746adcd59809b011c6aa8d5a9ab8357a407804c9125001e52b0a4e94b01f0e4eb06680cd1⟩,
⟨153,0x37afac7ce883041500a003c8184092041014808003a005,26,0x51685721f5e28e445b90511f845df075d0b8514700d744508953077e0e000da01a932802e346c319ba174833200468129⟩,
⟨155,0x2000e106082640f2061024810403a005,31,0x1d680c290b717243fa446f08ea1210026410e949d2758334041f8cfd356e6acc8659927359c3348d531aa53548432404714b019a236ac6640ba4⟩,
⟨288,0x1babce8830414008003c8160092041014808003a004,27,0x2b5051c8faf057a228415f032f2ef80e00000109b077e0f8c8288fc2209622202d80eba170a254cc939940171a66e8d670ba4⟩,
⟨155,0x1000708304132079030812408201d,34,0x2b885b00eb42e1485b8b9817243fa446f08ea1210048004d8739293a4eb0668083f19fa649ccdd1ace19a46a98d529aa421920238a580cd11b5633205d20d86⟩,
⟨288,0x6f5f5361fc0f807a01f00f107083041600a804882000f206102480e0052005,23,0x5b00af5982b27c25db06f0977c357a019c1ae88a112a601fc0da1ab73280659cbd414011b562e346c319ba⟩,
⟨288,0xf107083041320790308124082005,38,0x9cc0e54286c54b411a072418ee3fa4d5388ea121004809d60cd0352469a8d3d10c733f0430cd5990cb32ce6b386691aa6354a6a90864808e296033446d58cc81748361804d97a8⟩,
⟨528,0x2000e106c830413207903a8184092041,39,0x1c90a3d9aa72a286144d55177618fe2e607cb94c229804320d4910c733f0430cd5b9ab321962e346c319ba359c2e90664009b209e5df084d904b19a46a98d529aa421920238a580cd1⟩,
⟨995,0x6f5f2ee1980c803c41c20d805f82e01600a8050026412208803c818408203201880a404001c,14,0x2de0a2c12c21d6cd538724286c4dc02fd92aa25604a5c6640c23⟩,
⟨288,0xf107083041320790308124082029,56,0xaf41f78ad41f5e28e445b88a1065e0e741f182100f38308c9d7177c213641447e1104b11102a185ff8eba170a254ca56149d2758334041f8cfd3456431ccf119ec21866500cab8b8d1b0c66e8d670cd2354c6a94d5210c9011c52c06688ba41990026cbd40120⟩,
⟨155,0x78838418209903c8184092041,27,0x321cab49abd2a5a6ae03921ab5354e237847509080240026c664149d29604eb06680cd13456431cd531aa53548432404717a8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨288,0xda769b8250100078834019a0c105e027c1320910430124052005,20,0x1f925b000e9967b15a8553885c13ae275868acd3d10c7354c6a94d5210c935746adcd5990cb⟩,
⟨288,0xf10708304132061024810403a005,47,0x4c082261688080a04803ad0183145a37840e1018d025252749d6083f19fa678886199273280659cd670cd2354c6a94d5210c92f5050046680da7359241a8d5b9ab321966aa84751ab535706af4836009b296002386688739⟩,
⟨528,0x6d3b645a9b116073839814807883841b20bf05d02641220780340184092008,22,0x70f969826f05950644180e1bc2388c6b10d6405943bd482a0f981f2e3b64d5b940107de6ad4d5c1abd⟩,
⟨528,0x1e20e106082f0132080030812408201d,67,0x2cf47d4088d069a29f015e90a215a8555885c075a054c08405f18a2d0f38308c9d714ac293a4eb0668083f19fa68ac86399ec3480430cd2390c4324e64b4ca0194d32ae659cd670cd2354c6a94d5210c92f5036ac6d39ac920d46adcd5990cb35540e004a188ea011c334439c800002400fbcd5a9ab8357a41b004d94b0⟩,
⟨995,0xda76c8b5361ce0a403c41c20d905782641220780340184092008,19,0x387cb4d136c301c37847118d621ac80b2877a90541f303b64d5b940107de6ad4d5c1abd⟩,
⟨871,0x1b21ce885201f007803401840b004d0248104010007,5,0x2c21f500dcc1b38d62⟩,
⟨678,0x1e20e106082f4132061024810406201d,68,0x26ac4d9cab1875a21440a985ed8a2d147052b09d6083f34f4431ccf619ff324e64b4ce399ce1b566aa839c8000024033e884d977c29d20b401f19688348e4310668038011d45ea0d64906a1b4e6adcd5990cb34c0430ccb39ace19a46a98d529aa4219233441f79ab535706af4836009b29605274baf074933ea43180470cfd⟩,
⟨995,0x33a212807c01e00d003801800a4010007,5,0xfa8057c22001a5833a⟩,
⟨288,0x788384182099030812408201d,26,0x10802a6148e0f8c000012032806b386691aa6354a6a908648da707000fbc4a188ea356a6ae0d5e906c013652c00470cd1⟩,
⟨461,0x4001c20c105f82741320780308124082005,50,0xb2b139e277c42dc5f18ed9039a28b403381c2293a33f49d61a92345669e8d4610c733ea4318d5d1ab73280659cd670cd2354c6a94d5210c91b4e0e001f788ea356a6ae06688de1273050d8a968cd033f0430cd5990cb011c6af483614b0⟩,
⟨155,0x3c41c20c104c8184092041,64,0x6262b507d41464191e6148a9f95370bf6504ca0282d01db20d9c00001cd1bc24e609d714362a5a1c900900380354e23a81f79aaa356a6ae0d648da7357a41a8836009b2958527467e9a2b218e67b0cfc1a60218667d48631aba356e6acc8659967359c3348d531aa53548432404714b019a25ea0a008cd0⟩,
⟨288,0xd9104001e20d806082fc1400990488218098048,23,0x5ad4857137026f04ac0c01929825de35646f09ab831d66af49d610c833c467b086199dd21886adcd5990cb⟩,
⟨461,0x1b23d3704001c20d806082f0132079034018408203e014809003a014,34,0x7640b7a0ada42883ad1569216e15c85169aaa293a3e749d60cd03456431cc938b9a0f3820fc67e9957359c3348d531aa53548432404714b019a22e906640739⟩,
⟨528,0x1a6f0788384132048,2,0x6ad14be⟩,
⟨461,0x3c41c20c105e02640f2068030810403a005,29,0x1cd024006a40c68129043a5274d5b9ab32196649cd670cd2354c6a94d5210c9296023a8108009b19a2308c9d71a2b218e0238bd40cd0⟩,
⟨288,0x6c884940f1070830417e09c04c824410c048,26,0x99d13341c125b0c943012030064bbca5d0d59357063acd5e949d27584320d3d10c733c467588619ab73566432cbd41401⟩,
⟨541,0x34da0e106c82640a8048,6,0xd5c0e801ab25308a6014ba⟩,
⟨678,0x6b234dda6dce886401e20d006082fc1740a004c8244098048,11,0x59589951378250c4a609778d591bc26ae09d61ab3⟩,
⟨678,0x3c41c20c105f82640f2068030813008201d,53,0x1828211837883600d590b54132484d86d50aec3bd45ea0cb20e9063b4153149d0abc6a4886399e22186649ca008cd0354e6aa85f18a2d0f38308c41f8cfd32ae1ce410e8b6a199066e8d670cd2354c6a94d5210c92960250c475021019a2026c865808e⟩,
⟨720,0xdebe9b833019007883841b00c906082fc13209103080f003a004,17,0x3f2001616cc2fd844c26e0124095512b0250c4a6097794ac293a4eb0a008c23⟩,
⟨461,0x1e20e106082f0132079034018408201d,76,0x306c6270c5f90ae26e04de08511778260241445ec108c089850145cd86c0081c16cc2d805aa21361b542bb0bd4196463b4d5c0d5905a01cfc153021d039a2da8a56149d2758432cd491a9833c467b086199dd2188649ccdd1401145a1e70611883f32ae6b3866914b0128623a8664073919a26a98d529aa42192084009013ae3456431cbd40749013602386680cfd⟩,
⟨461,0xf1070830417809903c818408201d,35,0x4a98bef8fac25de52e885796c412ca25a07f68ff0039a04809d714b019fa4eb0d159a7a218e68d48619aa6354a6a9086497a8280233404750210013602386688749⟩,
⟨461,0x78838418209903c818408201d,44,0x159e2b508288b4017365784b4f0ff02d905b0c7fb8cbb0e8e412c84d968819f45df0b7481cd199052b09d61a2034f4431ccdd19c7359c3348d531aa535484324a5817a8280233404a188ea0420026c0470cd1⟩,
⟨288,0x3c41c20c104c818408201d,25,0x12aa25de50fc6ac93ae35700480d5e8d4720d807343a494ac293a52c067e8cd0219668ac86399ec21860238bd4009b⟩,
⟨461,0x6eaf4dda6dce889283c019c0cd06602000e106802fc1780b8054028013a09904881e40d00610240104070020,21,0xcb217a43788d5c0a2d1ab21e9084d92ef2a7e4aa8a09821d16d466e8ce39ace273050d86118cc8⟩,
⟨678,0xcc03841920b80500264128091,3,0x4aa897794ba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨155,0x1e20e106082640c2041,42,0x8361abd039a6ae07f68d59054c4eb8a1b152d0e4804804a19aa711d46aa8108009b28025ea0a56149d19a0432c41f8cfd3456431ccf619f834c0430ccfa90c619a46a98d529aa421920238a580cd1⟩,
⟨154,0xd6383e01e00700308124082029,8,0x1340e0082083ef356a6ae0d5e901e⟩,
⟨142,0xe106082640c2041,48,0x8041c9022614360b664a1815312ef27ea356404d095e12e86a9c4751aaa356a6ae06641041357a402880f009b324e6b386691aba354c6adcd529ab333d86788d52083f2196430c864808e19a24eb06680f8729585274a580cfd⟩,
⟨155,0x6c8b4d99d007883401820bf05e02dc1600a8050024411008703c81a00b004902080dc04001d,42,0xb8d070898378c1bb1133099a3a88ae216831aec40d8d611094214265942c78cdf19bc64f8c9d99400e6e0efcb2b8a522df45c08b490b5918462b88046873902521578d529aa6035201fc486000f⟩,
⟨288,0x1a6cce802a013c08003c81d80d0058024810407c0380100074018005,8,0x80e28b85b287370e921ce4094890c⟩,
⟨155,0xd3667401e20e106c83041780a804c824410e079034012408201d,58,0x6df022b0458100400b9922330e64ec1df8a4719bc04803b80ef520a21d70a2911492280451c226143d252e44dc87299e633dc6870d159a29255c4eb804d94c229803b64a56149d238c02349d61401224a2070bd416f4061e01fc39c812915c42b647c1008e19fa06a4007890c⟩,
⟨461,0x1a6c07883841b00c105b8264122087,23,0x5a2cb6416c0267444dc8b399e52cae67bcb7d17022d2469ecd3a92b022c84e90a4e97a8238c4eb0a009125⟩,
⟨155,0x34d99d007883841820bc04c824410e079034012408201d,27,0x5a2cb64164326744628b2b9a7834e45be8b8110da226e459c8f291f0230e026c0e6949d2de83e080470cfd2f504eb0a009125⟩,
⟨461,0xdd4e7404ce0c105f82f01400790340160092041014808003a005,18,0x8508cdf32801cdc1e18a52061e01fc0d48ae2011a1ce40948c2316b22b64b8116f4⟩,
⟨720,0xd63e7401b20c105f82f014009904001e40d00600248104078020,16,0x336c654c595879c1dea29487a30afd15c43b646118b5915b25bd07c10cfd⟩,
⟨787,0xc884001fa0f207883b01c20d606a03401780b0,5,0x16c034f45db4cf319e3⟩,
⟨461,0x1a6ece803c41c20d906082fc1780a804c824410e079034012408201d,57,0x73d1cd03784200845609204ca82260e23252e44dc8b383131dea3d18c759abd325a649cb419ac52142424c8398cdf19bc0b4048281cd0eb85be8b8116922aa6308ca4e8ad90e7204a400793ac2802449440e17a82de83e080470cfd35846ae8d5b9ab301363b64a6014c2⟩,
⟨871,0x8743e019008003e01ee0f1070837c1b60d605f02f01640b00570280122087,7,0x4628b2818682dc0622ca009a7c⟩,
⟨461,0xd3767401e20e106c83041780a804c824410e079034012408201d,51,0x62246758b65324e3db42bb836720a251488a49147287a4a5c86d10e534f26990cf319ee343868a8d159a29255c4eb80e694c229803b64a56149d29602b8856c91c60e7204a400793ac2802449440e17a82de83e080470cfd35746adcd59809b⟩,
⟨1010,0x7883841b00c105b8264122087,24,0x2d165b20b60133a226e459ccf2965033de67b0b7d17022d2469ecd3a92b022c84e90a4e97a8238c4eb0a009125⟩,
⟨155,0x33a00f1070830417e0bc04c824410e079034012408201d,31,0x4628b291a782c9447948c381cd356a6ae0d5e9abb358a41cc16816fa2d24527439c93ac28020fc840e17a82de83e080470cfd35746adcd59809b⟩,
⟨155,0x19d007883841820bc04c824410e079034012408201d,42,0xc6611722eda3200c769abd229250f4d5c129721ca40fcd5a9a7933cc675ccf71a1c039a68a8d159a2834524ab88f813ae013652b0a4e97a8238c1d249d611251db25300a6103f22de83e080470cfd⟩,
⟨461,0x375226706082fc1780a003c81a00b004902080a403a005,19,0x24f066f99b7214264f4ca003c314720c3c03f81a915c4023439c812916b22b64b8116f4⟩,
⟨1839,0x1a6f125036417e09903c81a00c0041,8,0x358a6af48399ab816306ad456c8f82⟩,
⟨2364,0xf1070830417e0bc04c824410e079034012408201d,34,0xb4596c82d804ce8d3c1a72226e459c8f291872cac242839781cd2df45c08b49149d2f50003c9d614011db20fc8b7a0f82011c33f4d611aba356e6accd56809b⟩,
⟨155,0x7883841820bc04c824410e079034012408201d,64,0x6dc005003f81a9121408acd5a90411bc2388cd5c0ca70478608cc448f091eda0d9c82894522292451c226143d252e436889b916721ca69e4d3219e633dc6870d151a2b34524ab88f813ae12786adcd599aad01365308a600ed907e44494a0093ac29585274a580ad92f504718b7a0f82011c33f4094800f⟩,
⟨2364,0xdd4e7401b20c105f82f01500a004c81e40d0060024810405002000e8044018008,25,0x47011780b4c276190d2142291c66f82d0356e26d8d59890512182b6439c96922e045be8397875c2aa65bd07c10cfd⟩,
⟨2968,0xdd483f8100079034016008203e01e00dc060020,8,0x1d742d08cdb10a132a6655c3ce0ae2⟩,
⟨2364,0x6ea73a010007883641820bf05e028013208703c81a00c0049020808003a011,33,0xf0908025e94c9396832142424c66f8cde17305948d480a6823c6479449e01cd2df45c08b490cf618462b64b7a0f8219fa1ce4094837d011a02800078ed9⟩,
⟨3194,0x9280f206803001240820290100074022005,20,0x1b7c08b0200840219bc02e406a9922330e0220c9d80ff0a3e06a45710ad91f04023409480a0⟩,
⟨3277,0x67401e20e106c8304150099048021c100079034012408201d,56,0x1e6a101c7118a2b0a8e60783ce006d1bc23c2437807093592045020083f835766558cb2192232366b38cdc99b7336a66d0cdd0b2b1dea3d18d5e8b1815fa2b8856c97a80e7204a41be808d01403b64d5b9ab3121831e82699aa5354c2078b7a0f820e92003c0470cfd⟩,
⟨3278,0x1bd6d916b1c3c010007c03841b60d906b034014009004081f80c0041,7,0x3db4c459865214233ac9cb9396⟩,
⟨3279,0x6c8b5361e008003e01c20db06c83581a00a004802040fc06002080c004001d00a0044018008,11,0x3db4c1a0f091c46100416d9927321a3338d5b9abd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3279,0x3645a9bcbb07802000f807883841b20a004c824010207e0340180092041018008003a005,18,0xcb1811432123784170981e1cb8333c7a31abd02520df404680a009a63b64a611ab7⟩,
⟨3280,0x1a9bcbb07041e20e106c830413209004081e40d0049020808003a005,37,0x18581eda31fc7848e5c1706100416e19ba324e64348511ace358a333cd321a8f345668a0a4e94b015c42b647c1008e19fa5ea0094837d011a02802698ed929806adc66f8a47⟩,
⟨3281,0x6f584421b607c03c81e20e106b03501820bc05b82c812c09004382040fc041,6,0x8e0976d214233ac9cb9396⟩,
⟨4271,0xd916a6f3a00f107083641820be05e02ec13209004382040fc07c034012408201d,37,0x176321265374a6b870907f0649c6689a2134c26980d328ccf1e8c63aca4e94b02f5047180949397103c1d2405004d3354a6a9800794c029846adc52396e72de83e080470cfd⟩,
⟨4271,0x6a6f3a00f107083641820be05e02ec13209004382040fc07c034012408201d,35,0x47e4bbb16f9343a67b0d4994d929b05378784870908020fe0bb2992721364288d671ac5215e5b9ca4e97a802522078b7a0f82011c33f43a480a009a66a94d53000f⟩,
⟨2364,0x19d007883841b20c105e026410e079034012408201d,52,0x317e5e10c47988d311642887a39ac531e03200d5c0ccf356c40fcd5a9a993526699048296552ca842bcb3796902ada33405238cdf19bc3334d59890c23e024f076c94ac293a52c0bd4139718f4134cd529aa601362078b7a0f820e92003c0470cfd⟩,
⟨3279,0xdd4ec8b3a00c105f82f016e0a004001e40d005802080f006e020,5,0xa521730308c5ac9702⟩,
⟨3280,0xd916b1f3a00c105f82f016e0a805002401000790340124082037010007402800c,20,0xae629f051599210f3810081ff0d821aea35e06679ab535704104d5e8ae20e724e5c6119702⟩,
⟨3280,0x6b1f3a00c105f82f016e0a805002401000790340124082037010007402800c,19,0x28ac5ca879c080413b0cab9927359c6b146680ae21b561ce42699aa5354c308c3ae1553⟩,
⟨3280,0xd63e7f73a00c105f82f016e0a805002400f2068024810406e02000e8050018008,25,0xbc213846ad42381ab805a66af4276190d358a42848398a4719be33403ae16fa2e045a48aa98cfd272e134cd529aa6⟩,
⟨4271,0x3645ac7ce804001b00c105f02f016e0a8050026412008704001e409204101b80c404001d,42,0xb890e6e0ae635d46bc0b653242101c9a6112420a24ac0a1c0a4933dc5028d161a29344e29f05f1956d145628e053614ac19fa2b888e3074902524e5c05004d3354a6a980079ac020826ad4d5c1abd⟩,
⟨4428,0x6ea44ce0fe04001e40d005802080f0060020,7,0x66e88508eba15ee30845cc0ad9⟩,
⟨4436,0x6ea7645ac713383f81000790340124082030010007402800c,14,0x8508af7324e1e7020103fe1b0435d46bc114c15c42b6439c9041⟩,
⟨4601,0x494179040010406e030010007402800c,13,0x6f00e121e701fc040232ac6488c8d99b9336a66d05710739⟩,
⟨4866,0x99c2f008003c81c80d0058024810406002000a0030010005,8,0x1f422cf0ca88eba0f70007c5710ad9⟩,
⟨4976,0x1b22d63e7404ce10006c030417c0bc054028013209004382000f2068024810404001d,31,0x9c0c851901139c1dc0c9219210f3810081ff0d821aea35e098111f9215e410467e96f415c42b64009073902520df404680a009a66a94d53000f⟩,
⟨756,0xce804001c20d806082f0150099048021c100079034012408201d,58,0x24802d426981520d13840717c655b45158a6c0f381bc0c8e87091cc42e546c28b9907f01008cdd1957324e64346ba8d78359c0bd0d629370295852c05710dab238c1ce46681ab7356624304858c7a01400df42699aa5354c023440f07490252003cb7a0ad91f04023867e949d⟩,
⟨5139,0xd646a6f2ec0fe07883841b00c104c82400fc07c024810406002000e8050018008,22,0xbd29a8f29346984d328f6a30563c246de8de108020b6c3de1927321a4284849949d011c5ea09cb84d3⟩,
⟨5310,0x7042000ff07903841b80d805c0280132060,7,0x61607b7143834c85028d159a28⟩,
⟨6863,0x8003fc1fa0f107083701b00bc05d82dc1620ae0560280134060,7,0x5b5c7b5189535266994bb294d6⟩,
⟨6863,0x1ac8cbb04701fe0f207883841b00c105f02f0150099048021c10204902080a004001d,47,0x38708971a461e726980c1c98361ed412407118dbd05a60b6c3de190d19d66b3c482966f2d2055b4a5f0f090e1210041fc14ac293a52c0bd411c62de83e080470cfd02524e581be808d0140134c0079ab31218291cd5a9ab8⟩,
⟨6864,0x6b201fe0fd07903c41c20d806082f016e0a8050021c0c004e02600a003e01d,21,0x72d2ec46a3ca6b19f7120a6984d32966f2d203da87af982b304c36f46f097a835662430d5a9ab8⟩,
⟨5139,0x6c8b3a00f107083601820be05e02a013209004382040fc07c024810405001d,36,0xf786b403ae054805b80b6cc850ceb3248649cd67941331d66af4a4e94b02f5004a49cb081e2de83e080470cfd0e920df404680a009a66a94d53000f356e6acc4860a47⟩,
⟨5139,0x19d007883841820bc054026410e079034012408201d,49,0x16cf2ada5378d161a651ed43c243848e5c08020fe016e1927321a428884d9ace358a504c5238cdf19bc0bd06681ab73566242c48614ac293a2b64bd4012906fa02340500c7a09a66a94d53009b103c5bd07c10749001e023867e893c⟩,
⟨2364,0xce803c41c20c105e026410e079034012408201d,10,0x8ef960a23e2504c49e149d2de83e080470cfd⟩,
⟨5139,0x33a226706c82a013209004001e40d0060024810403a005,30,0x2c08fc2115c3ec4d6481b406866aecc9e9ace336e66d4cdd0b2b1dea06a47a3090a01062bf458c0ae215b21ce40949396356e6accd568ed9⟩,
⟨6863,0xd9167441e20e106c83041780a804c82400f2068024810403a005,43,0x6338bc217852eda6a50d309a60199c3970c47988b038042846759ace039a650048501f3356a3bd4d5c0f4631d66af4a4e94b01b565ea09cb9396356e6accd568ed92980530866f8a4728263e0867e808e⟩,
⟨6863,0x67441e20e106c83041780a804c82400f2068024810403a005,30,0x1000a801f5e2e105be8e901d006ae048501f3038466e8ca01ace358a6b3c52394132984530076c94b02de82b8856c8f82011c33f46d58739⟩,
⟨461,0xdd4ec8b58f9a3133830417e0bc05001e40e4068024810407c03b014808003a005,22,0x2dd03b1214264e82ba05731b0435d46bc075a039a5c08aa996f4011a04a4d551ab535706af453e0ad9⟩,
⟨945,0x3645ac704001e40ec068030016809203c01d80e006e024010007c03a005,14,0x6df00ad034c15e0cc3856d07f866e4cda8b65165636080948a7c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨461,0x1b22d6384001b00c105e02a0140099048021c10007903901a00c004902080c405201d,50,0x85085742e2461303b58ef5076241443ad1450269844b089212b0287050f4cf71a1c281468a4d13956d039a6a942698a7c17c6147c51587fb147029b0a560ae215b24718b7a0f8219fa1d2439c8129272e63acd551ab535706af40d4800f⟩,
⟨461,0x6c8b3a210007c03601820bc054028013209004382000f2068030012408201d,43,0xa082e50d781f422c247e11ac90b1a6aec3930802336e6438ca39ace011064f4c9d993a328007cc0e681a912146ad4d5c1abd0d6a36ac009008d0e7204a40079396356e6accd568b9a15c42b647c10cfd⟩,
⟨1400,0xd91e7441e20e106082fc1780b705802a010007903901a009203801b808003a005,30,0xc130de2263402b4226040231702d9cd5a890a07823f5c7d38fc211102e6c5a10b4021445be8b8116922f5002340949927328066e8d671ac5⟩,
⟨1400,0x1e20e106082f015009904382000f2068024810406201d,54,0xd5a8de212145db084d8050061e3ed87e1104b11106b285cd903520a2514ca28112c073a4ac0a1e9a8f33dc6870a051a283452689cab685780ff629b0a5611c62de81ce40948b9a15c42b647c10cfd33746b38d6281cd359e003c49e009b2f500238a58149d⟩,
⟨6864,0x19d10a0047015008002d810406e030014008003a005,9,0x8bb01582738201078e0f382b8839c8129⟩,
⟨6865,0x6eaf6fb9d107f03e01e40a804001e40b604f01f00dc058028,12,0x13b0304445d8e2f15d02d108511ab735666ab4ce71ace⟩,
⟨6865,0xdd5edf753b9d107883841b00c1054027c13208704001e40b604101f00a003a00d,27,0x44ac9581a0333e269947b5956335a2389079a181e1bc402b0056949d29602b64bd4000f238c63b4d5c15532de83e080470cfd⟩,
⟨6866,0x6f5f53a0fd07883941c20da06c03041780b704f821c0c00490120074018008,14,0xd488dde1e685db0c13181e1a40378800e00502f5004a400798c5⟩,
⟨1017,0xda86c8f53a0fe07883841b00c105e027c13208704001e40d004902080f803a00c,50,0x3800c1307f2423078497772f4a6a3ccf692b0073a6b48c628fb61f84413c4440b9b16882d00851149d29602b88bd411c62de81ce4094800f356e6accd56893c3588649ccdd19ce359c6b14c768ef51cec6ae06ba8afd15b23e080470cfd⟩,
⟨1854,0x353a14c07883841a205b0248074018005,9,0x42504561cf86d78de21c486078c180e5c⟩,
⟨461,0xf107083041780a804c821c100079034012408201d,50,0x89592b0340667c4d328f6b0e7c558c1fc9ad12aa6209c4011ad035946ad873b090a35700f0c0f981f10af065d0cab9940324e35d4d670afd358a6b100e6949d29602b8856c8dab2f504718b7a0f82011c33f40468749359e24f004d800f⟩,
⟨1017,0x1a6ece883fc1fa0f207883841b00cd06082dc140060,10,0xc129a8f2eca6984b688f6a1ebe6098c0f17a8⟩,
⟨1400,0x6c8b3a20f107083601820a804c824010207e024810403a005,31,0x5c056822b1bc20fe48508ceb035264ecca0090a010607ccd5a9ab831d66af4a4e94b02de83e080470cfd1b5604a49cb9396356e6accd568a47⟩,
⟨1854,0x6b241fe0fd07883841b00cd06082f0132041,18,0xb439a8f29345a40d309a6034ca3d7c7b21826303c5274b7a0f82011c33f4bd418ed⟩,
⟨461,0x7883841820bc054026410e079034012408201d,26,0x4a00ad1bc41cf8d5c01f33280649c851109b359c6b142bc0a471030337c66f01cd359e52c06d587390252003c04d893c⟩,
⟨1400,0x1ba907f03d81820bc05b8280100079034016009204101f00f006e020,3,0x28e457e8b98⟩,
⟨155,0x3c41c20c105e026410e079034012408201d,45,0x17a52d066194d62909320e6337c66f0578104e6a40d55165029843b648f191e50e5e5be8b8116922aa62d646118ce123c858288f801cd356e6accd56893c272e026ca4e8ad92de83e080470cfd1b565ea03a48739⟩,
⟨461,0x37560f707883a01c20c105e027013209104381e40b0041,25,0x113726686798ceb9683305668acd14109b27e04eb86530b5920a252b0a4e8ad92de83e080470cfd2f5066e8d6713ac⟩,
⟨461,0x1babd9167401e20e8070836c1820bc04c824410e08003c816008201d,24,0x33fc1d54957077018461e7052901cd224a4eb0a4e8ae215b25ea08e30739103c5bd07c1008e19fa1d24cab9ace⟩,
⟨1839,0x6eaf645a6ece804681e20e8070836c1820bc054026410e08003c816008201d,36,0x33fc689c911156d080e2d645158a5214d81e703780709019a028026981cd1dea52b0a4e8ae215b25ea039c8129001e2078b7a0f82011c33f43a49aa5354c649ccab9ace⟩,
⟨1839,0x19d007883841820bc054026410e08003c812408201d,50,0x5ac8a52215e1e7037807090804033405004d307e43d18397991d1f462e3457e949d15c42b64bd407390252003c7f80da41b0e36406c7081e2de83e080470cfd0e926a94d53192732ae66e8d671abb35923694d5d1ab7356624304a9809b⟩,
⟨2364,0x1bab12503fc1fa0f207883a01c20c104c8244102079,6,0xd1516c620e450049d617a8⟩,
⟨1839,0xce803c41c20c105e02a013208703c812408201d,57,0x4701178101c3ae01aa1e6a3c2400e0d0b1c4636f416982dc05b6034805007bc0106134c49e10a22136291c66f8cde0e5e649cc869ace35766b246d29aba356e3f9cd59890c1b565ea039c8129001e3fc06d209531f6036386c8009b103c5bd07c1008e19fa1d24d529aa6⟩,
⟨2364,0x100079034812408203e01e00e0060020,7,0x2e34cdb0d9f32a665443ce0d87⟩,
⟨1839,0x67401e20e106082f013208703c812408201d,41,0x131326445a0c8b916b82126337c66f093c2b626844b2919d833c869ecb7d17022d24308c90891ed23dc29a0b0511f00e5e2078a4e96f415c42b647c1008e19fa5ea03a487391fe06b1c6d3009b⟩,
⟨155,0x1e20e106082f013208703c812408201d,51,0x209c8b9093c213628e46530afd337441ccd670b4435766b246d29aba33b069ecb81155316b2308c87f1ab723da47b8894960a23e03f9cd598da9355a1cbcd550d871b483fc004d94ac293a52c0b7a0ae215b23e080470cfd1b565ea03a48739⟩,
⟨1839,0x2000c105f02f41600a004c8258122087,7,0x67b830e92a8255c4494a56143f⟩,
⟨4271,0x369dac8d4de7402000e106c030416e08704001e40ec068030016009203b01c008003a011,15,0x15200369964080e1008cdb8b651d741d24094837d011a02800079ab7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨4271,0xdd4ec8b5379d008003f81f80f2070836018208704001e40ec068030012408203b018808003a011,22,0xc908573012435d46bc10af359240d05a016f415c404a4050000f14706af48209ab714f82b647c10cfd⟩,
⟨4271,0x36459d011488743fc1fa0f803f01e40f107083601820be05d02c015e0a8048021c10007903b01a00c004902080c404001d,35,0x642816a19241cb8101cb5f9145092062bc9ad96f82d3c42bc5159ab535706af4bd4074902524e5c1be808d01406acc4860c7a09a66a94d53000f24825bd07c10cfd⟩,
⟨6863,0x6eac1f808003c81d80d0038,5,0xb9b209666e884d9ace⟩,
⟨3277,0xce803c41c20c104c821c100079034012408201d,61,0x1927213410088258d8217364c088fc90af20846b14d67905128a65140d5b924135666880cf799ec2ca46a58d451a781218502c8d9149418f43334a560ae215b204a4b74943f2ef859d8baf11dc10c64e5c1be808d0140134c3978cfa19ea026c8e316f41f04023867e97a8293a6a94d53000f⟩,
⟨3277,0x67401e20e1060826410e08003c812408201d,42,0x734040203102c98cda192121366b386cf9abb20826adcd599ac912182bf46d289531b0e333456c81292ef8477043193960140134c3978cfa19ea026c8e316f41f04023867e97a8293a6a94d53000f⟩,
⟨4271,0x6b202000ff07883841b80d005f02e816e0b005602a014008e043818009c028,12,0x1eda698cc1b135b1c465a789209ab3120a2430d5a9ab8⟩,
⟨3277,0x33a00f1070830413208703c812408201d,49,0x1c212a642bc78484901cb86af406902d305b60b84d629940324e6434849909b19d6291c66f8cde199a02801be84d3354a6a98a58008d001e1ce4bbe16762ebc47704319397272c1cbc67d0cf501364718b7a0f82011c33f4bd4149d⟩,
⟨4271,0x8743c010007b83c41c20d806682f81700b7053028012c060,7,0x5148c3798211ed03dac7b5181e⟩,
⟨4866,0x67444ce10007e03c41c20be05e82e81700ac054028013209004382000f2068030012408201d,38,0x5cd835b336a006800b80ad0456378485781a91214020cd5a9ab8357a6b14d67905128a04904d1019ec2ca46988a0591b22928504c5710ad9238c5bd0094800f2dd250fcd599aad⟩,
⟨5139,0x33a20f805401e40d2049,2,0x6d48da4⟩,
⟨155,0xf1070830413208703c812408201d,32,0x35706af40f99ac53280426c6758a4719bc4c08a098ccd272c1cbc8ee0cfa2ebc59d8bbe0cf5013652b0a4e94b01b565ea000791c62de83e080470cfd⟩,
⟨3212,0x6c8b3a00f1070830417e0a804c821c1000790340124082031,74,0xb6198c430806164a2c0d36282c39b81b5933a266c54dc64607212822521ca7a854604563bd46f099f434f667b4cf60e6823a45024a0707230c5c6adc4828d751af03b64d59851f14a4150035a94ac293a52c08e3152d286c4e5c1be84d322ae1c9404d97a8354a6a98046800f35806ad4d5c1abd19ec2d585ac8ad92aa65a48b8116fa2de83e080470cfd⟩,
⟨3277,0x1ba9d9167404ce0c105f82a014008003e01e40e006802c01240820300100070022005,48,0x1f4421dc4ed104101621170d5b82d3133a17b4d59990a0172667822810a108e02430cdb19b7336a66d0cdd08bc06782e144d48bff110c16b45e28ccf19fa2b8856c952d0e4a6a981be808d356a6ae0d5e8c232e041d70aa996f4⟩,
⟨4866,0xdd4ec8b3a00fd07883841820bf054026410007903401240820300100070022005,24,0x1e9c5044d32948728121c8c76c8ccd2a7e4280a56149d205c5ea0a9694360e4a6a9867b16fa2de83e080470cfd⟩,
⟨3277,0xdd4ec8b3a026706082fc1500a004001e40e006802c01240820300100070022005,8,0x17f833346678ad92de854b43929aa6⟩,
⟨167,0xcd109281c20d806082fc13c09900e004401a005,12,0x29ea1c84053844c2a5a5024a5619f4281c50d8392949d⟩,
⟨6865,0x69b32ec0fe07e0330150090040012408203e01b80c0040005,10,0x3de0de30646064c0d4890c272e0df4269808d⟩,
⟨3212,0x36459d007883841820bf054026410e08003c81a0092041,38,0x3c8995521424268c85990d0f783784d599ad123a43b646669302191820a4b81155319ec308ca56149d15b240b8007939709a6455c392809b2de83e080470cfd2f506a94d531abd⟩,
⟨3277,0x1b22ce803c41c20c105f02a013a09904001e40d004902080c4022005,35,0x378408a181e32c83db4cdb95111d7451eca9d90511e8c3b645249a6433f26adca051a2c345668a0d59956d0a8029b0a56149d2de83e080470cfd2f5054b4a1b1abd⟩,
⟨4866,0x32ec1c108003c41c20d905f02f01700b7050027413209004381e40d006002080c0040008,35,0x3290c4a99b626746424c86932305c2607872e0f6d08985450a88930528f654eca29112c21ca6990d4799f933ae67b8d159a283452689c8e31436272c3b64a6014c2⟩,
⟨6866,0x3f41b60be05e02ec16e0ac0500274128090,2,0x9c016e7⟩,
⟨6618,0x7e83c41c20d906082f816e0b10540274132090,22,0xc1413242a284c1c9bf19fc33b46a4cb2816ce2d9e6b48a0e138929585274a96943629805308b48166f⟩,
⟨6866,0x6ea74d80fc05b82a010007902c01240820370180080010005,6,0x84d104b06480cf00d4890c⟩,
⟨6866,0x6c8b3a00f107083641820a804c821c1000790340124082020,45,0x8ec13bc0f0c5fe1956327a4268cdc99b733742cac77a8f46356e6accd6919da2ada4c08a56149d15b254b4a1b139706fa0234d5a9ab8357a333464604d322ae5bd07c1008e19fa5ea0d528725354c026c0078ed9⟩,
⟨6867,0xe083841ac0d405f02e016e0a004f8264128087,10,0xab01452225644b087299ee33fc68a4d1391c6⟩,
⟨6868,0xdd483f0100079034016009204101800a4010005,6,0x84d104b32800cf00e101a9⟩,
⟨6866,0x36459d007883841b20c1054026410e08003c81a0092041,38,0xd5b9ab31e8c24304761ad433b455b4d69882935a45308a600ed929585274a969436272e0df40469ab535706af46668c8c09a6455cb7a0f82011c33f4bd41aa50e4a6a9804d800f⟩,
⟨6868,0x8843fc10007f83e81e40e106b835017c0b7,2,0xb7e9858⟩,
⟨3212,0x1b22ce803c41c20c1054026410e08003c81a0092041,62,0x3c8995521424268c85990d06c06accd689ad40ee06144414875c261053aca80141d27124c909c093832cde5a407aa96ce2ada6760d4c9a6533da502ca04940a281c1c8c3171ad2199a323035a94ac293a2b648e3152d286c4e5c1be84d322ae1c9404d96f41f04023867e97a8354a6a98046800f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3277,0x1bab11087f01e20e106c030417e09d04c81e40d0041,21,0x15132822521cb41953f16805978b7d170219ec2b64b7a0f82011c33f4bd4152d28125274a561436⟩,
⟨3212,0xce803c41c20c1054026410e08003c81a0092041,48,0x2dfa6160c288b40261054007a7141d27124c90b6713832cde5a40ab68ccd1eaa6760d4c9a9334ca67b4a05940928145038391862e1db22bf4d628c8c22ae50d8a968725354c1ad4a56149d15b25ea08e316f41f04023867e809b⟩,
⟨3277,0xd9167441f00c105f82dc1500a004001e40e4058024810406e005,20,0x127a3f080f9833c147236acd631ac135746adcd599aad035201fc4851ab535706af467d0b59⟩,
⟨6233,0x1a6ecbb83c41c20da06c030417e0ad04c821c08201c,44,0x2d165ae8b6518c131886164a0c953726744cd8a08860329ea67b4cfa1a7b34ea502c8d91409281c521ca4194360e481ad4a56149d29605ea0d539aaa19f433d85ab0ad92aa65a48b8116fa2de83e080470cfd⟩,
⟨6233,0x1b2207883841820bf054026410e08003c81a0092041,53,0x1487104e42683da104b17362d08cdb9953214264f4c9e19400a3e0e9426998591dea0fc86c10ed9199a5958b7d17022d24554c67b0cfa18465274b7a17a8011a003c04d9036356e6accd568b9a15c42b647c1008e19fa52c0d55090a356a6ae0d5e8c8c⟩,
⟨6865,0xd9167441e20e106082f8178099048821c1000790340124082029,37,0xfa103a6007cc9e844c0b6666dccda113721ca2caccf319ee1dea68acd148f461db24eb81f9112527585274b7a17a817342b8856c8f82011c33f4a581ab735666ab403f800f⟩,
⟨6866,0x1b22ce883e01b20c105e02a014009904001e40e00680300124082005,48,0x214209bcb8d08b81f423f2451c8a3835920cc402d81d303e640d0cb2193d3346656cce41ace336e66d0cdd0b2b1dea3d1876c96f41b5600480469aba206c2e685710ad91f0433f4c759ab735666ab40d4807f12146ad4d5c1abd⟩,
⟨6869,0x1ac8d4d87042000f1070836017c0b805b828013209004381a00c004902080dc05201c,28,0x1bc202e4857993b28a00e9489604d325601c90a1e85b334c867b8d0e1482281468acd149a27238c0234d539aaa356a6ae00d4800f⟩,
⟨6870,0x69bb3a397613384a412008003e01e40e4070034016409204101800a4040005,27,0x267443c822d13523e843da079c0b9402142f307bc15c42b6404681a9327e651cc9d199e3276642cc9f1953327866dcc9e84d3⟩,
⟨6871,0x6eab69d9d1133882440a17807c03601820be059028013208704001e40d005602080a4042011,31,0x6880905940b20a216cc4a1058d1f84490c7d08fc90b940a0827b080210001ad4a5616f400242e685710ad935746adcd599aad0352003cca3990e⟩,
⟨6871,0x6d3b4dd9d1cbb099c2520f806c030417c0b2050026412008704001e40e00680248104060029,25,0xbfc0f386b580429ad709a602340078b9a15c464e8c9d9ace3280654cc9e0d7816122b64cdb993d35746adcd599aad⟩,
⟨6865,0x1b2207883841820bc054026410e08003c81a0092041,66,0x7d08dfd16762fb48258bfc1bc242687aa938934ca5038a4194360e486b5c6c10b09359240d0cdb99c2359c64f4c9d993a32805b9c0f9966f2d205b44536156d35aa6b48d6894ac293a5bd06d5902e2f50003c04d9aba206c2e685710ad91f04023867e94b031d66adcd599aad12143230d539aaa356a6ae0d5e9859⟩,
⟨6233,0xd9103c41c20c1054026410e08003c81a0092041,31,0x1cdc042851f074a134c392072f10c654b467a8c0235a26164d53890a35546ad4d5c1abd293a2b64bd411c62de83e080470cfd011a003c04d8c8c⟩,
⟨6865,0xd91e7442000e106082fc1780a804c82000f20680248104038005,42,0x3c00c110eb4276839289bd290e2ba077a8b67121224281e08fa704143f084440b9b168442885a016fa2e04554c67b0c232de802345cd0ae229603b6457e8ad91f04023867e994033746738d671ac5⟩,
⟨6866,0x36479d113387042000f1070836017c0b8054028013209004382000f2068030012407001c,36,0x176134c6f10724356a6a9c485020a061e3f084440bff173642bc828945022580e74958143d0b666990cf71a1c29045028d159a29344e2b6400791c62de866e8d671ac5⟩,
⟨6871,0xdd5edf758fa9dcbb03f41e20e106082f013209004001e40d00590248104060020,21,0x7b417362bdc5a210a20e7c37883de14b015c42b647c1008e19fa3b64c86995733746b38c769ab8⟩,
⟨6872,0x6d43647ac7d4e87f02000fe07e83e01c20bc04001e40d004901c00dc022005,15,0x5db06f10fb601763f084440b9b168816acd6219ba359c6b14c769ab8⟩,
⟨6873,0x7e83c41c20c105e02a013e09904a021c1000790340124082011,50,0xb6c17822df2558cbb28f6335b067b4d4b1a9034c446c8a071ab735666ab467a18ed357007cca580dab35946ad848503c314d855b4d6903f22de83b6457e8ae2293a52b0d68809b2f5002340078ad91f04023867e9940359c6b14c2c8c8c⟩,
⟨6874,0x23106f036017c0a004f826412c087,4,0x22564ac0d0199f1⟩,
⟨550,0x1fa0f107083041780a804e026410e08003c81a0092041,59,0x5e08b7c97652db06b607ae1a9935266b68aaf0e8028706b644139ad7238c6adcd599aad358835d467a18ed357007cca581aca356c24281e18a6c011a6500d671ac509a61c90d5382262ada6b48571149d29586b44646009b2f5036ac00783f21db22bf4c2c8ad92de83e080470cfd⟩,
⟨5848,0xd91e9bc1f80f806c030416e0b2050026410e08003c81a0082037,21,0x1a20281647042d98fca024a2a0059e0ae117f86b3c84d8b4129582b8800791c6359c6b14d651ab6⟩,
⟨550,0x7883841820bc054026410e08003c81a0092041,37,0x140e271250d811316d812145b9c1e18cf42cde5a40536156d35a46b44a56149d29602b886d597a8011a003c04d8c8c32806b38d6283f21db22bf4c2c8ad92de83e080470cfd⟩,
⟨550,0x3c41c20c1054026410e08003c81a0092041,27,0x482c920905134405948d67940b292833e8baf16762ef850fcb7482261db22bf4d62985929585274b7a0ae215b23e080470cfd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨550,0x1e20e1060826410e08003c81a0092041,51,0x4628a0084d3022865906f099b72d4a2cacb228ef5163e43b8d5b9ab30e486ab4d539abd354c6aa857e872516303b6490610eb256069e0cf2165023cc477c8f296fa2d244790894960a23e00898a4e8ad92f50003c8e316f41f04023867e809b⟩,
⟨3212,0x6df7645ac7ce805e02800f8079030417e0bc05b828012008003c8160082037,9,0xbff171c27785a20a392e04554c5ac8ae2⟩,
⟨5848,0x6b235379d00e084402000f1070836c1ac0d405f02f01700b705002741320900438180082008,22,0x2390e2305a860c072e0f6d08985444982947b10521d70d3219f935a668acd14143609a66a94d53153b⟩,
⟨1927,0xdd5ec8b591a6ece804401e40f107083641820be05402741320870400104050008,23,0x20a43c388ec33b455b4b6c0f4629845300a56149d15b26adcd59890c2a5a50d88ab96f41f04023867e97a8⟩,
⟨2284,0x1e20e106082a013208704001e4092041,48,0x6c029b07aa956d34ca5208391878719186aecc8399b432a26b246cf8da501064104d5d11572a5a6adc3928fe735666a98486141329585274a5816f41b565ea0007809b1b48254c57e8d8715b23e080470cfd1f6036386c80226⟩,
⟨550,0xf1070830413208704001e4092041,63,0x134c05d91721110426c5c70ca6359c2d10d5d99b43592367c6d28de120826ae8b529ab71fce6accd569aa60e481c942d990eb23606760cf210fd23be5be8b81121123da44a4b0511f011d86a9c7d80afd355436386c80d871b483fc011314ac293a52c0b7a0ae215b23e080470cfd1b565ea0007809b⟩,
⟨2284,0x1b22ce803c41c20c105f82a013208703c81a0092041,53,0xf6d30684c407a3133523a436f47118de1356e5a0cd59890512180f0c06e87bc32806434a9f90a12126134c9cb91570e4a6a943ae1aa62958527456c97a8011a003c04d8cde19be20605238226356a6ae0d5e8cf62aa65a48b8116fa2de83e080470cfd⟩,
⟨2284,0xd9103c41c20c105f82a013208703c81a0092041,22,0x81b104121426adcca01ab303e66ab4476170229605bd07c1008e19fa36ac0078cdf148e0898d5c1abd⟩,
⟨4866,0x19760e084001e20e105f02f01700b7050027413209004381e40d006002080c0040008,3,0x4c08a051436⟩,
⟨6233,0x6c881e20e106c830417c0b1054027413209003f01f00f2068024810406000a,29,0x14d833f053c8bb214881e8c6adcb739ab3120a24301e1994021343280ced0ed915b25bd07c1008e19fa6ad4d5c1abd2a5a4e5cb48166f⟩,
⟨6233,0xd9166881e20e106082a013208703c81a0092041,55,0x6b50c2613082646424c7aa9500283a4e049c4965233b067b4cf61a9934ca4e0ca059409281c18b839198592cde5a40ab6930201064e5c8ab94362a5a1c94d5286b529585274bd411c62de83e080470cfd011a003c04d8cde19be20605238226356a6ae0d5e88ec⟩,
⟨6865,0xd916b1c1fe0fd07883841820be04c824410e041,19,0x3db4d32185830ca68acd1414c01e564eb81f91401293a5bd07c1008e19fa5ea0c75977c⟩,
⟨6866,0x37adb22d6385202000f807883841b20be05e028013209004081f80d00600248104014008,26,0xc6717842f0a5db4d4a1a6134c0333872e02ca311e622c77a8f462984530076c98eb19d66ae8850903620826b24d5d9ace⟩,
⟨2284,0x6c881e20e106082a013208703c81a0092041,55,0x5038a1b13890e4859bcb4807bc2ada3784d6a83f935a46b44bbe10a119d663ac81b10413574642ccb29ab7327c650003f9ab303e62428d569aa630b223b0a56149d29602b64b7a0f82011c33f46d597a8011a003c04d8cdf1030291c1131aa735546ad4d5c1abd⟩,
⟨2284,0x36440f1070830413208703c81a0092041,36,0x2d065e94c44909321dc40d88209ab735666ab4d53072521d66a40b2811df23c64794b7d17022d244790894960a23e023b0a4e96f41f04023867e97a80136337866f8226⟩,
⟨4866,0x33440f1070830413208703c81a0092041,33,0x140e27126768b3796902ada4c081be84d322ae50d83929aa529580234007809b1030291c8f810732de83e080470cfd293a5ea0bbe109b358a23b066f0226⟩,
⟨6233,0x6eaf5920f1070830413209104382040f2041,19,0x3db4d32188b311268ac7a3907207e45004a4e96f41f04023867e97a82144337c84d8cde⟩,
⟨6865,0x37afac9d3789281c20d905b82640f206801e00e006e005,11,0x8007d78a8016fa2e107480e802984530076c99ba⟩,
⟨2284,0xf1070830413208703c81a0092041,53,0x132426126760ab69409281c5208a9f94360e481ef06f1073e35a26164d5c01f312146a989811aa703e20f0cbbe11f03280643484d90a220e66b38d6288ec29585274a5816f415c42b647c1008e19fa36acbd4008d001e026c66f0cdf10302ff45238226⟩,
⟨4866,0x1b22d646a6f3a011007e83c41c20d906082f815009d04c821c082008,16,0x2ada5b60ced0f4629845300a56149d356e54b48ab96f41f04023867e97a8⟩,
⟨6233,0x19a207f83f41e40e106c03401700a004e821c0c0018,2,0x7b6062e⟩,
⟨155,0xf1070830415009904381e4092041,49,0x1a2a2d8c55b4ced1859303c37843de190d213642888399ace35766b246d29aba22ae54b4d5b8725354a3f9cd599aa61218504c35a94ac293a52c0b7a0f82011c33f46d597a80136337866f8818148e08987f809531f6036386c808ec⟩,
⟨155,0x78838418209904381e4092041,37,0x13142d0656c499111722d7043acb28109333b06790d3d91df2df45c08b490cfa23da47b88f211292c1447c004d9ac71b4c3fc04760cdf19bc0898a4e96f41f04023867e97a8⟩,
⟨550,0x19d007883841820bf054026412208704001a0092041,32,0x35746adc8359ab3359c2430cab87370f3828e439c8ed90e4a20701f91157293a2b88bd4000f20d8026ca580c2319f42d6456c96f41f04023867e9aa6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2284,0x6a6f3a00f107083641820bf056826412008704001a0092041,47,0x4c407b6933530681c946de8e2330ca5a0c39c8de101ba1e5c4ef011414723d18a610ed9293a5ea00079abd20d833e85ac8ad92e041d702699aa5354c20a4aa996f41f04023867e990d32ae659cd67106b272c52c004d9ab7⟩,
⟨6865,0xdebe9b8150090040010407c037010007c03a011,6,0x515879c09d81ce45711957⟩,
⟨550,0xce803c41c20c105f82a013208704001a0092041,71,0x4178c190f681ed63a48c180e681c4634bc2390a7514f80dac16a0a2b0a8c04503de022b33e83784a04940e34ca4748a1b07230e4a6b4405408ec356e6acc482890c074a659cca0190d359c41ac41484d301064e5811314ac293a2b64bd4008d001e6ad4d5c1abd20d8026ca580c2319f433d8b4916fa0eb8554cb7a0f82011c33f4d529aa6⟩,
⟨2284,0x1a6ccbb03f41f00f106802f01740b005702a0140091044021c0f006802480e0060014,20,0x2e08ac2260de322661334ae21aba20d66b38c9d9940067401fc0d496831218595c007855e⟩,
⟨2284,0xcbb04001fa0f807883841b20bc05d02c015c0a8050026412208703c01a00c004902080f806e030010007c03a014,39,0x1cf47340de108021158248132a0898388c94b913722ce0c4cb41890507866500c969927359c3bd48358f4631d66ae8d5b9ab311d82b88046800f356a6ae0d5e906c28024494a6014c2⟩,
⟨1229,0xce803c41c20c105f82a013209104381a0092041,49,0x17015a08acc9d8de3067401fc0d484cd1218595cd599ab72b886ae8835879711d81c942d903f222ae4494a00855e293a52c05710ad92f50003c04d8c2319f433d8b4917022df41d70aa996f41f04023867e9aa5354c20605238226⟩,
⟨2284,0x1bd7d3702a006e03001600a004001f00e8044010005,6,0x23808bc05a613b0050190d⟩,
⟨550,0x67401e20e106082fc15009904381a0092041,58,0x7b6983426203d1899a91d20e4a23b00880dbd1c463784d5b9683136c6acc482890c074a03743de1940324e64343cb9ace20d6134c0419396099a291c40c0226354a1d70d5314ac293a2b64bd4008d001e6ad4d5c1abd20d8026ca580cf62aa65a48b8116fa2de83e080470cfd⟩,
⟨550,0x1e20e106082fc15009904381a0092041,58,0x37b8c130d703a7c734076b0eb46a9426983f210e23b6445708b8147228b452387fb146c016c0f983a5339c6500c9690a2359c41acd5d1ab700fe06a4d59890a355a0898b81155316b233e8611949d2de82b8856c8f82011c33f46d5808d001e6aa8d5a9ab8357a41b004d94b0⟩,
⟨1229,0x67401e20e106082f8150099048821c092041,71,0x2d881159ab31f96378cd5b98cc358c6ae88c5106d20d64a7ca6c196332786b38c1195103114648cc938f6d0aee0d9ca291149228e50f494b90da255069e4d3219e633ae67b8d151a2b345068a4094873934384eb8a6114c01db21c94957072f10380fc88ab912528024eb0a56149d29602b8856c97a8001e4718b7a0f82011c33f404d9aa6⟩,
⟨2677,0x6f5f4dc0a80480200082037010007c03a011,2,0xd688770⟩,
⟨6865,0x1ac8d4d84001c20dc06082dc13e0870300144092011,4,0x1c463cd42a38e5c⟩,
⟨6871,0xce803c41c20c1054027013208704001a0092041,66,0xab69494344e68009a6134917c6124076c8a2b05a80b2802a02e135a21d7053a8f090e12100806900cd014004a439c88280e4a52b0a4e8ae22f504718b7a1ab201066ad4d5c1abd321a649ccab9967359241a8d5b9ab312180e94ca01ace20d64e5826984cd044c6a94d530ad91f04023867e808d001e41b004d94b0⟩,
⟨6871,0x67401e20e106082a013208704001a0092041,44,0x6c029b07aa956d34ca50283918787286c54b43a49ad729585274b7a17a801066ad4d5c1abd321a63acd5b9ab312180e94ca01ace20d64e5826984cd044c6a94d530ad91f04023867e808d001e41b004d94b0⟩,
⟨6872,0xdebeb233a00f107083701820b7054024010e081030012407803701800a004001d,32,0x331436f8cd0822c1b803c1001a801c083006a8476075c35a20b8420100d2014004a481717a801066ad4d5c000f09a6649cd59890c0f786434d529aa6⟩,
⟨6873,0xdd5ec8b3a00f107083701b20d006082f815009d04c824010e04101800a0040008,32,0x291067f44829a652cde5a407b6956d31165b603cb8f4626045308a6014ac293a2b64b7a0f82011c33f4bd41ab535706af4c869ace356e6acc486152d⟩,
⟨6871,0x33a00f1070830415009904381a0092041,45,0x1a651ed4520cd6c872535b060780880de10f78291c5fe881835ae6acc48603a53280649cc869ace20d6134c0419396099a6a94d5314ac293a2b64b7a0f82011c33f4bd4008d001e6ad4d5c1abd20d8026ca580226⟩,
⟨6875,0x6c881e20e7070830417c099048821c082031,19,0x5b10d3c98ce319868a851c93ae1db21cbc1f91401293a5ea08e316f41f04023867e8a6c⟩,
⟨6876,0x6eaf591a9b078839c1c20d4068030416006502480f00700320120074010005,16,0x2d803730c15977c304c113084d8de10038049402801291b565ea0d67022d⟩,
⟨6877,0x1e20e106c830415009904381a0092041,62,0xd321a2b1eda55b4a9d952d0e486b70c1a0e231cb80db81b80f4629803b64a56149d2f506a9cd5501a932ce29b051b08ae00b601fc571022d1f50134cd6d8fc903a66b2483481f31b5608981d29940359c41acd5d1ab735666ab44851ad7356a6ae0d5e906c013652c056c8f82011c33f4046800f⟩,
⟨6876,0x1a9b078839c1c20d806082c0132087032812408203c019009003a008,27,0x52547b51adc304c607884d8de1024a0140094949d15c42b647c1008e19fa36acbd4000f357a41b0d67106b35746adca58009b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨550,0xf1070830415009904381a0092041,51,0x54b4ab6872435aa6b70d6e84d335b622b87e48fa8146c29b002d81d303e60e94ca01ace20d66ae8d5b9ac900fe06a4d59906912146ab4d6b822629585274b7a0ae215b23e080470cfd1b565ea0046800f354e6aa8d5a9ab8357a41b004d94b0⟩,
⟨6869,0x10007f03c41c20b705802b41520a004c824410e07802080dc060020,15,0x47883cb98e92674401cb2291372314500481711e633c869e0d4811e5⟩,
⟨6869,0x19d007883841820a904c821c0f0041,47,0x3c24bd284012d06649c3cb9ace014041ac269939635aa1c94d52881e354c003cb8111e32ca05a48b7d11e43520479487585b3236028e476c92b023be58288e3112920d852c067d0b5923e05274bd40ad92de83e080470cfd⟩,
⟨6871,0x7c032010007883a01c20b00568280122087,2,0x8c51401⟩,
⟨6869,0x7883841820a904c821c0f0041,54,0xb4193140f2e4c884139ad72d4a418cb229ab731e46acc8349aad35aa28e476c920c2b6243ac9581a7833b06790b2811e623be478c8f296fa2e045a48aa98b5919f44790894960a23e052b0a4e8ad92f504718b7a0f82011c33f4d551ab535706af483614b0⟩,
⟨2393,0x37540f805401e00d2049,8,0x12186acc4ac9ab7358c6ae8836906b⟩,
⟨6875,0x34d826709404781740ae05401a409204101f00c004001f00e8050020005,17,0x6d004f826342f6990306620cb8187007f035226d8486165715c42b640090739⟩,
⟨920,0xf1070830417e099048821c092041,81,0x9d808d21df01cc83980920388c00e129722ce22f022603130b144c60b4189b61f7808b444389051f6a2560b5e1ac930ca614883518eb35746adcd599adb0f2e28e4a6114c01db21c942d9081c07e4455c89294010abc527457117a8001e3fc0d53192d328065e8d670c2319f433d85ac8ad92d245be83ae15531b526ad4d5c1abd20d842884ac822635aa026ca5817022de83e080470cfd⟩,
⟨6872,0x1bd7d6467401e20e106082a01200870348180092041018008003e01d,24,0x3520070d6c0d0b1e120b6006900a014ea04a439c8ad92de83e0867e990d324e020cd5a9ab8001e134cd529aa6⟩,
⟨6875,0xd90e9b02000fd07c03c41c20ba05802b815009d03c01a4098049,10,0xa95981e1bc641a8d6489581218595c8360ff0⟩,
⟨6875,0x3f81f00f107083041740b005702a012008703c01a40c004902080c004001f,34,0xb2a952b2d6a63ac6de8e231bc26adcd599adb0e4a6b6006e803c0f2e2b647c10cfd2f503fc0c869ace12b24e58041800f09a66a94d530da9356a6ae0d5e906c⟩,
⟨167,0x7883841820bf04c821c092041,49,0x47631d60b50d5b80a70e4a359c76c9ab314ea28e42a00a4735b620a4269808307301d70b7d17022d24554c5ac8cf619f4527456c96f41f04023867e97a8001e3fc0d529aa61b526ad4d5c1abd20d86434d670959044c6b5404d94b0⟩,
⟨920,0xf10708304132087024810406201d,70,0xb4f186726b64d5ca610905245e5250b3b16e9225855b4d0f12ae344e6804d001a8126984d249a6849005a86b4478487090eb8034806680a014ea1d24a56149d15b25ea08e316f41f04023867e990d324e6b384ac8083001e29b051b07fb148e147cd59854009a66a94d530be3145613340538da9044c6ad4d5c1abd20d852c0d6a809b⟩,
⟨920,0x7883841820990438124082031,35,0x55b4a4107872a5a1c941cc18eb356e6acc28f8540148e29b0a56149d2f506434d6709590106003c26984cd014e6a94d530da9044c6b54d5a9ab8357a41b004d94b0⟩,
⟨6872,0x6f5f5919d007883841820a8048021c0d2060024810406001d,28,0x121806a4d59801c35a2342c3ae0f0905c26b6006900a009dc04a439c96f41f0433f4bd4190d324e020cd5a9ab8001e134cd529aa6⟩,
⟨6867,0x6b1b3a01c108804001e20e106d83581a80be05e02e016e0a004e82641200870300124082030,19,0x60c07b68e252a220374a0888290eb86990cfc9ad3345668a000784d3354a6a98a1b153b⟩,
⟨6867,0x1a6c07883841b20c104c821c092041,69,0xf6d303c6984b700de333f24df80f6948829e45b9c4c6909b2cae2f88ced166f2d2055b4d69953b1dc440f0a6114c029585274b7a17a8321a54b4a1b072535b06a98198906a1dd840c4d648958272c0cd81cc1940359c25645710ad91f04023867e8083099a029c6d48226356a6ae0d5e906c359441bca5801a912186b54007809b⟩,
⟨6867,0xd3603c41c20c104c821c092041,47,0x20a43de14eb1bc64e0c7aa96ce2ada6988a059482281c6b4c8351ac912b02430a56149d2f504718b7a0f8219fa6a94c8693962a5a50d83929ad8073013340539ace12b20238d530da9044c6b54d5a9ab8357a41b004d94b0⟩,
⟨1927,0x7883841b20c104c821c092041,39,0x3784c0f003c35b22060a9d87871e8c6434041800f09a66a943929ad807306b384ac808e354c63ac4ac1ac920d46adcd599ad3272c13340538da9044c6ad4d5c1abd20d852c0d6a809b⟩,
⟨155,0x3c41c20c104c821c092041,38,0x1b00f552ada6988a41140e0f0e6accd6994362a5a1c94d6c039801061334053990d359c2564d530da9044c6b54d5a9ab8357a41b004d800f29585274a5816f41f04023867e97a8⟩,
⟨167,0x6c882000e1068030417e0990488218082031,52,0x2ef24ce8a8e1301268e42b8c19184f2eae510c7b58f681ed4501476c8a3931d66a48d4610c733c46958d3019dd21886adcd5990cb19f433d85ac9702288c2d3456c99ec295852749cf19f82186554cb2916fa2d245bd07c1008e19fa4314cfa90c6⟩,
⟨550,0x26711207c03d010007f03f41f00f106d03401900bc05d02c015a0a8,5,0x15eb2ea05b00b619683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨167,0x1e20e106082fc1500990488124082031,40,0x359e504c1130f6816843b648510afd20d86b140539401293a52c05710ad91b565ea0d351a7a218e69808619aa6354a6a908648cfa19ec5c08b2916fa2d245bd07c1008e19fa431404d8a47⟩,
⟨167,0xf1070830417e0a804c8124082031,23,0x2bf48360a391db24ac085500a7148e5274a580dab33a467b0861809b19f42d345ac8ad92de83e080470cfd⟩,
⟨550,0x6c881fc0f80540278138086024810406e030,24,0x19be41ac8509ace13c665001a703c3070023a81f79aaa356a6ae06d39abd15c46a908649ac235746adcd5990cb⟩,
⟨550,0x24a07f03e017e0b70540278138086024810406e030,10,0x4f189e732ae41ccd67106c358a0898d5210c9⟩,
⟨167,0x7883841820bf0540264092041,29,0x10aa25504e78a1b0226014e5948b7d17022d24554c5a694ac293a52c056c96f41f04023867e8dab218a6748cf619f8218667d4863009b⟩,
⟨550,0x10481f40f203801900a403a005,2,0xc481a9⟩,
⟨920,0x358e1f008003f01e20d005802000f206802c012408203701900a403a00a,25,0xffc11205afc59e02c21f6a3ec41a682bd00000898c9e9ac9336e66d4cda1abb19484268d67035d15c46b08d5d0380⟩,
⟨920,0x1b2207e03c41c20c104c8250122079034012408203b01880a404001d,50,0x5e90de13382426879f05b60b783d082fd875a0daa501485b8d821db20e60a56149d2de85ea08631a7a218e67b0d3010c3354a6a908649ac235744eb0a008a38148e63acd5b9ab32196026cd5503ef356a6ae0d5e8a7c15b23e080470cfd⟩,
⟨1229,0x1bd7ce883e00fa07802480f007003701900a403a005,5,0xfa8024a074c0949940⟩,
⟨920,0x36440f107083041500990488124082031,65,0xb3d21442254b4f0ffc2d7e0b087da8fa8069a0af400004cd3280426cd671ac920d641a81cc072414f80e00d538a2d11d40fbcd551ab53570369cd5e94b015c42b64d3d1aa6354a6a908649aba356e6acc865940110c84eb0b7a0f82011c33f4601143f2ef854b4b29175e2cec4eb805397a83456431c862809b⟩,
⟨920,0xf107083041500990488124082031,42,0xb6215eb2d3c5be07e28b3e15c2504c84d906c358a0e6052394b02de82b8856c8f82011c33f46d59a6a34f46a30d4c1aa6354a6a9086493ac28025df0b29175e2cec4eb805397a83456431c862809b⟩,
⟨1927,0x6c884ce0fc07c02a010c04902080f0060020,29,0x94218426b24825879c357641accdb909a19d66b38c9e9940069c0f0c1c008ea07de6ad4d5c0da7357a2b8856c9ac235746adcd5990cb⟩,
⟨920,0x7883841820a804c8244092041,32,0x18426b3c3ce1957282641c8d67106c358a1e1c1cc177c180421909d713ac29605bd05710ad91f04023867e97a83456431cd531aa53548432404d80a7⟩,
⟨6867,0x34dc0a80480218082031,6,0x269051f354e23a8d5510c9⟩,
⟨6872,0x10007c030417c0a805002641200860300124082031,21,0x106c1b4e369058c1ad3255450fcab68a4714d852b056c8f8219fa68ac86399ec215467488618dab⟩,
⟨1927,0x364426708003e01820be05c02c01500a00430124082030,8,0xf0e5df060108642ada5bd0d1590c7⟩,
⟨2397,0x1bd6d9169b44941780a404001f00f1070836417c0bc05002641200680300124082029,19,0x6b484ae8b9f1db22b8856c8f8207000fbcd5a9ab8357a41acd5d1ac935766b38d5b9ab3⟩,
⟨2397,0xd9103c41c20c10540264092041,58,0x71182eb104e50d8c180e5c0eb43d08a30943825604aa84ae8cf50f0e66dcc859965327a64f8ca004d207860e00d5388ea07de6aa8d5a9ab831d6369cd5e94ac15b25bd07c10cfd218c67b0d529aa421926adcd5990cb215467488618dab35b00e60053809b2f500238a58149d⟩,
⟨6866,0x6eac4ce1c00cc04001820be058028013208803c81a0082030,14,0x3dc0cde1db2426c955177c287e2190ab694ac2de8655ccdd1ace⟩,
⟨167,0x3c41c20c10540264092041,49,0x178531165be4c478c80214436146420ef51e746ae081f9ab519e82e8067a9ad23280504cd67106c358a2574d6c10aa0730029ca4e94b02de82b8856c8f82011c33f46d597a8352468acd4c10c733a467b08619aa6354a6a90864809b⟩,
⟨920,0x7883841820990488200092041,41,0x12b0169a3b64ab68afd2d1041a4c5c18eb31e4633cc6390a725904a5c977140129585274a580ad92de83e080470cfd2f5068ac86399e233d8430cd5b9ab321966a98d529aa42192026cb0500a7⟩,
⟨2397,0x4ce2240d403c41d00c105f82e81700a9,6,0xb2915c62d242d4c56c96f4⟩,
⟨3204,0x1b22d63e5244ce230112070035010007883041700a90500240082031,20,0x2b2c5a20ade156d12ba2f8c29784d2354e6aa8d5a9645357063acd5e96f4354c6a94d52160a⟩,
⟨6866,0x375626711808903f81a80cc04001e20d806082fc1520a004c81e40d0041,17,0x18e92ef25914b41944312ba2d00b2914052df45c08b490b4d19f452b056c96f4⟩,
⟨920,0x3c41c20c104c8124082031,48,0x2c8a63a4acb1694169c59485a014052ebc59d8bbe143f2b7855b4d690d871db22bf48361ac519080e6052394ac293a52c056c96f41f04023867e97a8219243148641a92342868acd4c10c733d8430cd5b9ab32196026cb0500a7⟩,
⟨2397,0x26711206a01e20e806082fc1700a9,3,0x2574b7d16f4⟩,
⟨3204,0x3645ac7ce8899c4602240e006a02000f106082e01520a0,12,0x2b2c5a20ade156d12ba6ad4b229ab831d66af4b7a160a⟩,
⟨2830,0xd91899c4602240fe06a0330100078830417e0a905002640f2041,11,0x3b64d690b0e1fe041cc4ae94ac19fa2b648171ac5⟩,
⟨155,0x1e20e10608264092041,50,0xd678c211fe01e70acb0cde2ca4426cbaf16762ef856f060108642ada2c38cab9ace20d86b1464203982c14029cd531ab7354a6acccf61a2b34286a48d5210cb2190431486190c72192026cbd414ac293a52c0b7a0ae215b23e080470cfd⟩,
⟨167,0xdd483f810007902d80f8076037010007c03a014,5,0x76b168442842ba0a7c⟩,
⟨167,0xd916b1c4ce1fc0fd04001fc0f807802e815a0a804001e40d0059024810407c031010007c03a014,24,0x1f843ed45cd968233742d105a01ace2038406880d8a28014e5d5c77a9ac21b0463acd5d0ae215b26ad4d5c1abd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨167,0x36459d0070830417e0a804c824410e0790340124082031,60,0x2c15cc056822b359616386f18a7c204606a41c010dc145c29944861ab3356e029c09487250eb86a98a580ae2013602340078c2319ec554cb810a360ff6291c8ab8cfc351a6a4c9d2165033d85be8b4919e533de4ac089291c61db235e06ba8a3916b22b64b7a0f82011c33f4a4e8cfa⟩,
⟨167,0x1b22070830417e0a804c824410e0790340124082031,27,0x2ba08511ace1b04406cd5b892d356628b44851aad014e026cd5a9ab8357a5c085238a3916b22b64b7a0f82011c33f4a4e8cfa⟩,
⟨920,0xd916b1c43a0f807b03c01dc0e806702a014c0780340124082031010007c03a005,23,0xdac05880741a4c35941fc0e2332ce649c3681ab3359c28a05329ac920d640288351aba356a6ae0d5e8129⟩,
⟨920,0x1b22ce803841820bf05402641220870340124082031,53,0x1ace00a041b46f1902303520e0086e0a6512186accd5b83980e4a1d70d53008d001e2d4caa996fa0ff6455c67e19ec2bd869aca580dab2d18459ccf299ef256044948e30cf62e045a48d3a93a41db228e45ac8ad92de83e080470cfd19f4527404d80a7⟩,
⟨167,0xd9103841820bf05402641220870340124082031,20,0x20006adc4969ab317342428d568398014e52c05710ad91f04023867e809b356a6ae0d5e8a47⟩,
⟨167,0x6c881c20c105f82a01320910438124082031,40,0xa0378c43f89540e4a43704861ace354c36881cd09591b52361c05399e533de4ac08ab91252960026c00791c6356a6ae0d5e8cf619f85be876c8a3916b22b64b7a0f82011c33f4a4e8cfa⟩,
⟨920,0xd9167401c20c105f82a013208703c8124082031,40,0x1b046adc3b699f435664030a04940e0a8014e0a1b04d30e4a6a9417a075c354c52b004d8c2319f8554c5238ed914f828ac0539ab535706af46c38a3916b22b64b7a0f82011c33f4a4e8cfa⟩,
⟨920,0x6c881c20c105f82a013208703c8124082031,28,0x15d04288d670d8220186adc4969ab312146ab41cc009b2e04291c51c8b5915b25bd07c1008e19fa527467d0a2b014e6ad4d5c1abd⟩,
⟨167,0x36440e106082fc1500990438124082031,15,0x6a94d5304d3121414e0496900a07304e5805394b001366ad4d5c1abd⟩,
⟨720,0x1b22d63e7401f00f006082fc140099048821c0f20600248104060020,40,0xd741e0093f992821421b44226195132ae36088aa02d00f38333c6d08ce0206c4104c759aba15c42b648e30c2319f433d8b8111250eb8554c39c81290e4a6a988ab96f41f0433f467e000f⟩,
⟨720,0xd9167401c20c105f82a013209104381e4092041,32,0x359642848118cdf19ac650039b83c312a62430d599ab705a01ce4392881c354c5274a580ad9013602340078c232e04029c8ab96f41f04023867e8cfc⟩,
⟨720,0x6c881c20c105f82a013209104381e4092041,42,0x7e10b9b1f622d085899ac921422c84d5d903620826ae8cdb99c8359c3358d5b993d327465000e21ab303e636a44851aad05a052c05710ad91b56026c0079ab535706af4b8116f41f04023867e80a7⟩,
⟨920,0x6c841fc0f807801e008203e01e00e0060020,7,0x1e7066c195721446b38835900a⟩,
⟨922,0x33a010007f03841820a804c824410e078024810407c030,33,0x102319b041b48509ace32801cdc1e1895512186acc8189ab731de4114d5d03980e721c9440e1aa615c42b6404d808d001e455cb7a0f82011c33f483814b0⟩,
⟨720,0x36440e106082fc150099048821c092041,24,0x1d306b38d5b8c7c32806acc0f99aad07340b40a580dab0136003cd5c1abd184633f0b8116f41f04023867e80a7⟩,
⟨1847,0xca402000e2068024810406e030014808002200a,2,0x27d03c3⟩,
⟨1901,0x1ac7cfee7401820bf05b82a014009003c81a009204101b8074010005,9,0xcd0014004a467d08292aa6134cd529aa6⟩,
⟨2830,0x3753b4ed90899c1fc08003c81c40d0058024810406002c0100044014008,7,0xbb01eb0bc5336e45305880ad9⟩,
⟨1901,0x1baad916b1f3a00e106082fc15009904381e4092041,60,0x321a1e7ca438de105be3bd48e900a81b043b6458707250eda26d8d5989051216243039b9ac90a946aec80614ac293a2b8856c808d184633e867b0cfc2d245be8053939701066ad4d5c1abd001e33809cb17021052554cb7a0f82011c33f4d5204d3354a6a981680da12082026ca5818eb⟩,
⟨1901,0xd916b1f3a00e106082fc15009904381e4092041,28,0x17361ed03dc0b423374655c8511ace0eda368482098eb29602b8856c8c23014e33809cb009b2e0420a416815532de83e080470cfd⟩,
⟨1901,0x6c8b3a00e106082fc15009904381e4092041,29,0x1ace2018650039b83c312a62430d599ab70eda134cd521aa510526a9856c808d001e554c0538ce0272c0b4004d97022de83e080470cfd⟩,
⟨1901,0x36440e106082fc15009904381e4092041,45,0xfc21f626b245cd8b1316846aec6c119b733904284d671ab7199a64f4c9d194003886acc5cd01f31b522428d56876d19c05274a580ae215b236ac04d800f356a6ae0d5e97022de83e080470cfd014e4e5c9cb02d0⟩,
⟨167,0x1b22070830417e0a804c821c092041,41,0x4fe09a622f06cc9aa513522f144860829354c27781e601f319b066b4cab9940321a4288d67106b20141db49cb02d0014e5c08aa994b015b25bd07c1008e19fa36ac04d808d001e6ad4d5c1abd⟩,
⟨720,0x3645ac7ce809282000c105f02e8160099048821c10007903b01a00c004901e00ec070020,18,0x5703b1080e04a477a8b650eb81c947a30ed922b4455c8b40ad92de83e080079aa6⟩,
⟨945,0x1bd6dd56c8b58f9d0070830417c099048821c0fe0790248104076031,35,0x29606698c1733846720cda99b417362f74825909a2f540b405a10ae215b23e080470cfd14d828e051b07fb148e40d86d09041296063acd631ac13574291480d809b⟩,
⟨720,0x3645ac7ce804001820be05d028013209104381e40d00600248104076031,16,0x1472414476c82d022d01cbc5710ad9238c5bd07c10cfd14d828d83fd8a47⟩,
⟨945,0xdeb6eab645ac7ce803841820be04c824410e0790248104076031,14,0x85083b1206c5eac1680a4520363684820809b296063ac047149d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨720,0x3755b22d63e7401c20c1054026412208703c8124082031,28,0x212229d05740b2133740ec41680a7c148a28a080d949d15b23e080470cfd356a6ae0d5e80a71470291c81b0da12082026ca5818eb⟩,
⟨945,0x6eac2020e106081e40d0037,3,0x2d00bd517ab⟩,
⟨720,0x1b22d63e7401c20c1054026412208703c8124082031,21,0xef516563d1876c9168076266e8d6702d01b424104c7594b015b25bd07c1008e19fa026c0538a47⟩,
⟨288,0x69b33a010006082f8150099048821c0f20760300124082031,34,0x261836e06e065f8cb200ad016266dc0900eba0e4a3b648ad115722d05bd05710ad91f0433f45360a380ff6291cd53055e14ca254c1c0090c011a003c5f18a2e⟩,
⟨1901,0x6f5b4d99d0070830417c0a804c824410e07f03c8124082031,33,0x9be1c62074c6098c17327a668cce419b733682e6c825909a17b85ea80900b4215c42b647c1008e19fa003c51c0a47145c254c48c090c3596408c532809b⟩,
⟨288,0xd9169b33a010006082f81500a004c824410e0790300124082031,11,0x28e48288ed9024045a039791c62de83e0867e8a6c⟩,
⟨1901,0x6f5b4d99d007f03841820be054026412208703c8124082031,6,0x850876d3596408c532809b⟩,
⟨288,0xd9167401c20c1054026412208703c8124082031,27,0x406480f8fae07623ecc0e981db32801db4bd581202044254c532890c35666adc168149d15b23e080470cfd0136003c0538a47⟩,
⟨288,0x6c8b3a00e106082a013208703c8124082031,42,0xa43977c0e4a426c0490ae71dea02a06c10d78173a2c8080d0a3c3374649cd5b9ace356640302a0053817c6134c515939602406a94d5316f415c42b647c1008e19fa026c0079ab535706af45360a47⟩,
⟨288,0x36440e106082a013208703c8124082031,24,0x1f62074c0ed9940359c4068d5d101b356e24b4d59890a355a048056c8f82011c33f404d800f356a6ae0d5e8a47⟩,
⟨720,0x33a024a0a404702000c105f02e816e0b005002641220870340124076020,20,0x1cb844d8059044c33cc0ff00949a2b0eb81c9476c956d22b4455c8b4072f2958003c8e31aa6⟩,
⟨1901,0x6c8b58f9d007083041500990438124082031,49,0x6f6167a3f443600fb117ba091c84d90a22f545eac16819ce32ce649c2698a7c359c291429c0a2835923684835900a20d44104c759aba293a52c056c96f41f04023867e809b001e6ad4d5c1abd014e29b051c07fb148e0480d529aa6⟩,
⟨720,0x36459d007083041500990438124082031,49,0x13fb1bc616c8128812521365ea87d982d003a6255480f99673280649c8189ace31de41148368a7c17c6402881184d3145c2994486054035666adc3b69aa5354c5274a5816f415c42b647c1008e19fa026c00780a714d828d83fd8120⟩,
⟨288,0x1b2207083041500990438124082031,21,0x1000356e24b4d598b9a1b522428d5682d00240291ca580ae215b23e080470cfd01366ad4d5c1abd⟩,
⟨720,0x6eab645ac7ce804001c20c105f026412208704001a0082030,30,0xcab079c0ee066e439c8755161a67f83928f461db22070957115722d05274a580ae215b24718b7a0f82011c33f4d531aba27584494d649abb⟩,
⟨1901,0x1bd6d916b1f3a00e106082a013209104381e4092041,47,0x3784d598d63121828501e31155335464f440d99b70f382e6c66a904b17f82bdc5a1109a21425ea8bd582d035926aec674901b359c5bd05710ad91f04023867e808d001e6af40538120357440d86d09041013652c0c7593ac⟩,
⟨720,0x3755b22d63e9b73a017c0bc05c01c20c105f026412208703c8124082030,38,0x8498e34196c28447d88d6513f4388c8b390ef173e5ea8bd58ef535920b405909abb19d2406ca56149d15c42b647c1008e19fa6af4d5d10361b42410404d94b031d64eb08929ab3⟩,
⟨720,0xd916b1f3a00e106082a013209104381e4092041,50,0xbbb188f30ca510c84d90e519bc3380d4799ee0f7068a0d148f4629843b64ab6881c22d01cbc1d882d012180f18ce399ba335a655cca0076d224a4eb0a56149d15b24718b7a0f82011c33f4046800f014e0480d5d0da12082026ca5818eb⟩,
⟨1901,0xdeb6ea769db21d3667401c20c1054026412008704001e40e40680248104060008,46,0xb8d0fc910ac42842e5140e037a0a0876c8afb193e50d8cdb990e328e284440f04f610522008c9e993a335213e81e1835712181ad4a4e96f415c42b647c1008e19fa0048046800f354815288061ace0136134cd529aa6⟩,
⟨2830,0x1ba9da76c844ce0fe04001e40e206802c01240820300100044014008,3,0x26a48a60b0e⟩,
⟨2830,0x6ea769db21d646a6f3440fe070830413208003c81d80e2068024810407c0300100044010005,16,0xf682e6ccaa99b63216642416f80a81db22c385710ad91f04023867e808d⟩,
⟨3036,0x3755b4ed9083e010007103401600a004902080dc060008,7,0xde05080a1132c866a8cdb8b0d⟩,
⟨3277,0xbc82000fe071034014006001e0088030010006,10,0x13d09db1c680b54508990a33546404cdb99b4⟩,
⟨2074,0x1bd6dd4ed3b643ac8d4de7402000fe070830413209004382000f20680248104060008,47,0x54fcbbb109a2096413c5cd8ccd2eae53acd499a8d26fe5038391881a103e50d8a96881e09ec13b84148b0e15ee2d0885094ac293a5bd0571001201503b645ee054a2018026cd670ad91f04023867e94b009a66a940079aa6⟩,
⟨2830,0x19a20a004001b00c105f02c014009904001c408203e01c00c0040011,7,0x55b4a410c020e4a1e7027914ac⟩,
⟨3280,0xce8084028010007f83601820be05b82c0140099048021c10007102080dc060020,15,0x475438680ce13bc1dc05fd8b0e295833f4571000f09a66a94d53078e⟩,
⟨6866,0x1b4ed90883428008003c81a00b204902080f806e0300100030010005,10,0x1168fb100302cec44305ad0f681e7057119b6⟩,
⟨4976,0x37adb22d63e7402000e106082a013208703c8124082020,63,0x4e348dd09b62ac622f04ef09ce17f66b48d0c1a00281c50d8392937019ea33403c719553214642cc8482df0e6e52748e316f4011a029cd5200a81db22f702a5100c15b23e080470cfd09a66a94d53081a35661db4d649abb19d26b380419ab53570003c1680da1013652c0c75903620826ae80901abd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2074,0x1bd6d916b1f3a0100070830415009904381e4092041,53,0x13932a6848a87b58f6e33fc6994d2799ec0e46558c286081e09dc20a49b8081a29585274b7a0dab014e6acc3b690361db22f70d649abb0a94134cd529aa619d24030d67008305a06ad4d5c1abd001e3684820809b31d66ae80900ad91f04023867e94b0⟩,
⟨2074,0xdeb6c8b58f9d0070830415009904381e4092041,34,0xcdb19a9173628508258b4221344284bd517ab10346b242a51abb19d24030d670ae215b23e080470cfd02406ae881b0da12082026ca5818eb09a60b40d529aa6⟩,
⟨4976,0x37afbabdbeed3b591ac7d4de7401fc0f207083601820a804c824010e08003c81a0092041,29,0x176c1bc26a4c7da80bb0e463f0844402f417365df05a205ab168052b0a4e94b015c4003cd5d04d3354a6a98cdd03b115b23e080470cfd⟩,
⟨6872,0x6b233a014008804001c20d806082a0120087040018009204101800a004000c,22,0x45e09a908e027783ae054805a61e381708ad92de83e0867e8083356a6ae000784d3354a6a98d59890c⟩,
⟨864,0x1b22d63e7401c20c1054026410e08003c81c0092041,52,0x1edc0440d3283600e46558c40f84ee10526b609b800a807622e7480e1020203652b0a4e96f415c46ae881a8da1208252c0c758083356a6ae0d5e84d305a06a94d53190d324e655ccdd1ab312180f18ca0081a01360480046800f15b23e080470cfd⟩,
⟨864,0xd916b1f3a00e106082a013208704001e4092041,60,0x1f6208b4d64836b3576121c4fd0a071c46556c9a9935433fc67b0248050c10520b5416f80a81e8c3bd45088b210a940d80a4e91c62de8029cd5d0da1208252c0c758083356a6ae0d5e84d305a06a94d53190d32ce66b4cdd1ab312180f18ca0081a01360480046800f15b23e080470cfd⟩,
⟨4976,0xda76c8b58e14808003fc1fa0e106e036419a0be05e02801320680300124010005,16,0x31805db0bc21785351e6a50d309a601eda3970036988f31163bd47a30ed9⟩,
⟨720,0x6c8b58f9d0070830415009904381e4092041,68,0x1fee5e9420c01aa351e510c4761a6123641c943ae0f6a1ed861642a40e5c05c202a09b801102ef8378484d87bc204033786748bfd1030338066b10a606c06acc48603c632ce6500c93990d1034134c04182d00d6a52b0a4e8ad92de83e080470cfd011a003cd5a9ab8357a029c0901aa5354c6ae881a8da12082026ca5818eb⟩,
⟨864,0xd916b1f3a00fe0708304150099048821c092041,38,0x6f091551ac6206c50a079721365ea81cd0af721445bd0d5e8da131d640008209ac920d466b4d59890c078c6500d67106b05a052c0d5d009b024002340078ad91f04023867e93ac⟩,
⟨864,0x6c8b58f9d00708304150099048821c092041,63,0x3f2469291c10468388ca1e8e5c22ce43942bb9a6433cc67b8094873931166870d159a290e4a3d1876c92ae2ada20708ab91680e5e5eac1b01125275852b0a4e91c62de86af40539aa61b424104c759ac920d4649ccb39ab312180f18ca01ace20d60b40a581aba01360480046800f15b23e080470cfd⟩,
⟨2074,0x6eaf69db21d646a6f3a00e106082f813209004382000e20680248104060008,32,0x1c46556c504135326a867f8cf604900a1820a416a82df01503b641bc0a101422527400791c62de83e080470cfd321a659ccd69ace0a94134cd529aa6⟩,
⟨720,0x3645ac7ce803841820a804c821c092041,51,0x4dc008800a51bc25df01cc02df0f7833685fe8c1a1030429840d04d301060d80d59890c078c659cca01927321a6b38d64906b200041a81680da1208263acd5d149d29602b8856c8f82011c33f404d808d001e6ad4d5c1abd014e0480d529aa6⟩,
⟨864,0x1c20c105f026412208704001e40e00680248104060029,32,0x1736412c5a1109a21425ea8bd591641db22b7080f901935960cd481196f415c4026c1c001a927586b38ca019b7327a0f0c56c8f82011c33f4046800f⟩,
⟨2074,0x40a17804001fc0f20710340158082037,10,0x7d08b131f8439805cd8b6b168467205cc8ae2⟩,
⟨864,0x1b22ce803841820a804c824410e08003c81a0092041,32,0xf703b6440e11682f56428440d0d7615f60d805cc96f415c4029cca0193a32a664f0cdb993d07862430d599ab705a02b647c1008e19fa02340078120⟩,
⟨864,0xd9167401c20c1054026412208703c81a0092041,57,0x57700be622c80f90a134c8679809494c420326b2cd1587251db20cd481192ae2ada455c8b4072f19be2ff440c0cd6214c0d80a56149d15c4026c8e316f4014e6a981c001a927584494d671940324464eccb2993e07862430d599ab705a02b647c1008e19fa02340078120⟩,
⟨2075,0x6b1b3a00fe0708304150099048821c1000780340124082030,38,0x3c8881e21344554bd50de3073406ec57b90a12de82b889d6193a32ca64f8ca999a9327841c0822906b204641b4a581ace32800f0c4861ab3356e2b647c1008e19fa0234007809b⟩,
⟨2075,0x358d9d00708304150099048821c1000780340124082030,19,0x220392881c22ae5eac40d96f415c46a981e1890c35666adc56c8f82011c33f4046800f⟩,
⟨864,0x6c8b3a00e106082a013209104381a0092041,53,0x57734c86798094985800be68acd14072529803b641cd156d22ae45a03978bfd18342060853081b358c63bc836906b06c06594c911ace327c64ecca003c329585274a580ad9238c5bd07c1008e19fa029c0901aa607002430d599ab705a0023400793ac⟩,
⟨922,0xf807801a409203801800a4048008,7,0x40c48228335201425544a80953⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨720,0x1b22ce803841820a804c821c092041,44,0x206848c0d6490a10eda20684148b9915f613e866b106b203a66dcd6704d3272c4e5cc9e993a32800d801e1839a03520e004861ab3356e0b40d521aa5354c52c0b7a0ae215b23e080470cfd013602340078120⟩,
⟨864,0x8003601820be05b8264122087,2,0x8b213ac⟩,
⟨1847,0xcbb0240100071034012408203701800a404000a,3,0x1cdc2699aa4⟩,
⟨1901,0xff07803841b40d8066830417c0a804e8264120041,24,0xd8c5a54ab18709271a6860cfa0f6e28226994ab6941228125038a9a1483290450d8a9694ac293a33f404717ab⟩,
⟨2075,0x669049412904e0240100071034012408203701800a4040005,5,0x7240e6e0220571008d⟩,
⟨3931,0x46010007903841bc0d8066828013e060,4,0x1edc6084d328f5b⟩,
⟨167,0xd9103841820a804c821c092041,61,0xf5b35b4558c413881b0eda0d806f097ab173e06f08508ef5359220685909abb19d240d882098eb35743a60cdb99a932ca656cd671ab718f864f4c9e193e327465000e21ab303e636a44851aad05a004800539aa735546ad4d5c1abd293a52c05710ad91b56026c00791c62de83e080470cfd⟩,
⟨288,0x375610007803841b00c1054026412208703c81c4082028,35,0x1df03ae0c061214388cd5a916716846ae0cf290a216c267bcb81155318464ac01b0112527585274a580ae215b24718b7a0f82011c33f466b19ce359c6adcd59890c⟩,
⟨720,0xce803841820a804c821c092041,58,0xc2c17572a0061907a71097312a5dd47b7141133da5024d499a8d34ca54fc31714360e461c9417a177c21403fdc4ee89fc0a9414e02699aa5354c1ad4a56149d335a2e64cdd0ae202400f30ca01ace011a003c1d88d95168e335856c8f82011c33f480f106c29606b14053809b⟩,
⟨756,0x1bd7ce8e6902000ff07e83841b00c1054026412007102d8104062028,25,0x5740b6629f0392140a290e22ec2699569148a27204d285380ff628e053614ac293a2b64b7a0f82011c33f477a977c⟩,
⟨2075,0x7f83f41e00e106d03601820a804e8264120041,17,0x132433b055a49839409281c1db4a41143629585274bbe17022de83e080470cfd⟩,
⟨6873,0xdebe7473480a804e0240100071034016c09204101b80c0040005,15,0x28445d82df05da0df4269872435a01e38c86992732ae0f30ca0008d⟩,
⟨167,0x3841820a804c821c092041,57,0xe8030c05c487b71783353269947fe1ada1422558c404882735b2206c17a170216c22b7c77a9ab816ce6ad448502d002406adcd59890c07986a9c1d88afa168e66b4ca00c891b2a3358d67101e20d86b14053808d238c003ca56149d29605bd05710ad91f04023867e809b⟩,
⟨288,0x3645ac7cbb87001e00e106082dc1600a805002000f2070024810406e029,22,0xab490a217922ba06c11ace145a28e049c101b07882b88d531aa5357463ac1f79aa735546ad4d5c1abd⟩,
⟨288,0x36440e106082c015009904001e4092041,40,0xf0e5c08bd590a1103466dc63e193d327465001e60a5a024052b0a4e8ad92de83e080470cfd013668ac8639aa6354a6a908649ac235746adcd5990cb1b4e52c01f788ea356a6ae0d5e80a7⟩,
⟨288,0x1b2207083041600a804c81e4092041,17,0x78720e633a452390a6024052b0a4e94b01f04023867e809b356e6acc86580a7⟩,
⟨720,0x358e0f807801e00e404902080dc05200a,6,0xca01ace079841ac8001aba⟩,
⟨288,0x6c881c20c10540264092041,49,0xb1a286c518495512b0173e6b24d5d99b7359c3358c9e994021540f101a703c3275829b009002d0070023a81f79aaa356a6ae08208da7357a52b0a4e94b02de82b8856c8f82011c33f46d5809b21926748cf610c3356e6acc86580a7⟩,
⟨720,0x3841820b00540264092041,49,0x156916c22f24d5c08bb16ce6ad44e409a5125a29683b809e30eb42d3c85b949d2de82b88d1590c733d8430cd5b9ab32196655cd6703b1358a6a9c6448da3354c6a94d5210c9014e2d1c66b101e20d852c004d812015b23e080470cfd⟩,
⟨167,0x1c20c10540264092041,36,0x163450d8a3092aa256042a89d602d0168e655c66b0c891b466b3880f106c358a0480d531aa533d86748d5210c32192029ca56149d29602b64b7a0f82011c33f46d5809b⟩,
⟨288,0x6ea81c20c104c824410e08003c81c0092041,76,0x136221d40d78d1e095c412c7db89cc2134630460897aa0ef8619c8288a68328867208508578229866dccda99b433741ce456e07250ee0369840f1aa60eb8407cd56918320686acca6418ef208a3894d5b901d203652c05710ad9130a003c2af1a0021d644a4d4091e622ce6790ab49a2923ca461476c94c223e2477c9d616f41f04023867e80a7293a6b2c811809b⟩,
⟨288,0x6c881c20c104c824410e08003c81c0092041,36,0x1278207851c8bff355a2d645c70eba173a477457b8b4233742cd08511ace02402b8856c809b21d644a4ab49a2923ca461476c91f123be4eb0b7a0f82011c33f4053949d⟩,
⟨720,0x33a00e106082a413209104381c4082031,44,0x9984d00c06165029c24368265975b29ce45c4a62983e30fc61f4bd50a4514d429a02af11e623c867d0d1e9a8a23e243ac894916733c855a4d1491e5230a50f08d811df27585274b7a0f82011c33f4d529aa6⟩,
⟨756,0x67401c20c104c824410e08003c81c4092041,46,0x2e98d240ef2178c594875c33683a58712918315b84114d5d14c4358e6b08c79914c05a01ce4392881e354c2b8856c91e4340043ac894916733c855a4d1491e5230a3b648f891df27585bd07c1008e19fa029ca4e8d95⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨288,0x36440e1060826412208704001e4092041,63,0x17101410289139028a83be0d251422301811a02361c682bdc5a1196433546438ca399c832684284cdb99b433742c8477a8d65206c3d187119ab735662e68d5682f41b2a048035a94b015c42b644c28012001e459ccf21569345247948c28ed923e2477c9d616f41f04023867e80a7293a6ad4d5c1abd⟩,
⟨756,0xe1060826412208704081e4092041,60,0x10f43f0803f0fb706e05a007fb8d6104565dd46f18da632ce62249e6901f2142424c712903435965978a6418ef208a6ae8851102323ba338066f8cde19ac429804d800f23c66a408b399e42ad268a48f291851db247c4d089194287846c08ef949d295848fc05396f41f04023867e93ac⟩,
⟨288,0x70830413209104381e4092041,14,0x900afd05e82b6476c91f123be4eb0b7a0f82011c33f4053949d⟩,
⟨756,0xe1060826412208704001c0092041,60,0x8ac39bc2480188252c426cc1f17aa14d01e7039c87250eb82078d531aad35662bdccab992d23063894d5b90a2359c5320d5d1abf20da402881194b015c42b6404d800f340051188e314ac21d644a48b399e42ad268a48f291851db253088f891df27585bd07c1008e19fa029ca4e8120⟩,
⟨1927,0x36420fe07c03c00f004101e00dc060020,5,0xaf721440e608358ae2⟩,
⟨2057,0x19d007083041320910438200092041,48,0x142238d0cd50d9321426550ca899570f381dc03ae0d6523063894a64104535741e1c39c872505a02078d530ae215b2026cd0011f121d6477c894916733c855a4d1491e5230a029c9d6149d2de83e080470cfd20e00480a5802f4⟩,
⟨756,0x7083041320910438200092041,53,0xfa8040034947370a7c046808d85150a3632ce2820d67106b1aca6ae87119ab71b446accd56880905e82b8856c809b001e51188e314ac22ce6790ab49a2923ca461476c94c223e2477c9d616f41f04023867e80a7293a6b00d5a9ab8357a41b009014b0⟩,
⟨1903,0x3757af4d3609283f810007f03d01c20db06b035017804f026810407c03c01b80c005802000f8074028005,14,0x3b789d8211839bc4c69776030c0ff0c4499270f2e4288d6700ad⟩,
⟨288,0x384182099048821c092041,73,0xe6f046c0618cb39927214233606ce9023358c41b43b787251bc61d70d5310dc355a6acc7129ab7136c5320d5d1abf2cbc5be8aa9839823ba291c5fe8c1a1030429817a1070024068448ca143c0b66530876c956922ce43aca2311b023e26a40d1499e423be478c8f29185275852b0a4e94b015c42b6404d800f238c48fcb7a0f82011c33f489480a7⟩,
⟨756,0x6eac2020e106081e4092037,3,0x361c59a03b1⟩,
⟨1903,0x37579d008003f81c20c1054826412008704001e40d0041,31,0x53acb02938333dc207c40f09de23e21ed05ff8ed92ef82e6c75d0b4029582b888e316f432ae66e8d670a68293a2d0857b90a215b23e080470cfd⟩,
⟨2057,0x1b210bc03c010007903801a4092038,4,0x171a36306c38d8e⟩,
⟨2364,0x1babd90eb1c1fe0f8078030416e0ae05602a414009904382000f20700300124070037,34,0x7991acf2f9a5c4882897e623784704b7392ca2ca046ecd0e11f534d667b077a948e23e2360876c8b20203463aca560dab238c48fc894901e101266e8d671702⟩,
⟨3209,0x364217807802000f207002c0124070037,11,0x3eb881a8fc2167840805c28eba164040885cc8809⟩,
⟨2364,0x1babd9084001fe0f807803041520a004c821c1000790380180092041,45,0x17652ef26b3cc6218c220a25f9896511bc238246ecb73890f35666adc49e15f02be433d48ee9702295836ac4c291c6247e44a44049a6b35265238d0e19ec342667bc8f88ed9191266e8d670ae215b25bd07c10cfd⟩,
⟨2057,0xe1060826410e08003c81c0092041,21,0x76f190c24f076c8c8910120bd0cdd1ace20185274a580ae215b23e080470cfd0136029c9cb0120⟩,
⟨2364,0x65d810007f03c81c40b004901b80c0022005,12,0x5b03334059190a32c866dc75d0b42002436542a50077⟩,
⟨2364,0x6eab753b21cbb03f81f008003c81c40b004902080dc022005,15,0x40d05830b993374428449e1ac917b82b886ca85380a9401dcd651acd⟩,
⟨3358,0x2f208003f81c80e206802800e806000a,6,0x1ed8a10142266a8cdb99b4⟩,
⟨3734,0xdd56c8758e08003f81e40ec07103401580a004101d00dc06000a,12,0x141c3ec4cd38fc210342e6c68f1ac9357641045711ac5⟩,
⟨5345,0x1baad9083841b00c104c825810007f03c81d80e206802b014008203a0088038010005,13,0x19b610346424c8382d501483a5856c8f82011c33f40468538⟩,
⟨2364,0x6eab3a00fe070830413208704001e4092041,54,0x9c194eb103c20a405b190d2142538424802992fc241448de16e717c633d467b160534386a048ef99ee33de67b0a4711f11af03b6449e14ac293a52c056c91c6247e5bd07c1008e19fa44a40538012272e4e586ca85380a94202403b84d3354a6a98090000f⟩,
⟨5345,0x32ec17904001c40d005802480c0022005,17,0x48704f4120c16a82d806e602c8508990a32c866a8c8099b7336800482a50077⟩,
⟨6873,0x1baad90e5d81f008003c81c40b004902080dc022005,13,0x1034160c2e64a709ac917b82b886ca85380a9401dcd651acd⟩,
⟨2364,0x37559d0070830413208704001e4092041,53,0x14d71e9c5148a1c141631885c48bf311bc23825b9c9651a132ca046ecd0e1a6b34ca67bccf699ec291c47c476c9ad92be057c867a91dd2e045eac49e14ac293a52c056c8dab0136003c8e3123f2de83e080470cfd2252029c9cb080909a66a94d530120⟩,
⟨6875,0x37ae26704001e40e20580248104022005,26,0x243827a0906641816a84f61f4c01bc1b980b20f700d840090077321a655ccb38a11335a152829c0b99337436545710ad9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2364,0x19d0070830413208704001e4092041,57,0x17772eca6b3c82897e623784704b7392ca342659408dd9a1c352669accf799ec291c47c476c9adb2be057c867a91dd1fee5c08508076f335a0bd0d67093c0a9414e02699aa5354c52b0a4e94b015c42b646d5809b001e471891f96f41f04023867e9129014e04806ca8809⟩,
⟨1400,0x37540e1060826410e08003c8124082031,62,0x92109a1f6a5ea8c6091dd30ce2d64cda85750af016cc5cf94c21db255a43921a8121d646c08f89a2909a629f08ee11e623be479429c0a2a0ff628d851c0a6c293a52c0b7a0ae215b23e080470cfd001e44a40539397272c04806ca880935926aecd5b9ab3355a24f0d539aaa356a6ae0d5e9ac5⟩,
⟨6875,0xdd565d81f009004001e40e2058024810406e005,3,0x6b642699396⟩,
⟨6876,0xb802000fe071034013c092030,3,0x284471a0d65⟩,
⟨6877,0xcdd65dc2800e106e036c1a00cf06082c01520990438200082030,21,0x11462698513867e09e31eda43acd311a0023c8477c8f2949d15b24718b7a0f82011c33f48949834⟩,
⟨6877,0x6b235379770a003841b60c1054826410e0800270130082030,22,0xa1b140813c6699479a8f6d19ee6b74c1a0dbd1c46527456c96f41f04023867e9aaa356a6ae0c118de1⟩,
⟨1400,0x37540e106c830413208704001e4092041,53,0x11dd11805c08bd589d7136042845080a111f626b706b289fa35ba6b6c0fa995632c866a8cdc99b733743d185cf8ed9293a52c0b7a0ae215b23e080470cfd130a029c0079397272c04806ca880935926aecd5b9ab3355a24f0d591ab535706af4d628578⟩,
⟨3206,0x19d1070836018209904381e4092041,11,0x477cb6f91f1190c5274b7a0f82011c33f40538120⟩,
⟨1400,0x70830413208704001e4092041,18,0xcdd0b21359c3bd42bc0f46168e3218d5b9ab3355a24f04048ad91f04023867e809b⟩,
⟨2057,0x6b1f3440e106c830413208703c81a0092041,58,0x38480cd29bc1c94d3292ad2dce3db44878e5c356601b46f0988f31163bd49b80f4630ca40684c291c622526af480f177c21363378c9399671db253083de1aa5321a6b388060cd61030291c03b84a223ba5c08670009b272c0480b7a0f82011c33f4a4e80a7214c15e035a800f⟩,
⟨2364,0x7842000ff07e83701780bb05b82a4140099,7,0x53fca219a8f29bc5020d309a65⟩,
⟨3206,0x6b183c010007f83841b80a00300144092011,5,0x18361c4a3db42a38e5c⟩,
⟨2057,0x33440e106c830413208703c81a0092041,42,0x16e00b2190c24f048798263566378cd5b880900ee1ef02511aa50d6a26140078818148e5df084d8cde23ba5c0867013962de83e080470cfd293a029c853190d32ce6b388060cd60af0026c0900ed9⟩,
⟨2057,0xe106c830413208703c81a0092041,72,0x26ca4de8cf0029829c65370a6d070907f01c902698d3600ee01e411a00b200da39707b692ad2452622c77a893c1e8c619480d1ab72eca5b9cd599606355a6a9840491c6247e44a4009000f10305df084d8cde324e659cd67100c2be44774b810ce0272c0480b7a0f82011c33f4a4e90a6014e6a9cd551ab535706af480f0cd60af0026c76c94c2⟩,
⟨2057,0x70836418209904381e4092041,47,0xb70643007701466224251185134ca4068d530fae23e636946d18d8e1b203fc040494c229801ad400791c6225220605239022213633788ee970219c04e58b7a0f82011c33f4a4e80a7214c6434d67100c19ac15e004d8120⟩,
⟨1400,0x38418209904381e4092041,43,0x3d38a291ad429b45288bb296e723765940a299a9934ca67b8cf819ed33d852388f888092be057c88ee977c2e04426c8060ce019bc335885305782958527404d91c6247e029cb7a0f82011c33f49cb0120⟩,
⟨2057,0x1b2107c030410007803881a00b004902080e0022005,25,0x59220622000d648fae05b80de0116812b03580d840590a101422044403b854a0a706b28837990d32ce66b4d67106b⟩,
⟨3206,0x1b22cbb85001820bf05e02dc14009c0400160082037,8,0x13c628e4aa98b5935546ad4d5c1abd⟩,
⟨4976,0x65dc1fc0e106c83041600990438200092041,39,0x3ed412398c12136619cbd511de23ba3218d4090eb23b847988ef949d15b25bd07c1008e19fa003c89480a720d8402804d9957359c41ac9cb01201db25308d649069354c6a94a580578⟩,
⟨4976,0x1fc0e106c830413208704001a0092041,37,0x1add03ea6b7053613701e8c6adcd649ab320d26ab4d531aa509a620245710ad91f04023867e80a7001e402804d9abd20d8655ccb399ad359c3b64851106b0af052c09cb0120⟩,
⟨163,0xfe07083641820990438200092041,51,0x27044609436013c1c9405184f209a66a947ed89db354c614460b1aad356247cc6c90d981b3436887f8137015ee4288a4e8ae215b2261400791c62de83e080470cfd2252029c805009b359441bccab99ce359c41ac2bc14b0272c0480a6014c2⟩,
⟨2497,0x6c882800ff06c83041620a905002641200870400180082010,27,0x4ab44f1976424523d18d5b96e735665818d569aa60944134c35a8ad9238c44a4d551ab535706af4b8116f41f0433f45360cf5⟩,
⟨163,0x7083641820990438200092041,46,0x414922901d467e8c28890f355a47c88f98d981b443fc040489c119ea29b08ee97022f56028ca4e96f415c42b647c1008e19fa2614053800f20d8402804d9aca20de6434cab9ace20d615e0a58139602403b64a6014c2⟩,
⟨2497,0x29011003881a00b00490208080022005,4,0x1640b7c03b854a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨4976,0x70836418209904381a0092041,77,0x136526f4678014c14e329b8536838483f81a6c02c811a01291cb81c907b6893c255a48a4c4598651e8c6adcbb296e735665818d569aa60944134c4e086b5238c48fc8948012001e6434c939967359c41acd539aaa356a6ae0d5e906c1db25308bbe0cda201457c88ee970207302ff45238818183415e09cb012001362b8856c94b02de83e080470cfd293a429805180a7⟩,
⟨163,0x3841b20c104c821c092041,48,0x94403a8d5319fa30a2243cd5691f223e636606d10ff026e04774b81177c073033685238bfd1834206085300a32984530035a949d2de82b8856c8f82011c33f44c280a7001e402804d9aca20de6434d67106b0af052c09cb0120⟩,
⟨234,0x1ac8cd105c02200e106c030416209904001fc0e206802480e801c005,12,0x131a6acc4ed80a10150284416a80770a94128835a8a6c⟩,
⟨4976,0x33a21fc0fb078033810007f03e01ee0e106c02f01760b8058828013a09904b02400f00710340180092005,24,0x313c3d247eb8e5c1f502850123909b1ea45400a44138320d866b4d670a6c214441ac9cb1ac920d26adcd599aad⟩,
⟨234,0xfe070830413208704001a0092041,66,0x44882713c64dc03ad11461c466accd569aa601d4124014b1adc2fc24288a560ad9247e44a4009008d001e402804d990d32ae66b4d67106b272c0480d551ab535706af4836057829606994d409a93291c67e4cf68a6c19ee33d45f191bc2dce5814cf711c6343867b067b11df23e2028c053949d2de83e080470cfd⟩,
⟨4976,0x3fc1c20c104c821c092041,42,0xa6b8f4e28a450e0a0b18c42fcc4b28b8911c1237652b0a580dab013648fc89499ed34ca69aca471a1333de33dc67a91bc2dce5814cf711c6343867b067b11df23e2028c053949d2de83e080470cfd⟩,
⟨163,0x1c20c104c821c092041,50,0x5202d500ee1288d531aad1ada36686d1049001d40a5866c17e121444dc08de16e719ec29b0b029a1c3502477ccf719ec291c47c4051990d359c40288358578272c04800091129247e471800786b5293a52c0b7a0f82011c33f404d80a7⟩,
⟨234,0x70836418209903c81c0092041,35,0x400cb8d17a42f0a623cc32988b213641cc6700cde173a66e817a1ace1e8c410480e901e2de82b8856c8f82011c33f404d9a923530431cd5d1ab73566432c05194c2⟩,
⟨288,0x6c8b4dc140080030416e0a905002641220860400160082037,22,0xb2b139e190c5be885c156d2d104b20a560cfd3456431ccfc10c333ea4318d531aa5354843249d612ee⟩,
⟨1400,0xfe070836418209904881e4092041,65,0xde12650358c4f193681c462850d6e1296250c426851c983e2f5433ec090186825a84bb89d6149d29605bd00539a143500431ccf110c31db25308d5e9aaa1630368cd531aa535484324cd519b732ac66e4d649abb359c4284d611aba33742c8477a8f46168e3358075009b15b23e080470cfd356e6acc86580a3⟩,
⟨3206,0x1baada76c841f008003881a00b004902080dc02200a,4,0x17b80df42a50538⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<108 then (if page<54 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x7a00f001d803a007200e001b8036006a00d0019803211d800c4018002f005c00b4016002b005400a40140027004c0094012002335a400880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a011002180420082010001f803e else 0x186030806080c0017e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014c029405200a20142028004f809e013a027004c0097012c025404a009301240244048008f011a0230045808a011202200438086010a021004180820102020003f807e)) else (if page<4 then 0x204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407809c101de03b807680ec01d603a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a431e806880d0019e033806680cc0196032806480c8018e031806280c4 else (if page<5 then 0x28004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131026004bc097012d025804ac09501290250049c09301250248048c0910121023e047808e811c0236046808c8118022e045808a8114022604480888110021e0438086810c02160428084880935b20420a708107020c04140820103 else 0x30005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141))) else (if page<9 then (if page<7 then 0x37606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca9ad60328064c0c901910320063c0c7018d0318062c0c50226099a06240c40187030c0264d6801850308060c0c10181 else (if page<8 then 0x3f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc else 0x47e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e0894112022304440884110021f043c087010d821a0430085c10b02150428084c1090211041e0838106820c041608281048208040e0818d6d82050408080c1010201040007fc0ff01fd)) else (if page<11 then (if page<10 then 0x4fc09f413e027b04f409e413c027704ec09d413a027304e409c4666827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c049609281248248048e09181228244048609081208240 else 0x57c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a707c60a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f) else (if page<12 then 0x6000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf else 0x6800cfc19f033d06780cec19d033906700cdc19b033507340cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189031106200c3c187030d06180c2c185030906100c1c183030506080c0c1810301)))) else (if page<20 then (if page<16 then (if page<14 then 0x6fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b493022db00da01b3036506c80d8c1b1036117b80d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a10341 else (if page<15 then 0x7800efc1df0737077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207600ebc1d703ad07580eac1d503a9190c0ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd8399072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c08380 else 0x7fe0ff88aa11f907fa0ff01fd83fa07f00fdc1fb03f507e80fcc1f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c40f841f003df07bc0f741ee03db07b434781ec8e9607b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c1)) else (if page<18 then (if page<17 then 0x87a10f021d843a087210e021b8436086a10d02198432086210c0217842e159410b4216042b085410a42140427084c1094212042308441084210041f083c107420e041b0834106420c0417082c105420a041308246b602088410081e1038206840c081610282048408080e10182028404080610082008400 else 0x8fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e) else (if page<19 then 0x97a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e else 0x9fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da29d427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133026584ca0992132026384c6098a131026184c20982130025f84be))) else (if page<23 then (if page<21 then 0xa7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc58704fe else (if page<22 then 0xaf815ec2bd05790aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a49ad10a90151c2a305450a88150c2a105410a8014fc29f053d else 0xb7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d)) else (if page<25 then (if page<24 then 0xbf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd else 0xc7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac315062930b218a031386260c4a189031186220c42188030f861e0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd) else (if page<26 then 0xcf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d else 0xd781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d))))) else (if page<40 then (if page<33 then (if page<30 then (if page<28 then 0xdf81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd else (if page<29 then 0xe7a1cf039d81cd0e741ce439c07360e6a1cd039987320e621cc0397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd else 0xf001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01db83b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f)) else (if page<31 then 0xf781eec3dd07b90f701edc3db07b50f681ecc8a607b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e701cc079b0f341e643cc07970f2c1e543ca07930f241e4466807900f1e1e1c5cc078e0f1a1e303c5878a0f121e203c307850f081e0c3c10781 else (if page<32 then 0xff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cc0f961f283e487c80f8e1f183e287c40f861f083e087c0199e1efc3df07bd else 0x107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881c1032206040b8816102a2050409881210222040407880e101a2030405880a1010201c40308051008200c401080110001ffc3ff07fd))) else (if page<36 then (if page<34 then 0x10fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844108621084208840 else (if page<35 then 0x117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e22184428884110622084408880 else 0x120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0)) else (if page<38 then (if page<37 then 0x1282250049f893e127a24ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901 else 0x130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12b8256c4ad095812ae25584aa8954263a254c4a9095112a0253c4a7094d1298252c4a509491290251c04d0946128a25104a18942) else (if page<39 then 0x138427004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982 else 0x140228004ff89fe13fa27f04fd9adc13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3)))) else (if page<47 then (if page<43 then (if page<41 then 0x148028fc1680a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a28105018a02 else (if page<42 then 0x150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a4835a6291c5230a451488290c5210a41 else 0x15802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81)) else (if page<45 then (if page<44 then 0x16002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0c8915b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658ac915902b1c5630ac515882b0c5610ac1 else 0x167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2205e82c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b13162404805888c8c16202c3c5868b0c16162c285848b08160e2c185828b0416062c0840d0b01) else (if page<46 then 0x16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc1d88b3e else 0x177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e70d678b9b17342e645cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e))) else (if page<50 then (if page<48 then 0x17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe else (if page<49 then 0x187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff else 0x18fe31f863e8c7c18f631e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f)) else (if page<52 then (if page<51 then 0x197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8b1914026c05380a30af003a86438c85190632086408c80 else 0x19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc677073e19da206c3b68cec19d633a86748ce819ce33986728ce419a2338c6710ce119c0337c66f1ad519ba337066d8cda19b2336066b8cd619aa3350669876f19a402386660ccb199433246640cc7198c33146620cc3198433046670cc0) else (if page<53 then 0x1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd else 0x1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae08406ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f021d)))))) else (if page<81 then (if page<67 then (if page<60 then (if page<57 then (if page<55 then 0x1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d194131b4425646d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c else (if page<56 then 0x1bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0c881bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba else 0x1c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df9)) else (if page<58 then 0x1cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e39 else (if page<59 then 0x1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e79 else 0x1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba))) else (if page<63 then (if page<61 then 0x1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa else (if page<62 then 0x1eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d841fc8f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f44297c3d0c7a10f41215e3d0079f8f3e1e7a3cf079d8f3a else 0x1f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f77)) else (if page<65 then (if page<64 then 0x1fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb7 else 0x206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff7) else (if page<66 then 0x20ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037 else 0x216e42d885a90b4216642c885890b0215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c1077)))) else (if page<74 then (if page<70 then (if page<68 then 0x21ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8 else (if page<69 then 0x226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f8 else 0x22e845cc8b9117122e045bc8b7116d22d845ac8b5061d22d20fc88b4036022ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa8b5d22a645488a89150229e4538397914d229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138)) else (if page<72 then (if page<71 then 0x236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b06ce6b5c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb1175 else 0x23e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db9ada236c46d48da11b3) else (if page<73 then 0x246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e08fb91f623ea47d08f991f2 else 0x24e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233))) else (if page<77 then (if page<75 then 0x25644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a1273 else (if page<76 then 0x25e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b3 else 0x26684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f3)) else (if page<79 then (if page<78 then 0x26ea4dd09b9937226e24dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b1335 else 0x27684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927300a989cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c399da270c4e149c2138327044e049c0137f26fc4df49be137b26f24de09bb9376) else (if page<80 then 0x27e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b5 else 0x286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f5))))) else (if page<94 then (if page<87 then (if page<84 then (if page<82 then 0x28ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436 else (if page<83 then 0x296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47093c291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b9476 else 0x29ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94bd297852eca5d14b9297052dca5b14b5)) else (if page<85 then 0x2a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f7 else (if page<86 then 0x2aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab38c842acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c1537 else 0x2b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d043255f0abd957a2af255e0abb9576))) else (if page<90 then (if page<88 then 0x2be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b5 else (if page<89 then 0x2c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c961812ba585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f5 else 0x2ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a9634)) else (if page<92 then (if page<91 then 0x2d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5383132d4c5ed0b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a9674 else 0x2de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b2) else (if page<93 then 0x2e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa6b50b7e16fb2df45be4b7c16f72dec5bd4b7a16f3 else 0x2ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117610f9a5d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b999732)))) else (if page<101 then (if page<97 then (if page<95 then 0x2f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb91771 else (if page<96 then 0x2fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5eccbd917b1 else 0x306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f2)) else (if page<99 then (if page<98 then 0x30e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832 else 0x316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a1873) else (if page<100 then 0x31e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3 else 0x326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f3))) else (if page<104 then (if page<102 then 0x32e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933 else (if page<103 then 0x336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba1973 else 0x33e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133be6778cee99dc33b66764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3)) else (if page<106 then (if page<105 then 0x346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f5 else 0x34e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35) else (if page<107 then 0x35686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a75 else 0xd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab5))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6720 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6784 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6848 : ∀ i : Fin 26, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank63762]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6874) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6863, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank63243) j)) : ∀ i<6874, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
