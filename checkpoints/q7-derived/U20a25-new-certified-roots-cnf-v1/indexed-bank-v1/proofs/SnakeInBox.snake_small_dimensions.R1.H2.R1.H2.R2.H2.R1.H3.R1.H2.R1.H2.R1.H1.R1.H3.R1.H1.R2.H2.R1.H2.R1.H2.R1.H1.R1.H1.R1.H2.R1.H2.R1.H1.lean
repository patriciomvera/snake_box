import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040432de6859060f0a060632de0266670205030708080a0401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0302019c2f8502bb01d30d0907020d0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070203b50818081a020309080301b5030903211808080804080b025b33a10401a4040c03030609021b01fb0801ce0a0808080f3903050c0203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060301b55b34ed1112130b0d080303b00451030402bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c0137a401020402040300,571) else (if page<2 then (0x2a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e07032e2d2c319f01b45730481107070a0c0401cf140d030531b8297e180406018732ff020832a701e0020701a70a020733d70180080e0208060435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a040503018730e11b028301cf1110080403410b0201d7190b04033e060204872f8503b3231d143c07022d329c018d3001cf051c010e0904018734c7071107070a0711300a0236d7032404282506023484671040392f060330a403834f2407071e070304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d0315070201e333d71067070a071107121c130c0201a011130c300503028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139061103050800,560) else (0x3a03d61a02010c0602018732e71868601807090f2e0a0b0201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b040301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c07042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b03030402ae0201e01a020109030c090101d202800702081f09090e190a022c5b34ce09080e1a090e0907090b0d0102e9019d2eea03e80b2401020f020408041b0e0301c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482020601b433fb01b629120e15070333ad01cf111c03090807021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a10011505050d00,570))) else (if page<4 then (0x35b219010e040301e0100b0404032d32cf01806022050433d1700c060138060232d10180700c0606060301d709100f0533060231863b0410018c050333ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b3018040202706023192743b1804042ffd01f90f09100f060432c51b03cd0214100807191f0a0236e605300f040336eb2b11031c050233fb300801c7040301af0848030301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106191006036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050333ac101001a1040501c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c020c0c050600,542) else (if page<5 then (0x19f30020501b718020533b101be11030501c00f12030431a27a060838200117080336de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f180106060204872f8503ea0c38050336f60c14240403028e34e80722180304070237820c2c020214060130a30383020802db28201008171150080230a302db2820101f111f08035b01f62f8602db2f200930100807310c0202a5328804082f202907022f9002f8041f14240f1a080231865b2011353b060331884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080230fc02f132101f110e020f300a0301c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090233a01c0464210341070201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b3206001870702319368184057050232f7080f41073f490702018733cf58080b090201053f0a022d2f33f1026319060433fe17020501a70a0707020f060334b30198010e380c050700,597) else (0x34c067110e02020d082409020711070c0c111b0702000636eb3c0204038c0c350c031006025a32fb20401f1a0f200803038c044106090c0602038c0441060e07060236da250335040303ad0403082d050301c708111c04033191247428251a0a070808030b0201bb061a22040301bb061f1d0218060133d160100309062f070233bc10401808091f2e08022d32980401dd01ab090c0709031b020f0e0e0236de241a03140916070101c0201c0304039538040612030315080130a403834f110e41060230a302cb25130718110817111f0b0331b8019f181804030130a202f1120d230817110806110c0336890253110e0a0730080201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e050334b377111f2005032d33fb01b7030533fb420273040533f930018601300504182018030330a302f043030830a103a310082810200f080301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022f8503b31f11130c250b080230a403d21108170917080809022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a19170714050f00,577)))) else (if page<9 then (if page<7 then (0x29059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e020401ef010701bd2001b61a0807120703028201d0070a1f0f060401b5019d32b926013007030e09025b30fc028301cf110e020807130d0b022c5b30fc01d35001af110e020f0f0306080e0230a402f10179300503019d30f12030501f08191f062b0b0302a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd2858030601e430e002e64048090827080433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f2404110904048631d97b0507370208080302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df1208062407012d018702d231a01426350a17300f09180f0923100101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f070101f92f8503b31f3005035b32ce01996003150707020807290c022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c17110709080230b724740c1c251a0a0708081b0c0136de180c0c2c050236e313090314050301bb140c2418050600,632) else (if page<8 then (0x1f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131d702cf0c58180711070711110b022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f31093208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010809182008022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f320700804024331d9021c1f061a0a080301b401b733b50f2f070a270505072b0c0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050103ad30ce3017100801a0070202db2820100817113f080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da1004045d018730e11b03d21107180803018c018630a102db106007070a08170b032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b72808180402018730fc01d2019960010204070208071809170f022f8502b301801f211b1424050900,653) else (0x2e2d30fc02db583e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336da0421030436e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b204205405045b01f72f8503a3101f111f080236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f10150338060331d702ca1110180719101f09052f8503b31807110718070231bd01e01f063b050a181108170b0202e833f21c070403028e33d1019c0211050201f62f8702ea1f192f1110080301b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de1d07030336da1c09030436e31804030c05022f8503b302082eef02f0431f070a071107090201d70910010806060201b55b33e7600102250b04440a0131d7038320101f11071943090101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f060133d23037030331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c3c050900,548))) else (if page<10 then (0x334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c0702038f050c10020d050c30090201e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc2040182206022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da1804090350050700,550) else (if page<11 then (0x2eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201e330fd02ea6711103f070331a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c0211707040301c01722030401c0201801060f020808000e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d21920070413010181060900,500) else (0x2eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df586805032f8502b31801211d11100f0a0e213f0d0230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060210019f070a040a061d0e050b0b0201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e0011701020411070133ab5001af11100f11010e02030d0f0d0101b22c040e050e060201c0201807040301e0180304030e060131bc03ee11030701ee0280070a2c040f070432f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06015b019d2f8603a32f3f29070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150505019d30e16001900f091f0f0a100a0336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e601804020101404080800,646))))) else (if page<18 then (if page<15 then (if page<13 then (0x32d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c07210f110f0802039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b0301892d35a103072d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c07050418080a00,551) else (if page<14 then (0x28e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f0702180f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050218084003012d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060101862d32d3481f0502031d0a10050a09011f0806020f140333fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c080700,496) else (0x1d101f93f0a071003070301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040201f9010d010918160a080231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070f0a0600,479))) else (if page<16 then (0x318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c0309080c0900,483) else (if page<17 then (0x4001021001020220020108010201bd4101180401201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070133a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c0109070201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180d0300,427) else (0x2eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c0300f030301c0350204020a02290a09060201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e0702019d2f8602ce0d1018071811020f511e0d0231cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e02400301018001032001031001030208020201f00f04380f0500,486)))) else (if page<21 then (if page<19 then (0x432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b026e2f8502bb6858050402a132200717014f07045b5b2d2f30a202ae0c10030c09081f180808123720130302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18040302060202040408030101bd12111f040332ac22019e251a0a07100109050b0101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f1822060230a302cb0e0130181012080230c001c00f280d0577100800,563) else (if page<20 then (0x1004020202023c03012c5b32ff01cf08090e1108025b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f301b8020632ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b0303040418030136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f85048a2010110500,421) else (0x3a10105039637020432fc7d0334040407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206022d2e32b141028d0a79030e360a030390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090510080132ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f08020711070903110c1b080201bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a76977201005025e04018d01f807112a02040f0503080d0201e32d34c7071148060301ef382801980721171110070a024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e030120043c110400,556))) else (if page<23 then (if page<22 then (0x39f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070201804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e090232f11b03d2123007071308010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e3130903080930070130a102cb3807180908111e1110100c023585064d2d3c0424070136ee042a030123060136e4010534d437041410140600,485) else (0x1b55b30fc02eb600711070918091f0c0130a302cb0e310a0e0908070a511e0c01019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0130a303a317086110060101e35b30a202ca2810071810090907071e3b0f025b30a402cb1f220e071108090707071403130a0d11130230fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e040814015b5b2d2d30a402ca010d12220e071108090707110d2a110107170131e120018503023288010431db047c030231df40037a040340107302040501329f035d20040231d90c0804030c1f7d0804329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a21806011130160700,516)) else (if page<24 then (0x28b01ff03020c110602028b01ff050c01100602081801c00303400103200202022f31970298271711380a0e421701060d0108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef039023030230a3018b01c03f0908100808022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a10190705022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e0301019d2eeb02f40109071808111f0a042eeb02f510180811120d0a0e610b0101f92f850204028f432eac02f279050201b52eef02f21069050202d12f8602da21070811100206070a27480e0102ea20204604022eef03b30203039023020303ad02043d04022ef002ae1c4603071004040709012606430f015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c30070133cd1051030232a738312804012eef03b3020302f0435d23180500,537) else (0x28f32cf7a7e07151b0702348101042f33d4019a03032001030810020230a102d843201f19060333950293202048070a100f0902020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e2018040234b377221628050132be0e0377392706012ef003a33737210501329118020333ae0612030333b80e6f030240010208200201348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d24108040301c01f1207071006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703107040071812071008022f8602a3101c018b1d2b0907190a00,514)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x1807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805010232cf01f807110e06025a33d77908100741070134af13018703022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b190900,401) else (if page<27 then (0x2d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03012e349a650a7207110d033d0a015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318051b0800,487) else (0x36da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010204023e030134d66b0407390501200103040838030120010304100202080830030101e430fd02ea1f21200711100f2c0b0102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c71820111306011010020101cf102003150c06012020040301018061021c03063807022d2d01cb309372026c100f09012c1a0a1703100104ac010230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601801c0300,495))) else (if page<29 then (0x2ed7028b655b040535af010735901d3c403f050435af3c4f300404338a02b0042c02085620080402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c57382006042e01b633c90c7207110f180a0a0335aa08380180040534a30608783705060434a30e77111215030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e07022c5c2d31d7018a483840201f050c102007202907091301308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030102043c030120010302083803012001030210020208083003013e0220030134e8437e0a080d23070201fe0109052211060201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d0304181f0800,534) else (if page<30 then (0x5b5c30fd02ca0e121f03020c0710120d075c30fd02ca0e121f28080a0707110d0d035c2d01b530a201d2780f111f190f120707110706023913015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f090137090102bd30a202ca200817190f080a0707180605023411010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d08012d01f830c301804f0208071f090f0b0201b543319742021c3007032d33e960220e0706020180601f0a0806290701018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c03f090810200800,680) else (0x40438030120100202020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070130a402ca1f204859060132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f4011072008025a025930a402ca201f190f120707110f0e025b5c30fd1a02b0020c121f053c07110d0239201100,446)))) else (if page<34 then (if page<32 then (0x33a74f0d0710310601028e31d901f00f21203c0c02220a0236da0c09030434e04d0190030536e3010603a40106039d010603990106039501060390080403210502039d0403101105022d33a802880910030501020405200c0136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca430607018f05010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c018271805042704141809670601270414180a66060131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b10104102802022f8602ca204704042f85018a01d0241d10071208032eea1b02ca10300a1e050d090331f0054a0a040340031518030726070203c401032540020120043c210400,484) else (if page<33 then (0x32ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b4010240010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106039e0106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c010238080202040425030030f35401a83807110721010e080b0c36240f00,379) else (0x329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050132ee01020c150f0c0a06090e720c0130bb02b81f02380771070133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f07022d5901f731e9070702212f010a0c04250e0201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa107613040133b209710303370920510612060130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d080431fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a206504280600,534))) else (if page<36 then (if page<35 then (0x1b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa0809101718060135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f09015c2d33f82810304807035c2d33f82b02047807420902018d01f90608090e2307022d33a901f80721050301f807120f040334d231780e0e0c21070235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e070707014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90180280400,481) else (0x34b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235b2721d030235d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040231d908780f040234b3010401e333d5027e040335aa070903022d35b0020334d8010333fe010331d9018702030134a93057040308010335b1010434a901860108040201e334ce090740050110010308023e030110010308043c030132ee103060040232ac018047183805012ef003bb0a0d1e32060133ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c20290400,385)) else (if page<37 then (0x40010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00e010938050101f00f020401fe01091820050131d76b3f030232c2132c030232c2142b0c0401338a01044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863022c0600,402) else (0x1f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e0a0a012f86028a019f08191f29070232f37c0708091818070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607020180403f03020408070131f32071030232840f280742050235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818082f0800,552))))) else (if page<44 then (if page<41 then (if page<39 then (0x1ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c6373007090501400808030134a220204838050301b532eb0f31192f110d1a0a06310c0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e1040115007012d592d32ab018f100849080401862d32ab018f0407339f1d1040110f09070201f00f03020438060132ac018047183105015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff0302041820300700,477) else (if page<40 then (0x1fe01111020050133019501b709172828083b160a0130a302cb3f181012261008130a01338b120e11070a5f070202b13f03070406010d1806130505070a100a0305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c0902019d2fac02e4180e05050a4d04360b00018001014201014001010a010101a50802014040020201c1370721210502780103380802020404020103da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820310400,456) else (0x338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090202cb0e0117190a070709190a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807111020360600,584))) else (if page<42 then (0x1fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d06022d35a4060816050301ff0e0a0c040333ef01021f02011a070234a20f31482105032d33a901ff080404348821780e011906035c2d33a901807818060435a3010633ab01072d33a901f807110504019907070a040433ab01ff080910050334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070235aa1818030333e76007190611060335a307020535a40621030432cf01f807110e020f070301ff081a0e080a0601400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a080201fe01110d0a19060201fe0111170811060231d901ff211a0630071008091703070d0135aa1030481e1d0205080135901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180604018a34a040480908100f1101370b0004b1010133b60180360300,540) else (if page<43 then (0x3af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030135ad020183030335aa1030030435aa202048113106010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a04042c2e2d31cb54307803241d040807220e110e110401f807070a070702041d09012d33a901f80721050333d4730711040434a0112f48090810070301ff050d0f0f1206012d33a901ff21010e0210080132f95506570402338c42061f3805025b01870233c90185080927080232f301830810200a370700,509) else (0x1f80703020c050231d9780d030301f807060b30050101875b30a201d1790e121f18101101071f290f0133a748071f04025a33e96007110e060233ef07031504035a34c9020633ef0106018732cf01f8071107070702338e07120e0a10050a0a0e08090806220f0130a102b301800838050201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435aa202048040435af7c07030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b030335af01830205018831bd1b02ce2c08381808090a0377060308040333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a0f060235a307080b0e050201ff030e030d05022d5b32b301ff0918203007090535a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040333d401f8071110011f070101f807030e13050201f80711070c1d06010199071020040233ef071f030301e332cf7a027c07110e11090233ab01ff030e020e060301ff03110d040334b201800870100f07020f110a01019d2f8502b3180830071811111718100d0231d72602b41118071811112f030d100d0132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a370600,572)))) else (if page<47 then (if page<45 then (0x328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f0331057040238080201040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a05022f32cf01970810311807033e0a0131f501880f084019070938090131f501882848071031070132c401800f10021f060235af7c07030e30380700,516) else (if page<46 then (0x56502144005000180010102043c030103f001020404380301040c02020808300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c9018803390601380101404002023c040201018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40763b0400,488) else (0x3c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30911801c02e1109070331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e48080126190a070709071208022f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091801470b01019d2fd502023801c003041f021e020711263a100132a7102831040101ff0302040830060110070220071107120e10290b012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c1020400700,602))) else (if page<49 then (if page<48 then (0x2e33fb081006591116080234d00105018732cf01ff11070719070134cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c030534881d018303045c32fc0185730705042d33a901f9030533d801857406040435ab027e0511050333d77106090805032d33a901f8070a0710070201990711020e050234a77c07070e0c17070101fb0411030301ff05030911050234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c06012d32ab335301ff0513095710250b0c0133ef071f030333d10197071104022f8502b3018040040334a506780e040434a70183071a040301ff0503190f050201f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e401300,513) else (0x32d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030101e301f631d9183867060140200202021e0202041c02021010600301202858030101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db2750191f070101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f19410800,456)) else (if page<50 then (0x338c080204339301402130050102db16014021062a07013384403703032f338c092807090f0a1509034031060228050135e2202f090721060101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a01802012001020801020210020160200202101002021008080301018004040301100e0202180802022d328402a70806425707031801030801030e0a0605040302060202592d33ba10610c180302470a00018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020160200202700103101002027c0408030133f006021d11050210100202100c020218080202180103080103040404030101d127020301e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306440800,404) else (0x101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050220010308020e030101b52e2d02a5308a01e0180711010e1807040d0f012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903032d339b010e050c1f050408103f0c032f8502cb3f28122606031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e30480600,434))))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then (0x3201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f50878030335b250300f040233cf06027e040335aa0104038c010432fd284f070905022d35b0020333fe010333cf010432f50187020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134b177070207051b070134b129073a040533c6380728120e110718090134a436020834a535073a0e11070711090130fc02d813483f050234f901032f33d47a030302eb25422010490600,435) else (if page<53 then (0x39a010202fd01021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a0102b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a3b4c0d00,465) else (0x31d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030102040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a0b0101f00e0109184e060003b201804d0300,434))) else (if page<55 then (0x80102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c025b319702c80711073110010e230b02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d101891010510600,395) else (if page<56 then (0x804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f8060111105606000180550200,387) else (0x45a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e025f090001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a09070132ce7b0e700601070e065e0a000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a05015b028d2eef02da210719100f0a27050c011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f07010a070709071206020a0e10080a2e060108021e590400,454)))) else (if page<60 then (if page<58 then (0x2b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d08010401dc041b0304020434043c0b0101e01f060338050301e01f060b040401ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a0132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a033818020301020b0a07090807120707220c020711070c050711181909021f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702bf1704055b319702c80e1138060301a001901f090f19100f0803011e0a0737080a070201b430bf02bf170a0741070302b00e010907090f070502b00e0a0709080729180903011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca6707010809060101e130ed5046019a100f0702080a0731995046019a1f0702010304161a05221108601100,626) else (if page<59 then (0x3970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030101b534a5047720050102021c030101cd2ed803b21f040235ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b2d013f600a00,446) else (0x35aa0104039407010804011004020202020469040002e9205903010382010534a238073a040334da072812040331e01018080b06110e0a0e0a0201b730a202ca201f190f120707110b0130a201d17920380f120707070a680c0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd0180030135a406021304012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b0c02640400,379))) else (if page<62 then (if page<61 then (0x18833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f080135b1010433ce10020334b1094003025d34b8202004025c31d701f00e061c200739090135ba60020201e333de401920050101e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f060135b208480302019d31d93003032e01e033ac03040328203f0401019d32890f2030050133d70277030233a7010332d451020332fa2b4f03023289202f10040135b2082850040235b23020300f050108020e03010804020202020c030131d908483609050101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f0840210708690b00,443) else (0x34a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b0001800101020602770400018001010402060301040102023e3c02040204070108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e333d70180700400,422)) else (if page<63 then (0x1b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c060119073a0e04011c03c9020232e1038b3e030232e102ca0e0109180f0908101f0b0232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c40780900,500) else (0x2f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050704019d2fa002d70a0f070a1002030a0b032f8551600208018f10111f020f17080d03029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c0918202a08012eef039d022604012eef02da40080402010202350b0423070101c0300807040201c0010538060121040102cb26190908101a07013f05050711050328170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020031d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d0500,507))))) else (if page<70 then (if page<67 then (if page<65 then (0x198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e020807050301f10703042105020804030d090204251c09020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b707231706040402a103240414071208070a0301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f100f090101870800,530) else (if page<66 then (0x2ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e0100807410101870b00,442) else (0x1f00807030213060231d802cb0e010907061208055538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201c31a020501bd0a160a180503019f1038030401af1120070a050331df1018080b0608090803019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f0304180217030409100f08110504281703070717060330a102ca09071118071810090302ac22370304080f041d040402d9082003052f8502cb260a0f1106050708090729050609100f11081006042eea1b02ca0f013018070502e1200206270745400801920402071118071107090f042f8502cb0f1c1411080807080a01870c00,513))) else (if page<68 then (0x609060b1e05042101fd020903130220051701060c0201cf080a1a04030a070705070503018901c10102050601111305072103040e0202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504041b1b680401d317020c08040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f03150a01870700,527) else (if page<69 then (0x32a101df1903042f8502cb0e01301106042f8602cb180e19070a070401c031020502d9210205073012030501cd01db02060e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a6180228040502cc0215271105051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f01081818070307050606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a061201870800,402) else (0x338701d00205019f29020501c31c1103045401a803180407030c0c0920040604019d2fa1018801a80e01211602080a03070402a5030701c107073b04040a0e02080712060401f2010701c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e06021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c907082907101201870800,485)))) else (if page<73 then (if page<71 then (0x1c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d080707032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df1108072201870900,504) else (if page<72 then (0x319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c03802041807080429050402ad180513280504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e0702018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820100f030601880b00,576) else (0x200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f1003050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a507111028072101880800,447))) else (if page<75 then (if page<74 then (0x1c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400202018d0400,414) else (0x1fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802018f0900,451)) else (if page<76 then (0x2f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c907181819050331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f327080403302004100801910600,428) else (0x2d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f0302031040070120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd40020220200202018731fa020330a1010401f72eac038a102001910600,410)))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then (0x5b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb28170321040301960800600101080102044002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d438040301950500,407) else (if page<79 then (0x20e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a2003022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d7101811072901980700,470) else (0x1b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801103001990600,388))) else (if page<81 then (0x1fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511019b0500,425) else (if page<82 then (0x40c3003012f850104432eac02ea0303202020030140021e030140041c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c20040402cb0e010919020c11070901a00b001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f05040810019e0700,469) else (0x2ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c030120080202040438030120100202020e3001a10400,395)))) else (if page<86 then (if page<84 then (0x20e020132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f1101a60800,401) else (if page<85 then (0x2b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090e01a90700,414) else (0x1f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac0400,418))) else (if page<88 then (if page<87 then (0x206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f09031605035b32b101f00f091801021d09017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e0201af0300,498) else (0x1010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070901b10500,426)) else (if page<89 then (0x4f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e0221070108010302202001b70400,484) else (0x2043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b1e0201ba0a00,479))))) else (if page<96 then (if page<93 then (if page<91 then (0x1e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c00700,383) else (if page<92 then (0x1f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e02021801030808020208060201c70400,327) else (0x2b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d01cc0600,347))) else (if page<94 then (0x1fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b01d40600,365) else (if page<95 then (0x8020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df0400,307) else (0x1f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed0400,295)))) else (if page<99 then (if page<97 then (0x1c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c9010101c602bf020035a0010101e2010101d9010101d6010101d1010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5029b0200,282) else (if page<98 then (0x1970101019302f10200019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001ad010101a9010101a602df020001bb010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc02c90200,282) else (0x1870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b02f10200,282))) else (if page<101 then (if page<100 then (0x5703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c03990200,247) else (0x3401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c03c50200,218)) else (if page<102 then (0x4133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013703ed0200,239) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c102004134810200,136)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6558 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6558, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨295,0x6c8b3a224b0e005201e00c105f02dc15209804381c40d006102c0124088018,20,0x176042b0244812701f432840068c3d330e660ccbe950c0bd465dca7b85e532f46614cc4198d⟩,
⟨295,0x1b22064030410e07903401840b4049,46,0x10d8fbe333a3d0009398f931dc28b0b009676198a43dc2a705e70418370011f91691c1c28f02f48a4d0c4c2c402ad01f9198865e8cc29988331a32f8cc9198a330e660ccbe82251f8e08986638ef81df23be87cc800d⟩,
⟨69,0x6eab58e0f007002000f207203401840b604900f006c032005,16,0x23809a4bfc17f030d661a4022869819423d000080cbe1b9e18981aa8083⟩,
⟨295,0xd91032018208703c81a00c2049,40,0x1ab0327467e05a21bcc17c802f011c312261bcc2117fc333a01141aa86260cfc1a7c2e80127198e3d98cc3998332fa089465f0083001a3e6433313e91df465e8cc29988331a3f1c77c8ef8⟩,
⟨295,0x6c881900c104381e40d0061,59,0x2e447ff91691b1429003ba0d180b08162c69286ad0a8e14a06df007925be1d6c28a016205bc2bd0bfd186d311e623056c0c96333a14603130114164638386f585eb11101f5c5a217751c465954cbb08f832fa661c10a8c93192a049c0068f990ccc30f477d1988331a3f1c77c8ef8⟩,
⟨295,0x36440c8060821c0f2068,33,0x6710a8e1ab416f025905ae01101060dbe1b6418f01aa8626022808f02f58e2332ec65f464a99832eec661c7528ea3024e3be00080083001a3e643330efa⟩,
⟨505,0x364624b04001e40d006102d0124070005,22,0x67f0d581936327410a0c6d14823b105448edf1f842b3856d8ae815d661087ae8de6197c6244cce9995⟩,
⟨533,0x1b23ce8092c2000c105e02a013208703c81dc0d006102d012406c028,40,0x27d451408068a1410963830c62130e31f22e60843146b091211681a9836c00cc3b10636821432ea328c9d317752caa65d8041800d27d230f4c21199d332a32f832e13b41e863ab07ae8f72⟩,
⟨550,0x6a7737424b08003f41ec0f1076039c1b80d406082dc1320870308144092036,32,0x1a9a4128ba7900626386308c8d98f231e228a89a895dd2cc65cec5dc91a72e4050602458d56194a13e064e8d8a27d230f49da0a412cd443c8cc4116d⟩,
⟨550,0x1a6fcdd092c29010007e83d81e20ec07383701820b704c821c0d006102d0160092036,24,0x318463c88e90a2a26a25774b318bb909160d4c1b60063044c45b4041800d187a4ed0b3510f21b803690cc41985⟩,
⟨3268,0x36479ba12584001fa0e006082a013208703c81dc0d006102d012406c028,33,0xc9d1ab0085067f0c6d1de43b94113022e048234b871a0da404446668cc41986330a212844082152cd43f087cd800d30846674cca8cbe1e863ab07b90a41⟩,
⟨3269,0x364624b08003801820a804c821c10007903401840b4049,29,0x1014209663001280ba1042a4e98bba965532ec220444382231f7c331070493e9187a3d0c7560de6197c6244cce9995149a22d80fc800d⟩,
⟨3271,0x674049610007c03c41c00c806082a4132087,13,0x16cf222c6490bac1749174244f89d317752caa4fa461e94fb⟩,
⟨2557,0x6c8f4dd9d112584001820a904c821c0f20770340184092036,18,0x330ec406be31b42408214177e27f451e000d187a6108cce9995197c3d0c7560f5d⟩,
⟨3596,0x4961fc0e006682000fd0760304160099,8,0x271251aca0b966a174e4ed061e93e9⟩,
⟨2557,0x4001900c104c821c10007903401840b4049,37,0xfbe04463830c7e196131886394c7198e2045c45041208f361b485f4cccd1988330c66144fe8cc729f633147cd8f991e863ab06f30cbe31226674cca8a4d03f2049c77d000d⟩,
⟨2557,0x1900c104c821c10007903401840b4049,56,0x18cc5c605b70cfc1c5c19e02268d710ee619d46b082763070603c1a98d901b1e08e0104820d00cc085010d8ef21da432886590fbe1f885a6cb4e09fd1482293458801f90020020c0068f990ccc30f477d184230de628c32e0f431d583d746f30cbe31226674cca8127⟩,
⟨2557,0xc8060826410e08003c81a00c2049,24,0x1dbe3b105740aa3149a290467e8d581936327434c069f13fa3d746f30f990ccc3be8c379891333a66540938cbe⟩,
⟨3269,0x1b23d63e740496100078830415009904381f80f807903b81c80b405802a0140092037,47,0x59c4afa174f2bca176ccb58d8e1f3a2e605cf1080210c116858f007a06a60db0bd1189600cc3b886cf8d931d882a445518f720106003461e9842333a19709da0fc42cd43ef8cca997632e45954bba8b44274c6614cc40da4⟩,
⟨3269,0x6c8f58f9d012584001820a804c821c0fc07c03c81a00c205a02a0124070037,42,0x2f0d1800f45c1098815b132965c88c7e0d552f3251b8cc18d9f110e220c62f8c6203783bcc5650cc5330a66206d2182027683d0c7560fc41f7c2b98c489972274c08506519842333a66540068cbe⟩,
⟨3269,0x3647ac7ce8092c2000c1054026410e07e03e01e40d006102d0124070037,33,0x15e5262a41e85cc1086091211681a986c0068c06081060cc532ea328c9d317752caa65d8041800d187a6108cce8cbe0cb84ed07a18eac1f8859a87df1995⟩,
⟨3832,0xd91eb233a224b08003fc1fa0f107003041700a803c81c80d006102480dc030005,23,0x3290b8a80661a303b102de89db00bc06f01c6835611026614cc4008330406108cce9995197c59a8cc1997d⟩,
⟨3269,0xd91eb1c4960e006082a013208704081e40d006102d0124070037,57,0xbb32b806300c6111d221e65cec9a89405282e5a4cb878bb91e3c34642458209330a0d4c1b60ec4110221fc1a30a85039008306df0dc01af234b871a0da404443be06628f9b010600349f48c3d308419709da0f431d583f1c7e20eaf2cd43ef87570ae6197c6244cce9995⟩,
⟨3833,0x375626612582040f207203401840b40540280124010005,11,0x356062e8cfe00cc01787578eae04286108cce8cbe⟩,
⟨4414,0x1babce809984960f106082a013208704081e40e406803081680a8049,20,0x262a4218235807a00ec0d4c77c998533103690041800d1f883abc7df0eae2eea4e986518fc7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨533,0x6c8f3a024b06082a013208704081e40d006102d0124070036,22,0x3b0215068c2b9c1060dbe227c328c00698421e863ab07e3966a1f7c3ab85730cbe31226674cca8a41⟩,
⟨6294,0x37579d1133092c15008103c81c80d006102d0150092005,16,0x1ab0327467f0ef900bc0d584409985331036900419842333a32f87578eae⟩,
⟨533,0x6c8f58e24b070030415009904382040f20680308168092038,23,0x331043f8076068c35e4573821c041836f8c4b02151482331400698421f8e3ef87570ae6197c6244cce9995⟩,
⟨3236,0x3591a9b12584001fe0fd07883801820b004c81840a2049,11,0x5c546520d180916326c27c13b42cd465e8cc29988⟩,
⟨3268,0x6c8f53624b07882e01600a904382040f207203401840b40540280124080008,24,0x2e0852e86aa8ef322d22efcb8a8c5d1d88579468c00661df201787e38fbe1d5c369010a1842333a66540068cbe⟩,
⟨3236,0x32018209904381e40d006102d0150092038,44,0x2d9e649088a8bb328dc5d60bb89749091612041a98cc4194865e8cc299881b48020c0068c3d27683f107578fbe1d5c2b9865f1891333a6654a7d998332fa331c10a8cc61f8e27f47a18eac024e3be87cc8f9b⟩,
⟨3269,0xd37092c2000fd07883b01b80c1054826410e010,9,0x169317725f28245848132f430f49da166a⟩,
⟨3833,0x6c8f4de0ff07b03c41c80c605802a4132087,9,0x18e729904504bd8153322d46668bcd9986⟩,
⟨533,0x1900c104c821c0f20680308168092038,43,0x82478f0ec4198a31b477c835318dc0d1810a117b1ee435e471a0ae7043808306df0ca429f608545730083001a3e6477d18423122667465f13b41e863ab06630fc71f883abcb350fbe1d5c27f4cca8127⟩,
⟨3236,0xdd5899849607e03e01840a2049,4,0x19fc356064d8c9d⟩,
⟨2998,0x1babd63892c1e20c1054026410e08103c81a00c205a02a012406c028,36,0x26365a289a38f602f5058045078a1431e051b85d60ba1176c57d0879113e274c5dd4b2a9972110e212c4409985331036909f48c3d27683f1c7e20eaf2cd43ef87570a41⟩,
⟨3269,0x66884cc24b08003fc1fa0f107703b01c00c105c0280030010,6,0x98a946909121168cba966a⟩,
⟨550,0x6c8f58e24b070030415009904382040f207403401840b404901b00a0048014,50,0x113160911022128cbb0cc52f325f28b498f1e041259847620bb92e44317c24597181ab00d4c71a0cfe00320870119020c1b7a2ed843f8083187a19709da0f431d583f1c7e2166a1f7c028010a0ca414823ab87579842333a66540068cbe⟩,
⟨2998,0x6c8c2000ff06082f01700b7054821c0e0040,7,0x45d45e10f362be82efca7d8f43⟩,
⟨533,0xc8060826410e07903401840b4049,44,0x2224122c79b03532fa6018ccc30a3b16282ed866394fb044c329052088b6149a2c40403855a042a3e6c041800d1f3230f477d19943084667465f13b41e863ab06630fc71f883abcb350fbe1d5c27f4cca8127⟩,
⟨550,0x6c8c4ce079034016009203801b80a4010005,8,0x15940c7c0de019430406244cce9995⟩,
⟨3269,0x66e8496100068030417c0bc04c821c0b6010,15,0x3fd0962104b1770122435604771c4430f49da0e210db619f89f48666⟩,
⟨500,0x19bb12584a015007902480e806e005,4,0x34624ac0fa087f⟩,
⟨2347,0x1babcdd092c2000c104c821c0fc07c030816c0a2049,9,0x15f42bca331465204f81b143f10b350fbe⟩,
⟨541,0xd91eb273a224b08003c41900c105c02a014007e03e01e40e406803081700a004901c00dc010005,43,0x59c4cb3171d2c0263e410e97222bca2ee0b438d5619fc204003599851ab027cc4408c5f150a20c455180891d9a045c033034600bc3e6cc10182a31223f1005002143084667465f0bb92cd43ef8cca8c3d⟩,
⟨2347,0x3201820a804c821c0f20680308124070037,56,0x7ce34649870ff428dc66149620881091201e403b0353043a1f203f20771014024ac3560e2203e83be0041800d1f326080c21184f30de667465f065c27683d0c7560fc71f883abc7df0eae13fa66540938e181c42388c36d869c0d2e1a7433f068e042a19989f48efa⟩,
⟨3270,0xd91899849607e03e01e40e40680308124010005,12,0x18be35607620cfe00cc017810a0ca430846674cca8cbe⟩,
⟨2347,0x1900c1054026410e0790340184092038,39,0x3314afa13151094122403b0353198c38883ec0771194829044958f9b010600347cc986f333a32f87a18eac1f8e3f10757966a1f7c3ab84fe9995024e3860711869c0d3a08543330efa⟩,
⟨3833,0xd91892c2000e006d030415209904381f80f806102f01700b0049,23,0x54c088b0f36324e2ecc88907990fc81dc465215e5176c53ec61e986f333a4ed07a18eac1f8859a87df1995⟩,
⟨533,0x64030413208703c81a00c2049,37,0x1315091233141a98e222be8331843f884a148222d8526892b1df21a7434e0e231c42386010a966a1f7c3f107570eaf1f8e27f47a18eac010600347cc86661df466540938cbe⟩,
⟨2347,0x1b23cdd65d849610007e83701b40d406683201820ba05c02dc13a0610288130092018,12,0x1a122eb0b8a924825fc2edc7a1848908b0328427c0c3d⟩,
⟨2347,0x36479d1cdd092c2000dc06d03341900c105c02dc15009d04c01dc0e806803081680b004c02480a0030005,32,0x1a123c785d602091dc4492043904581d880d5c1a98c6d00c608504958083187a61087ae85ea32ee17947df0223333a66546e0020c1b486620cc28881⟩,
⟨297,0x364624b07003201820a804c02000f20680308168092005,56,0x269648a491c18cf108234244908f1e04123b88769124810e4177c7e201291e865a7cb4d892b0b5809041060dc01a5c1b7471a166a1b4808887df19883300088ccc28b25110221282f285c132ee2c4445b0a4d0c4c2c545880e0903f208946f30f9b31226674cca8cbe⟩,
⟨2347,0xd91892c1c00c1054026010207903901a00c205a028812406e005,22,0x77c19762bd017acaf28222070832906bc87be1f36020cbfe199d1f8e3f107578fbe1d5c66547a18ea9⟩,
⟨2557,0x6c8c49608103c81a00c204901c00dc052005,11,0x898663035601063abc7570ae6197c6244cce9995⟩,
⟨522,0x6c8c4960e0064030415009803c81a00c205a02480e006e005,45,0xd020ffc4c389240a850b5809046df0dc01a5c1b7471a08721b4808881ab80750bca6620105006302d66614cbb888110fe27f410a021912563e6c04198421f8e3d0c754966a1f7c3ab80948ae6197c6244cce9995⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨522,0x1900c1054021c0f20680308168092038,40,0x28d63fd0af405e9262a21c82ef85e5109421fc1ab807300ec0db010c8cc6194829041050ae601064fa4c48999d197c3f1c7e20eaf1e863aa4b350fbe1d5c04a410a8efa1f320034cca8127⟩,
⟨297,0xc806082a010e07903401840b4049,45,0xff417704c54439045806ae0d4c1b615f400c6212844085e5194865d843f8a410bd62c4445b0a4d0c4c2c54105166a1e863ef87e20ea91d5c3abc7e38129010600347cc93e9187a3be8c21199d332a049c65f0215⟩,
⟨522,0x6c8f58f9bb133092c2000e005c02c015208804381f80f807903801840b4049,20,0x2e30569867f18e7048234b88110da404443cd8cc417cf330a65eccbd0f9b001a6674cca8f43⟩,
⟨522,0x1b2312583801820a904c021c0f20680308168092038,38,0x98a90b006b211602f285e932ee0828cc3998332fa01cc1a9836c0432331865215e5176c53ecb350f431f7c3aa47570fc71f8807e45730adb0106003461e9891333a665465f150c⟩,
⟨537,0x37ae07c03801b40d006603081600ac04902200e4010005,13,0x1876121c60e02020276068400641a2005e002061082ad0807⟩,
⟨2347,0x6c8f58e26612584001d80b805802a411008703801840a2049,8,0x203e3cd079b14052f9832946c513e9⟩,
⟨3269,0xd91e6e849610007883041520980438124030009,19,0x3cd88110b9d31c842c05d9835908b017942f49977187a54307a994fb06d80d4c041800d⟩,
⟨537,0x10007e83c41900c104382000fe07903401840b4049,78,0x92a129d1a0e537c97b144f28d6505cb538a1a329463f0c6d196132266400c8698ee31c86394c7318e331c4370068c90221b4834b871a153333105f3c34b179b330a28eccbd997a198a24ac1b602191e3c08241068ee21de43b48659000d0ccc4fa4a860b1014822934cc3998332fa65d82f5862604143be87cc82151ee4379865f1891333a66540938fc22cd43d4ca7d8129⟩,
⟨537,0x8003f41e20c8060821c10007903401840b4049,27,0x28ec6628bb6198c3f1010c8f53001a30f4a860626148229341050129042a3be87cc8f5d1bcc32f8c48999d332a049c7e1166a⟩,
⟨2347,0x19ba12584001900c105e02a413008703c81c40cc05a02480e4020009,23,0x16f85838a3c100063905d992e928c80d6422c05c10bd265dc041800d187a54304038a4d32ec17ac313036c⟩,
⟨2048,0xd37892c2000c806082f01600a9050022010e07903881980b4024,6,0xc7218fb100051aca32150c⟩,
⟨3832,0x9981c007f03b817c098047,3,0x33f071e0c6a⟩,
⟨2048,0x19bb12584001fa0ec06e03201820a9050022010e07903881980b4024,9,0x140511085de0400146427d223e0b35197a⟩,
⟨537,0x4001fa0c8060821c10007903401840b4049,46,0x67f0ef818d41dd03f208001c681a58cbd092b06d83c7807d0066041208d41068ec418da31a410a0ca11e860864b350fc2001a1998c21186f100e2c405208a4d041404a410a8efa1f323d746f30cbe31226674cca8127⟩,
⟨1686,0x36479ba12584001e20c105b82c015209804381e40ee068030812406c018,17,0xec418da019810a04f808b0286c662800d30846674cca8cbe1eba17a45df8c3d⟩,
⟨537,0x2000c8060821c10007903401840b4049,33,0xc6d1d8808501160ca11e861a5844285e5147865e81118fbe04320034c2108f8149a65d82f58626041404a477d0f99042a3d746f30cbe31226674cca8127⟩,
⟨1686,0xd91892c2020f106082a413008703c81dc0d006102d012406c018,42,0xc72109508b04c38863953706b20d4c68c1799177e17942f4997700cc08e07710da4147865e87690ca20436088c7e20fbe29f65a70b4d8083001a4fa461e9842333a665465f0a41330665f4cbb05eb⟩,
⟨2048,0x1a6ece883b01780ba05802a413a09104380e806c02c,9,0x18e4246a491c86114a32a8c253047f0a3c⟩,
⟨2347,0x33740ec07203701900c105e02a413008703c81c40d006603081680980360160084038018,31,0x4d2c85f922931ce633c6848dc0249036908b5025133105e6ccc2880025d216b03e685e50b8217a4cbb800d1df46674cca81272a1865d82f587e4⟩,
⟨3833,0x19bb133092c1b60cd05e02e81600a905002601220870368174058018,13,0x10582494528c98609102e3066007180b25283017009f48f1e⟩,
⟨3833,0x6eaf37624b08083f419a0c105d02c01520a004c024411008703c81dc0da05d02d00d8058018,19,0x48d4a51954f249851b07fb98fb140a383c77c93e92a18290478f166a14766620cc2997a⟩,
⟨2565,0x1babcdd892c2020fd06683041740b0054826011008703c81dc0da06102e816806c02c0108070030010,23,0x48d492a14a3122066005928a050cf6383c2d285ab0f98122477c866627d23c78b3507e414766620cc2997a⟩,
⟨2565,0xdd5e6ec49610107e83341820b0054826011008703c81dc0da06102e816806c02c0108070030010,10,0xc7818fb1434519c50293e92a183dc83f20a3b⟩,
⟨537,0xc8060821c10007903401840b4049,58,0x4a5898208da213c4ed8a0504a26614cbd092b1c681dd06b886751df03f10b4f966a06d8248478f00fa1f7c01981048235041a08a87710ec418da08506508f430d2c08647ae8de6001a1998c21186f31086244cce9995197c23e05880626148229341050129042a049c77d0f99⟩,
⟨297,0x64030410e07903401840b4049,35,0x33140318a3b16282ed8b350f431f7c32907e20ea91d5c3abc7e3821932ec29042f58a4d0c4c0828a8601291f3600347cc8c3d1df46650c21199d332a049c65f0215⟩,
⟨522,0x1780b004601c00c8054026c13008003c81a00c205b0248070036005,19,0x168816903550c4c045067e05a61ab01f6064d8c9d0d0c1a606f30f9b010632f834f867e⟩,
⟨537,0x1bab12582a013008103c81840a204901d0078038005,14,0x2d3038403e8290465207be010619989f497fc304066747578eae⟩,
⟨541,0x1b23ce8892c2000f106403041500a003f01f00f207203401840b805002480e0032005,19,0x6620cc2821d1102067c2ca82d22ff86080cce9995197c045052095e82bca33181aa8083⟩,
⟨541,0xd91e74449610007883201820a805001f80f807903901a00c205c0280124032005,2,0x313021d⟩,
⟨522,0x1b2312583801900c105402600f2068030816c092005,28,0x43a16983ec07e40ee208647a18ea91d5c3abc7e3820a1f365ff0c379891333a665465f0e181c461b6c34e069d0cfc1a3833313e9⟩,
⟨537,0x1b2307002000f2068030816c09201b,19,0x3b7c7620ae8154629345208cfc1ab0326c64e86981bcc61bcc48999d332a32f870c069f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨297,0x32018208703c81a00c2049,47,0x4c547fa048928d616942e787e400e60d4c1b60771198c3290af28bb629f659a87a18fbe1f883aa47570eaf1f8e0864a86020a0cfc1a7434e06db1c4238600948215197c020c0068f990ccc4fa461e8efa30de6674cca8127⟩,
⟨522,0x80032018209904382000f206803081680b0038,26,0x50a15f4175a29005e30ba419262a24cc40fc4159c2be856d8f99187a3be80948f431d583d747b90de631226674cca8127⟩,
⟨522,0x7e83201820a804c821c10007903401840b4058,46,0x915943424a84fa8120954e28a0632cc620da4142863e8c7c998817644e98bba965532fc324c42588871102220844188b6149a0828b4d966a001a3e649f48c3d1df4325009493b41e863ab07b90de631226674cca8127⟩,
⟨522,0x3201820a804c821c10007903401840b4058,33,0xa14176a57d0b4e0fc41da409006d21988274c324c42588871102220c45b0a4d1f7c2bac1050f721bcc003461e8efa31226674cca8c9402523d0c7560127⟩,
⟨533,0x69b02300a804c01840b0005,3,0x750441997d⟩,
⟨541,0xd91832015009804001e40d006102d0160090005,16,0x110265d845b05eb15b21958cc40c93042a5ff0c48999d332a3250cc38c95⟩,
⟨541,0x6c8c1900a804c02000f20680308168090005,8,0x32fa324ccbb19880bd637b0328821d⟩,
⟨522,0xc806082a010e08003c81a00c205a,42,0x27800e2091240145208aa62732404c2ed8b0115fa65d445b177532ec220c5e30ba432fa324ccc40dec1bd238147a1820a1d584ed032e021d1f36003461e8efa30406244cce9995024e661c64a8129⟩,
⟨541,0x1a9c094032015006802400dc022005,5,0x32a09e0220c0380c93⟩,
⟨1133,0x1b2303c81a00b805802a80e006e005,11,0x3b10551821115ce153008c0dbe15cc6244cce9995⟩,
⟨1686,0x9984960ff07e81840a2011,4,0x1a38356027f8501⟩,
⟨1982,0x19d012584001a00c1050026410e010,7,0x4218244845a32ea5dd4cbb065c⟩,
⟨2008,0x1a9cce8092c25010007f83f41f00f107003201820b005402801320870340120070037,33,0x13ec214457bc80695f42bca5d3cb6793152100176c24487be16020874649800d0cb865d4cbb18c032482e849f496552eea30f4c6818c432cc63e4a3713b4⟩,
⟨2008,0x33a00c806082c01500a004c821c0f20680308168070037,59,0xdb000c91d2033410349a88ed41a12598c6288e2d1c685c54ccd10f308da090411901181b7c37007ad174e1b485f40cc407d831fc6300a370ba11f3600347cc93e9304004a47e20eaf15cc37d4c48999d177259a87df0eae332a3f1c61e93b41e863aa4105012732e45954bba8efa⟩,
⟨2008,0x19d006403041500a004c821c0f20680308168070037,18,0x6f045a110e276c3ec1976001a3be8c10199d332a32500948f431d520828093865c⟩,
⟨2008,0x6403041500a004c821c0f20680308168070037,54,0x67f15e52e3043b8b8218f028d22e84ae190f3280a5774b9d97992f445c3cb3194171c5a38d0b8a846d048208c86df0dc01b485f40cc40c9332fa1f605dc800d1f324fa461e8efa333a32500948fc71bea3f107578f431d5259a87df0eae0414665409393b4⟩,
⟨2347,0x34dc24b09403041500a104c81a0070005,7,0x37844085bc274c122ccbd065c⟩,
⟨2565,0x69b33a024b09404001fe0fd07c03801900c105802a014009904381a0070036,19,0x2850ba896cf202057d02ed8a4016021970c60192417424fa4b2a9775187a63e8a3713b4⟩,
⟨2565,0xce803201820b0054026410e07903401840b4038,37,0x14692e085c88b8c17151a3809041190dbe1b4866206498a051f363e647e38df51f883abc7a18ea92cd43ef8757020a276829043ec092b192804a4c10199d332a049c77d000d⟩,
⟨2565,0x67401900c1054026410e07903401840b4038,18,0x6f045a110e276c5029976001a3be8c10199d332a32500948f431d520828093865c⟩,
⟨2008,0x1900c1054026410e07903401840b4038,33,0xae71b7c3dc86d20a1417706620afa0c93147865f450287d81256003461e8efa30406244cce8c9402523f1c6fa8fc41d5e59a87df0eae0414665409393b4⟩,
⟨2008,0xc806082a013208703c81a00c205a,29,0x160114285d38cc415f428dc4e98cb90c931096221c4408883116c29343ec13b41df432500948fc41d5e3ef875719951e863aa41050127⟩,
⟨1984,0x1b23d64e9b84960cd064030415009804081e40d006102a80e006e005,39,0x3408ad91248261c04a8ae185ac026e074877387c00dba38d04408aa308da07d8bfe197732f43f1cb350dc0046466687ad17d01ed05c547df0eae1e863aa45739891333a66546fa8dbe⟩,
⟨2565,0x34dd9d012584602000f107703b01a00c1054026010e06102c0154070036,14,0x7fe95e82b744b7c1b6084b110e1224cba833c03a803d4cbb000d⟩,
⟨1944,0x3201820a804c021c10207903401840aa038,49,0x458026e03983cc14692b8605b8af401d303a4065051e0881140a5c10b9117181a3829043e00666187a3be8cbd0c941f8e3f10757966a1ed066201190dbe2e2a09047cc8c93042a37d4bfe199d001a04a47df0eae332a3d0c7548127⟩,
⟨522,0x64030415008703c81a00c205a,20,0x32ec22042f588b60c4c1e606d21988192608543ec0df504140034bfe199d332a049c64a0129⟩,
⟨1944,0x33a00c8060826410e07903401840b4038,26,0x9c38de91c0a2baccba169b1f8e65d466393a62eea5954cbb0f9b1f324fa477d1995330e325409494fb1e863ab0093820a⟩,
⟨1944,0xc8060826410e07903401840b4038,34,0x70618fc32c26310c7298e331c45c547df102204823ab87e395371b482be8be81988192665f43cc000d1f323be8cce99950252543082794fb1e863ab0093820a⟩,
⟨1984,0x1a6c0548264080036,2,0x5200ba6⟩,
⟨2008,0x1ac9ce809984960f1064030415209904381e40c205a,10,0x24490830a1865d466393a632ec3e6c7cc97d0⟩,
⟨1944,0x64030413208703c81a00c205a,51,0x5c60ad30d1b0a184fb09c9848b201a27dcc6118c431dc639cc7318e2162840883ec0241046454dc6d20dec2fa0662064987c014822934588079829f63d0c8278eac1f3600347cc93e9187a3be8cca1891333a6654093997a192804a4a86020a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2008,0xd91eb1f3a024b07482a40f207203401840b4037010006402e005,14,0x79b0ea91b3e2a2409706ad0b080508bfe1891333a6654cb90651⟩,
⟨2008,0x6c8f58fa6ece8092c1c00c1054826010e07903401840b4038,49,0x17f104d036402d08774159c2bc07548f43262a29043ec101d31f463906c5146e03f0120896f969f08d612247e20fbe0eb803d45730adb0cae145032881140bd665d43eb965532ec00400068666187a5ff0c379891333a665447c150c⟩,
⟨2008,0x64030410e07903401840b4038,48,0x298445a88d38ee52e302a8c67f0a3c2bca2ed87b9166a2e2a2b9c63e0f431f7c3f1012082321b7c3aa47570eaf1f8e36906f60afa1ed06620649997d0fb000347cc8c3d1df46244cce9995024e3250cc38c95025254301050798⟩,
⟨2565,0x1b23d4ee6e849610007903c41c00c105b82c015209804b021c0f207403401840b005501e00d8048018,36,0x329a1ff85140c511de43dc83bd86f31bcc1c447578fc4176c50b42d605a6018a11603f20a1b2a6e3d4c33313e9187a61bcc4899772a1817a48b4998804820034cce9995⟩,
⟨2810,0xd37092c2e011008003d81e40c105b82a414009804b021c100071034018406c018,26,0x49880d62b06141051604890b6c1f34c7805be175e003461e950c0bd217a8cbb8b240b8253dc2f2997a32f865d82f59169⟩,
⟨2565,0x6c8f53ba6e12584001e40e006082dc15209804b021c0f207403401840b005501e00d8048018,31,0x10e42d300a30ee8031428204e508b01f9057d0f721bc83aa47a18a05001a19989f497ef30de6210c48999d332a1704a7b85e532f465d82f59988⟩,
⟨2810,0x364610107883040f207703081600aa005,8,0x1da409007e20fbe2d385a6ccce9995⟩,
⟨1105,0xdd5eb274dc24b08083f41e00e0064030415209804b021c0e206102c00f006c018,18,0x38885a60ee83f10062850409825a7c228800d0ccc4fa4c37999d32f465d82f58fc7⟩,
⟨522,0x32018208703c81a00c205a,77,0x1770b581f909270bb0246a63ecc780a2c12222428b3b09241e3c3f10a528b4f1de45e647160b5402263ef82288f4315f43dc86f30fc7140a43dcba70da41bd8378c7b4198822d2324ccbf8b1432fa2c1c70794f7164865d82e085e90bca17ac52686261620201c584055a0fb01e60a86020a1f3600347cc93e9187a3be8cca1891313a6674cca812732ee65e864a0129⟩,
⟨1105,0x1b23d37092c2000f2060826410e07903401840b6029,45,0x126c20cc57d09a38e1e1f88401880690f215b657947028f9d31a0404c7fa18fa31f263003538ba1187a6654710869f116c117c97c06ac0cfc1b6c9da104b09120398347066627d238600068e231c4465e87a18eac⟩,
⟨1105,0x64030413208703c81a00c2029,44,0x31803fdc8ed90f21f3a381451e0a4111665a6c5530fc708a23d0c8258eac332a388434f97d03310324ccbe88b608be4be024480e60d1c386000681271c44388c356067e27d2199836d820a1df465e864a0129⟩,
⟨1105,0x32018208703c81a00c2029,42,0x5ca1067106e3f10498805115b63d0c0a603540ca207582e8045125f0117c24480e6116c020c0068c3d30406674cca81271c303888cbe0e2316481ab033f06db32f43250094868e041419989f48efa⟩,
⟨1944,0x1b50d91e9bb3a224b06d03041740b0054826410e07903901a00c2048,19,0x27dc7011389318863b851e18e2154c450489e8c7c1e863ab09f48c3d31226674cca997d⟩,
⟨2008,0x6b2737424b054826011208703081600a8037,6,0x3e682aa20980db0041800d⟩,
⟨2227,0x337411806082840f205800f0070032005,3,0x2d822f87e4⟩,
⟨2008,0x1b23d64e9bb3a224b08003681740b0054828013008703c81c80c205802a0120080037,10,0x54f0ea92a6e31f05c487d81f3665e8cbe97d0⟩,
⟨297,0x1900c104381e40d0061,52,0xbe435f47548bb6147829043ec08b32d3e59a87e20fbe15b6195c31306510ba01e60a86088511021144ccd0f5a2fa0662064986ac32fa19f834f86db1c4636e07108e18041465e864a0129001a3e6433313e9187a3be8bfe186f31226674cca8127⟩,
⟨522,0x364608003c81a00b0037,10,0x7620edf15462ba06f30ae6149a6244cce9995⟩,
⟨1105,0x6c8f4d824b05401e40e406802480e806e005,13,0x209041a3b7c48b8ec411fe06f00d181b311066080cce9995⟩,
⟨1944,0x3647af4d6388941e20e006082e814009903c81a00c005a02c0150080037,21,0xbb71f7c5d0c76a0f6e263e2b745739347152236bc6c593b433343d687500ae6149a6244cce9995⟩,
⟨2565,0x1b23d6384001e20e006d03041740b0050026c13208703c81a00c005a02c0124080037,44,0x6d847481a313511b14598ca348bb92cd43ef87178f1e2f6008245550ee71d8843cc71a0ae7150a5cd810e020c1b7c37003cc18c017423e6c006999430844ed0703820a33343d687500ae6149a6244cce9995⟩,
⟨2565,0x1b23d63e740496100078838018209904381e40d006002d0160092037,17,0x38d110e276c5028083001a4fa461e8ea22caa5dd49d30ae6149a6244cce9995⟩,
⟨3269,0x1b23d7a6b1f2ec22511084001fa0e006082e81500a004c821c0e206002d01600a8049,9,0x101020964c7c244934701fe36bc6c5800d⟩,
⟨3833,0x33a010006403041600a804c821c0f206802d0160092037,55,0x49306838f1e1a305a9c10482351dc41ef82448ec41c6803e8542821c041836f86e00cc532266434c7d18f9320251ac5d093e9187a610875213b42caa4e98cba99761c0e5dd4b350ae51e862814cc3998308a22b98c48999d168800340948efa1f3266540938a4d⟩,
⟨2565,0x19d008003201820a804c821c0f206802d0160092037,25,0x20c01f4365822d0de11df23d0c5029987330611440068f99308404a432e197616883be85730a4d31226674cca8127⟩,
⟨1944,0x1b23d4de74049610007883801a20c105802a0132091044021c0f206803001680b0037,26,0x9a286c023a41b50879846d1a305cd83cc130e2100003475213b432ec4e987038a4d1d40661cc600ba127d25dd4b2a8c3d⟩,
⟨1944,0xce804001900c1054026410e07903401680b0037,41,0x92111fe082476f881800f23b103f3832a0fd4229c7a1879803281ef822d04891602220c10e8c93192a2814006982033103a900948f990cb82d109d30efa32ea65d85730a4d31226674cca8127⟩,
⟨1944,0x67401900c1054026410e07903401680b0037,4,0x1f8e1e601050127⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2565,0x674049612808003801820a804c821c0f206802d0164092038,16,0x1742276cc6001b3171e2c044419983330e32e400693e9187a5954bba8e05⟩,
⟨3833,0x67402000c806082a013208703c81a00b4037,29,0x109017306300c5f0489171e2c0410e8c93140a003461e9820333a665409399881d4804a47cc93b42caa4e9877d197532ec29347028798⟩,
⟨4112,0x1b23125838015007903901a00b405902480e806e005,4,0x3306661c2288cb9⟩,
⟨541,0x33a00c806082a013208703c81a00b4037,50,0x5508fc433342e807ad1090318062f83f501941d40116824488a7171e2c044419987043a324c64a90101e862bf45530fc71df238143cc0a4d001a4fa461e982031226674cca812733103a900948f990cb85954bba8b44274c3be8cba9976⟩,
⟨1944,0x34d997612584a02000da06082e81500a004c821c0f206802480e8070036,21,0x11b520f46300833892709122eb45d0893411fe13c04ed81a303662c8c5200b01110600349f48c3d⟩,
⟨3833,0xda86c8f5e9ac8d4de9bb3a024b08003c41820b0054026410e07902c012406c010,27,0x1b0080686d40438212c68c0daf03964c38840104b0f7c12240069842333a66549d3197532ec661cc600ba127d25dd4b2a8c3d⟩,
⟨4112,0x6eaf5e9ac7d376900496100078836819a0c105802800f206802c012407403801b00a4022005,19,0x5a1c7df0daf1edc36f8cb2881f1758096c47c84c7033e068c0080083187a6080c48999d⟩,
⟨4230,0xd91ebd35361fc0f804001e20e006082c00f206803001680b005402480e0022005,27,0x3f10b910f941aaa56e85758fbe09ee3628b4380601b5e362c1af822e1a3003f8c210ea433343d68750198715cc6244cce9995⟩,
⟨4112,0x6c8f3a024b08003c41c00c105802a013208703c81a00c005a02c0124070036,49,0xe33163c624c27d0f7104b20d185738ae8043808306df0db2210c6594ca68bac1096404068c00fe06be3be4008000d187a610875219711d44381c520999a1eb43a80cc399830f3065d4cbb13a616885dd4b2a982015cc6244cce9995⟩,
⟨3269,0x36479d012584001c00c105802a013208703c81a00c005a02c0124070036,50,0x83311b727d4598c9a2935123a4412c24490f31c6803e8b9b021c04183700c5c0cc532c262acc6218fd31f463e4a35966a15ca3d0c80818c0174200349f48c3d30844ed07038ea0330e660c3cc197532ec4e985a217752caa6080cce9995⟩,
⟨1944,0x1b23ce8092c2000e006082a013208703c81a00c005a02c0124070036,26,0x7d0f430418221c6c581b308b437844ed8cc5330e660c3cc000d30406108cce99951d441970b2a977516884e98cba9976⟩,
⟨3269,0x6c8f5e9a9b0fe07c02000f1070030416007903401800b405802a0124022005,26,0x7e217221b943554add0fbe09ee3628b4380601b5e362cc48835f045c346007f1842333a6654752199a1eb43a807259987⟩,
⟨3833,0x33a010007883201820b0054026410e07903401680b0049,50,0xb5d0d071a1256d42068d8a1c6800641a3021c04183700662822e1a3003f81af8ef9001a6108cce99951d48381c2ad080733343d687500e4b330e660c4419911322e6534cb28bac187a212c45b0798024e3a880948f99043a4e98bba8efa⟩,
⟨4112,0x33a024b08003c81820b70580264122087,28,0x24da5140833174f31a01bbcb9b18f90d8e4d1ca3586c023a440502ee907a209619709da1976274c43c8c600ba127d25dd4b2a8c3d⟩,
⟨3833,0x19d008003201820b0054026410e07903401680b0049,27,0x8306c580fa020012248080f431df20034c21199d332a65d4cbb084b1d443a80cc39983110622d83cc021d024e3be80948f99⟩,
⟨1944,0xce804001900c1054026410e07903401680b0049,25,0xfa04183d0c6c5888708b4378477c99873306220c45b0798001a3be8c21199d332a049c75101291f321970cbb021d⟩,
⟨3833,0x6c8f4d80f805401c8022005,3,0x3882780883⟩,
⟨1944,0x67402000c806082a013208703c81a00b4058,23,0x404022d04891df2392c7500a40330e324c64a87981f36003477d012733103a900948f990cb865d4cbb021d⟩,
⟨4230,0xd9182000f206802c0124052005,8,0x1040067cc100f5d1bcc6244cce9995⟩,
⟨4370,0x6eaf5e9ac7ce80998496101078830416e099048821c0f2049,17,0x21c0db036bc3601347201a47487df10052d360034cce93b432ec4e98879104b⟩,
⟨4414,0x6c8f58e10107003040f206803001680b0038,8,0x1b7c362c5740ad231226674cca8fc7⟩,
⟨6294,0x6c8c4cc24b04001e40e206802c015c092005,15,0x8b07620cfe042635606ea0dcb18d2085cc210f5d1bcc6244cce9995⟩,
⟨6558,0x1b23d6467f82020fd06e03681a80c806082c01500a004c825812208803c81dc0e80710340110050005,22,0x9a591d22470630c684924a1084248478f0d18041208d47710ed21f885a7cb35199d332a4ed0cc18883⟩,
⟨6294,0x19d006403041600a804c824410e07903401680b0049,52,0x31802e80806942d1f881b0076906d804583ef8ccf0e34043808306e00d8b312c3d0c889104b27d230f475219762caa4e98703977532fe65c477d0a411bcc6244cce999521e4212c751021d162044f8cc39983110642187e3800d0f3004a40938f99⟩,
⟨3250,0x1b23d638998496101078838018207903401800b40580248044010005,21,0x4fa1c5c08700330209041a362c7690cb21f883ef8b4e169b308437987e39891333a6654588113e⟩,
⟨6558,0xd91e5d84cc24b08083801820a804801e40d006002d0160092005,17,0x20c1b1603e80800f431964122403d1842333a665475119873306220c8430fc7⟩,
⟨6294,0x67401900c1054026410e07903401680b0049,16,0x312c21d4ccf1086001a3be80938ea202523e64cba9976148208747e38798⟩,
⟨1944,0x33a00c806082a013208703c81a00b4058,13,0x8b6227c220ccc38c93192a62583cc012733103a900948f99⟩,
⟨2565,0x33a024b09404001c00c1054026410e07903401680b2049,6,0x4419983116c661c5028cb9⟩,
⟨2565,0x33a0100064030415009904381e40d005a,27,0x404022d04891df2392c7500a40330e324c64a8a051f36003477d1820333a665409399881d4804a47cc865c32ea65d810e8798⟩,
⟨6294,0x6c8f3a026612584041c00c1054026410e07903401680b2049,20,0x200a12247a1901809e0229c58081b3116c220ccc1998719720034c10199d332a65d4cbb0e05⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨541,0x19d0064030415009904381e40d005a,60,0x104e24d04c107e72b06229c5d80d8a1e8642408e41005318062f880985d9203011682448b011df222d80ca0e4b1d402c8c5200883330e324c64a98961f8e2814702879814820874cba93a616885dd4b2a99761f3600349f48c3d1df46080c42199d332a049ccc40ea402523e6432e13b4⟩,
⟨1944,0x36479d107001e40d006002d012406e03101700a4036005,23,0x5b847f0d8b122e2a44104820d1dbe2b2876201bc30406244cce99951d44065045b0e4b1972661ccc1997d⟩,
⟨2565,0x69bb3a224b08003e01c00db06402dc1600a004c8258110040,6,0xc7d8b1823b22d089f4997a⟩,
⟨2565,0xce8892c2000f807003201820b0053028013209604401800b4036,19,0x5d44b9e8a2b268e4d308e911db31e063005d98e07140a30f49da1987330665f451e0ea2⟩,
⟨2580,0x69bb3a397712587d836c19808003e01e20c10580298140099047021c06c02e,23,0x2e50ba617512f624c589a60a29142849c8ac198f912622c605920b432ca84fa461e997a276865f08790a3c⟩,
⟨541,0x64030415009904381e40d005a,54,0xb70cc501cc122450a0f43139c6594ca6995031e063005d60bb31c0e06f8825904a140a43c851e0798227c32e4725883713b624accc3819f034606cc45b01941926660c440997d043a3e6c0068666187a3be8c10199d332a049c75119881d4804a47cc93b4⟩,
⟨2580,0xda86c8f591a6ece883c41b40c105d02e01600a004d824411008703c81a00b004902000a403c01c,12,0xd4e3fd07e381cb210c0034c21199d332a65e8cc1997d⟩,
⟨541,0x3201820a804c821c0f2068,60,0x7de34606c511bf1ff640487028a1433343d68833891708043d0c750104b126223f844e89db330e122422f8b24034606cc649998301cc1ab0440997d32f83888347067e0d2e1a7036d8e231c42386010e93b4001a19989f48c3d1df46080c27999d332a049ccbd0ea233103a900948f99⟩,
⟨1105,0x1b23ce8092c1c00c1054026010e07903401800b0049,61,0x1781141449c4c780ff431f8654c5d98b93176a2eb0af40fc7289a2e508b58a3f02f4056c410019f260211440b08b231106660ccc3823b20cc04ac37786ad0b460b5c08e03551f36020c33313e9187a6080b2a8e232eea2d1008a0ae631224b7c24480f5001a18982f597fc333a6654cba9976⟩,
⟨1105,0xce803201820a804381e40d0058,36,0x1d88084440f80191b7c01441aa01940476220ccc38c93192a1144573040501065ff0c101891333a665409399881d4804a47cc8e232eea3be808a000d0c4c17accbb021d⟩,
⟨1105,0x67401900c1054021c0f2068,11,0x661c64a864b0c7811442f58e2332ec3e6477d021d⟩,
⟨347,0xd91e9bb3a224b080036c182098048821c0f206802c012406c029,41,0xa2c2e9849c4ca718ee1728419c59098fc31f224c449385a30fc81e5c59208fe02b6046809b86a5168417a4ba90f9b0ccc4fa461e97fc32f465f00d189db036620dc0cf800d30406674cca8a3c⟩,
⟨2580,0x6f5f4dd9d103c81a00b005502480e006c02e012006c010005,11,0x100c29c08fe003209640b7020c023036f86d90010⟩,
⟨347,0x1b23ce8892c1c00c104c021c0f20680300168092029,24,0x2b605582f4823b142844f865c87980ccc65e87510194116c0d5804181b303460034c10199d332a661ccc1997d⟩,
⟨347,0x1900c1054021c0f2068,48,0x301e5fc022d82690112100816f011c0c78045047f00e60ba01a3833f06db1b9e056c7259987034606cc1ab08b61926660c440997d08a208740080083001a19989f48c3d1df45ff0c10199d332a049ccbd0ea233103a900948f99⟩,
⟨541,0x67401900c104c821c0f2068,31,0x32c81af8489210632e475019871926660c3e00a41154c331c7a199750b844e9871199761f36003461e8efa332a049ccc40ea402523e640ad865c⟩,
⟨1105,0xd9181e40d005802b812408e037,7,0x2b286310a9131226674cca8a4d⟩,
⟨2580,0x2000c8060826412208703c81a00b4037,60,0x23e245a89a58ee723a42a148798dbe1b8e362c22882141956381caf296d0221e6490c7218c0222a63eca358fc42cd43d285728f4309024ba495e85121f36003477d184231226674cca8ea22a18413c0ad999a1eb43a807258a4d041432e464999881d4804a4cc3998332fa08747cc8127⟩,
⟨3269,0x3647ac712584001c00c105802a413209004381e40d006002d012406e010,46,0x8f8916a26963b9c8e90a8521e636f86e38d8b08a2085065595e531c863007e20b8c1c0e2e847a50ae508f859507a184890902122c00693e9187a6108c48999d332a65e8751150c209e66687ad0ea01c9629341050cb9⟩,
⟨4227,0x1b23d7b6b23536100079036c1700b0054826c11008703c81c80d005a02c0124036011,27,0x3174106006604280d106c50d552b6a569480f822e1e6c3d0c08186a52ea45d18cc3999a1eb40d7c68c00fe30846674cca800d⟩,
⟨1105,0x1b50d9183341820a903c81a00b005702480dc022005,16,0x2a20316476a0f7006842b74573845115220400c211891333a6654526835f⟩,
⟨1105,0x3647a9b08003801820a904381e40d006002d012406e011,34,0xa61022e22d435546370f361e863dc87738344068403e85738a85041836f86c584511a3003f81af800d30846244cce99951d4866687ad0ea01c9632e4cc38a4d⟩,
⟨2580,0x100064030413208703c81a00b4037,20,0x110a5950662848908a2285077d01271d4423e00ad8c9333103a900948f99330e660ccbe821d⟩,
⟨3269,0xce8892c2000f807003201820a9053026412c09104401800b4036,3,0x281497492bd⟩,
⟨255,0xda86c8f58e10007903341600a904c821c0f206802c015c092011,12,0x3294639079a11411b1408b879b0060020003fc006835f⟩,
⟨6017,0xdd589f84cc24b03d81e40e806802e8160098038,7,0x38cc67f0f7115ce2ba0c48999d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨255,0x100064030416009904381e40d005a,50,0xa028cf6227a356079b034401f408306c580ff1a30420c07f035f091628147cd800d0ccc4fa477d1842333a66540938ea632f45430827999a1eb43a807258cb9192666207521987330665f452090f222d228f050a0ea202523e6410e815b⟩,
⟨255,0x80032018209904381e40d005a,36,0x1f4122410615491b163d0ca7194e11bc253ec07f8cc522d243c851e0a141f36003477d1842333a66540938ea2209e056c65c8c9333103a900949987330665f410e8f99⟩,
⟨2565,0x17806082dc1600a9050026410e0790340160080036,3,0x63b84fb910e⟩,
⟨2580,0x6c8f3a224b08083801820b0054826410e07903401800b4049,35,0xb2c2728f4319642cf81af939309161f90502900d142c003461e97ef310865e88278b14227c66507510f9b148208287b90de61f8e32e4cc3998332fa6244cce9995⟩,
⟨255,0x32018209904381e40d005a,34,0x10600fa08f21a8c3508d8b1e8622149748de129f6285007f8cb9001a19989f48efa30846674cca81271d4423e00ad8c9333103a900948f99330e660ccbe821d⟩,
⟨2580,0x3757ac8d4d89984960d104881f80f804c,4,0x2e304c3067f0d18⟩,
⟨2956,0xda86c8f591a9bcdd092c2000c105802a413208703c81c40d005b02c012406e010,39,0x45f069e0ed407ce08d81058a1401403628af290b028c82e302448477001a6108c27950c0d381a5c71118e417423884356067e27d2199836d8c3d152c6244cce8a972cd42b945269995⟩,
⟨2956,0x36a1b23d6469bb3a224b080030415209904381e40e206802d8160092037,35,0x45a48f895e5015e03c808b84f901f413945c60a97152c0034c211891333a6654a86104f330665f4cbf8b240d1c63905d08e2129ee1ab033f13e90ccc1b6ccbd0c3d⟩,
⟨2551,0x1b50d91eb234dd9d112584001e40c1054826410e079034016c0b0049,24,0x1c3c4e4c80689f714782e3079b18f0318044f45d08c3d31226674cca904f1c4253dc356067e27d2199836d997a⟩,
⟨2956,0x337424b060828413205b,3,0x38789c79393⟩,
⟨2551,0xda86c8f591a6ece8892c1e40c1054826410e079034016c0b0049,17,0xa05147808287e389f7187a6244cce999529ee1ab033f13e90ccc1b6c5c6197a⟩,
⟨255,0x1900c104c821c0f2068,52,0x1c6c2a845550fc42d3e29247e38f3627322c5051e1395222a380870289f7171853dccba06ac1c4419f834e869f0db6388407f999a1eb4392c75019871926660ccbe821d1f3619989f48efa3328628ccce9995024e65e875119881d4804a47cc815b⟩,
⟨541,0x6b1b3a024b0a404602000c105802a41300870340160092038,33,0x11bf31703468c7e820b28d60d188ff8d8a31c812080fc0c3d2a184b7c82610660dde0b5c1aa8083022817ac24480f5001a65d4cbb0b233306661c5a21655⟩,
⟨2551,0x6c8c2020c103c81a00b0038,6,0x7e2169f15d42bac7e39995⟩,
⟨541,0xce8092c29011808003801820a904c021c0d006002d0160092038,16,0x41808ec1a3021d06aa020cbba85eb32ec11ac47c0ea21b14120807a800d⟩,
⟨541,0xce8032018208703c81a00b4058,75,0x21b487b0ed421e008d87e216ce1a303dc47b90ae8333446fc3218dbe1e6c54dc7ad128504a808ec7500b23330e324c64a821d31704074c7e98fa31f251ac9c290af32426490c720b9e090407e04fb904c25be12242358ae601ea189870385eb32ea2d10bba965532ec3e6c0068c3d1df45ff0c211891333a66540938ea233103a900948f9911f054300ad80ff⟩,
⟨3269,0x1bd7d63892c1c00db04c01800b405802480e006e005,16,0x25619a86c582d702be0d5408c85e92878020c33313e92ff865dccbd0ea2⟩,
⟨6294,0x6c8c49610007e83c81b80da06082c01520a6050021c10206d0340160092044,18,0x6c383461e6c0db08ae91f1296a598ca3218e4176630f4c21199d332a543078f166a⟩,
⟨319,0x1b23d4d892c2000e006082c015209804381e40d006002d0160092037,32,0x27e11603f218961f7c38bc8b502091dce3b1071a0a85043808306df023b198a11441050a4d001a5ff0c48999d332a65e8751199a1eb43a807259987⟩,
⟨362,0x67442000db064030416008703c81a00b0036,33,0x18fb13ea1e5c2d1804102380d5431306a502d42d082f48083001a19989f48c3d1df45ff0cce9995024e65e80ad80ff192665f4cc40ea414783a880948f99⟩,
⟨1105,0x364610007903681a80c105b82c015209604381e40e806802c0100070036,18,0x8c18f3631ca2b94c78966a145827e8afa0fc41ee23dc85740ae731226674cca9169⟩,
⟨3269,0x6c8f4dc24b08003c81b40c105b82c01520a004c021c0d0058024811006c018,12,0x1f412247a185be14360034c21199d332a17a8cbb997a⟩,
⟨319,0x100064030416008703c81a00b4058,57,0x18e72b4c45746aa8f361e8634601a200af01f403f81af8458198a65fc59205c10bca189822890f7041804606df0dc004a808ec703816a147804fc0068c3d1df45ff0c21199d332a049ccbd0ea22a18056c07f8c9333103a90ccd0f5a1d40392ccc3998332fa08740948f99⟩,
⟨362,0x34dd9d112583201820b105482600f20680300168092005,10,0xb406a50bca2214974866627d265e847c197d⟩,
⟨1105,0x1b23d37674449610106082dc1600a9050026012c09104381e40ee074034011006c018,23,0x3c7810488001da4249c2f18fc42a9e5140b3b0bb031f627d4856000d27d230f4cce99952a1817942e0997a⟩,
⟨2549,0x6c8f58e24b080838018209804801e40d006002d0160092005,21,0xf4301f432c8244835901066108cce9995148208287e385ea32ee083011d85e90c4c44f8cbd0ea2⟩,
⟨319,0x32018208703c81a00b4058,41,0x4510b8627d487b820c04a808ec70385e9162818985880de6041444f87e3813f02d4661c649998332fa08747cd800d187a3be8cca17fc31226674cca812732f43a88cc40ea402523e640ad80ff⟩,
⟨362,0x1c009803c81680b2049,7,0x65f4cc19976330e17ac65c863c⟩,
⟨319,0x1900c104381e40d005a,14,0x2f599760c9665f4cc38c93192a05a809f99881d4804a47cc80ff⟩,
⟨541,0x3647ac8d4d892c2000da06082e81520a0048821c0f20720340160092008,15,0x35549860c5f1a303b101058066068c08506c510b0001a6108cce9995⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨255,0xc8060821c0f2068,90,0xa29126c1f404fb0a1a166522f85c2cb8a044a1da80ad8b35020d013e13e457280fa09ca3cd88ae8d18015e03f8244821d318863409c2996532be63e8c7c992431c866683cc86a717663d682d182de13ee22cc750011c06aa18f0cc3997f29ee324ccc1862602282c90356197d0ba03888347067e0d3e1b6c7118e211c3004fc07f950c02b66620cbd0ea41d4404a4c2117fc2fde6674cca8127187a4fa43330efa1f36020c0068f99⟩,
⟨295,0xd646a6f3a024a0b004702000f8070036c1900b0050026412208704001840b0049,20,0x237e41a468c0d55030062d837906c023b21bbc83d904b20fe0034cbb0bcf21e45794bc587c7⟩,
⟨297,0x1a6dce809281900c1058028013208703c81840be05d02d0160092047,46,0x87d86aa0d803ef87e20d180de4060810d8a6a1a4e09d86cb8c681f3600400068ecd276865d86088f0d30d2622c66c98381d7e3330665199d0f8e37a0cc5999919c0662866c0f66330e660c5348bcf14825e2c07f8f99⟩,
⟨295,0x67404940db06403041600a8050026410e07903081680b0049,54,0x2b885a0152210ec4cd8d97056a0f50106009f068004a43ba04b709f0122403d01271f3600347878ecd32ea65d85848c11300661a4c1e17e919b26054c130ebf199833283e38de833166664670198a19b03d98cc3998314d22f3c520978b1106231407f8f99⟩,
⟨319,0x1a6ece805002380c1054028413208002080dc040005,10,0x8a810a133616b49c79393257a255032e1976⟩,
⟨347,0x6eaf5e9a9bce809282f016008e03c41d00e006082c013209104381e40cc06403081680b0049,27,0x56707df13101b5e291468c0d550304060037906c00dde41ec83f800d1d9a65d85848a412bca5e2c6088bcf330e66743e38de8⟩,
⟨295,0x19d012503201820b0054026410e07903081680b0049,58,0x2b885a0152210ec4cd8d97056a0f50106009f068004a43ba04b709f0122403d015b1c1c049c78c197532ec2c24c34988b30785fa4c0a98261d7e3330665013f0f8e37a0cc5999919c0662866c1803305a33647b319873306220c4628a6918222904bc58f99179e3c3c07f800d⟩,
⟨295,0xce809281900c1054026410e07903081680b0049,57,0x2761b640d0035c809f0e640f5001a8034096e13e036f007a0e9c1c7422d02272588276c09387c71bd0662cc1c17e42fd260f0c34982d30c2666475f8cd919b033807b3198a330e660c4418010001a3c3c4628cca199803fc32e197532ec2c246088a69179e2904bc58f99⟩,
⟨297,0x358f9d0125038015209904381e40d206102d016009201d,38,0x21d841a0adc1c082c60a910dde365c88001821bd066744f7198b30166098c0a988b33323afc6640cd919c03d98cc5000d118a33286660cd1161257946088a6914825e2c3650bcf⟩,
⟨347,0x19d012504001900c105802a414009904381e40c2049,41,0xf5e16de1c445540cd9313c3f0cc1698330dde1cb8a298b7e28d4275c88311051f36665c67093b41612290460898fc31ca1b3c36506c0201a6308c73113c1e3003fcaf2978b1f32413ccbb0bcf⟩,
⟨541,0xd3667401820a104c82000f206902c0124070037,7,0x13c8c01982d19b22bc8279848d⟩,
⟨297,0xce809281900c1058026410e07903081680b0049,25,0xc3c02b6441810e9983330e04a4360100d3184639889e0f9b1e3003fccbb0b0914825794bc58f9918222f3c8278127⟩,
⟨295,0x67404940c8060826410e07903081680b0049,17,0x1891148666749568f3325d253ec09481271822334407f8b09179e2904bc58f99⟩,
⟨297,0x358e0e003c81a40c0049,3,0x33687258ea3⟩,
⟨347,0x1a6cce8099c280100060826410e08003c81a40b004902080f8078020,7,0x275c397021d1612290444188c5⟩,
⟨347,0x36459d012504001c00c1058026410e07903481800b0049,47,0x355cad300cb1a3412243a70f95136a056c38106c10dde4400bf4982d1990336474f8e4c1d4200346650cd132ea29046700ea731ce63f0c7286cf0d804034c6118e622783c60af2978b209e220ccc1998702522314cbb0bcf⟩,
⟨347,0x19d012504001c00c1058026410e07903481800b0049,49,0xd8a07a856dc2008bf52fde3f107ca89b50f4a15047ae8f63333a29985338f4319b466540ad8f9b19a265d0cba8b09148263f0c72994a31c81b3c5e781150d804034c6118e622783c60af2978b209e220ccc1998702522314cbb000d⟩,
⟨347,0x67404940c806082c013208703c81800b0049,15,0x441861e0c3202b63e6c5e795e52f16220ccc1998702523e6446280ff⟩,
⟨295,0x33a024a064030413208703c81680b0049,16,0x1c9833207a194fb02b6220ccc1998702523a9c0938f99118a332866880ff⟩,
⟨541,0x1bd7d916b1f3a024b08003c41820b0054026412208703c81840b4049,15,0x3788b9d0caf2100412c9da1976274c63005d093e92caa30f47071775⟩,
⟨1083,0xdd5ebd3591a9bcd107f01e20c104801e40c205d0248074036005,14,0xb438d181b5e093824881820ce8045436f1987301266742449975⟩,
⟨2549,0x1babd7a6b235379d012587f03380f1070030413209004001e40c20580280124010005,18,0x20682b5245610e436006ad087638d03b907740ccc5fbcc37999d0fa41224cba9976⟩,
⟨1083,0x1babd7a6b235379a20cd04001fe0f107003681820ba0580280136099048021c0f206102c01400920400100074036008,20,0x172638f4225145221e21dc415a93ea0876024c36f17ef30de667424499751772094000693b4⟩,
⟨2662,0xfe067031810007e83c41aa0c105e028013a090,5,0x1243284c48b8a1b9687⟩,
⟨541,0x1b22d37674049610007903801820a804c821c0f206903081680b0049,57,0xebd2f6050d4ad58d18046436bc53306c008763ef87e20f081d5c3abc4fa994b319662acc6218fc31f463e45dc946b04a01f4803d021d1ecc38380068f181d9a333066513b432ec19989f48c3d2caa5dd49d308871e7e3344cce998b33323380cc519873306220c4628ca3⟩,
⟨1083,0x19d012584001fe0fd07903c41a20c10580264122087,3,0x579498a9010⟩,
⟨2549,0x110874033c19a08804001fe0fd07903c41c00da06883201820ba0580280136099048021c0a00400100074022008,16,0x25525a1ca2c126c17261128a2910f1056a4fa804986de001a2ee4b3513b4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2549,0x36479d012584001900c1054026410e0790308160092037,75,0x50d4bd112a92b7856b0aba087d1728412882911d221e65cd853300d10d801ab44fa84890fa401e821d95b832966480c6598ab31886340c7e18fd31f463e45dc946e2cd43ef87e20eae1d5e2bc8526800d1f323c609da197532ec4e987868f0e2fde6244cce998b3332328cc600ba127d25dd4b2a88871e7e3380cc50cd1330e660c44188c51e1e30f466d00ff⟩,
⟨3250,0xd646a6c4cc23008003c81e20e807002c00f404c,4,0x2e30569867e0d18⟩,
⟨541,0xce804001900c1054026410e07903081680b0049,60,0x1d5e2bc87e2055a172802b08b58195126220e821e844a056a025401b0cb209121f4803d0bac2020212c52089f51ebc336810e8ca3001a3e6478c0ecd19983328cba9976187a5dd45a213a632e2220878688871e7e33440938f0f2fde6244cce998b33323380cc519873306220c46280ff⟩,
⟨2549,0xdd5ec8b58f9d012584041e20e006082dc13208703c81680b0049,16,0x912444827e0e0e32ea65d8bba986f333a3f1c5208a9d1f7c5a6c7e2169c⟩,
⟨541,0x67401900c1054026410e07903081680b0049,44,0xcf02dbc3ba06ad1c501b705a98b0815e43d787690cda13ea32887e20fbe10962904b4e169b153a3f1c10e98a3313a6244c37999d33163cfcccc8ce03314661ccc188831f323c3c4628cca19a203fc3330127⟩,
⟨2549,0x8003a01b40c105d02c01520a004d826410e040,2,0x5d09118⟩,
⟨3235,0x6740496100064030415209904381e40b4049,20,0x1eca661c66c1983111027d47070f43198e3e6c7cc8f18118a334407f93e9187a5954bba93a6⟩,
⟨3269,0x1ac7ce8092c3f419a0cc06402020fe070030417e0b004c822010e07903481840b0049,25,0x7110d5a1dcc0648ca2148261bcc0484890fa43ef87e20a9d333a3fc4b4d998b1e7e6664670198a001a3344cba9976⟩,
⟨3624,0x67404cc24b0fd066833019008083f81e20e006082fc160099044021c0f20690308160092037,27,0x2bc8c488f591d9638a8ccc999a0ee41dd05240ce033381f489568ca5153a3fc4b21169b19943330ccb8ce12caa5dd47e38a4d⟩,
⟨2132,0x674049610107003041600a904c821c0f206903081680b0049,56,0xcea36286e806c010d0364c6df0854255a3b085798a4315e42aa0c48986f1f88667479f0ecb1e8e3d107140a4d2bca1f005d31983330e33145d80ba031f66318c5b195f2028446088c901c1e3023146650ccc19a233849da19760ccc4fa461e96552eea4e988278fc7⟩,
⟨541,0x33a00c8060826410e07903081680b0049,17,0xf65330e383866c1983174a2220a7d8854194608747cc88c501fe30f4bba8127⟩,
⟨2132,0x1b4f08083c41c00c103c81800b0037,4,0x1d423a7c54f8a9d⟩,
⟨295,0x19d0064030413208703c81680b0049,20,0x1c9833207a1885419461f004419983330e33800948ea7043a30f40938f99118a332866880ff⟩,
⟨541,0x4940db064030413208703c81680b0049,63,0x37403b58fc41a3058243bd0ebd1b2e5dc06df0fbe15e62fd07b911d626a230c43f211d322385b407cd8ecd199833289da0f0d209e61bc6f40af216126244cce998b33323380cc50a67182204a4cc3998332fa29045e790f222d26584c7198c2324c639889e15e52f163e64a7d8cde1e18049c78c00ff⟩,
⟨3235,0x1b7dd7a6b1c33010007c03c81e20c105b82a41400990438184082037,10,0x5350daf1f884d1cafa10dc22366244cce998b⟩,
⟨3269,0x36fbb22d6469b41fc0f207883a01c00c105801e40c205a02c010406e020,21,0x76b1a3037403bd0d971ee03ef85350af317e83f105550f9b30de6244cce998b330e660c5848c11⟩,
⟨3624,0x6b235361f008003fc1e20e805801840a2049,5,0x17221aaa56d864e8d8a⟩,
⟨3834,0xff04001fe0f1073837817c0b7,3,0x59c4bd81609⟩,
⟨541,0x24a064030413208703c81680b0049,61,0xa4504363ef88bd8ec81df438d071e87720ee838a06628c3118601f906518e0e043a6528c61196633346390c7318e21eb444f05338af22bca29046088b091bd05e2c5e78f9b001a3c607668ccc19944ed078694fb19bc3c300948f9930de6244cce998b33323380cc500ff330e660ccbe8127⟩,
⟨3235,0x69bb47e24b08003e01e40f107403801900c10548280132087,15,0x47509a7102e2da02ec8a339927176663ec88c911a2768413ca7d8c3d⟩,
⟨4081,0xdbeec8b58e0fe07902000f206102f81680b0037,11,0x365c6df0dd015e63f105550f9b31226674cc58a4d⟩,
⟨4370,0x6c8b58e148030817c0ba0580268124022005,6,0x63403401a4e082c1af84f8⟩,
⟨4569,0x6eaf5ed9d1cdd04001e40f107403701b60cd05c02c015209e04e026c12008804381840be01b,15,0x1bb412707132e1e5698cb098e731c6407835294182ea40034cc1997d⟩,
⟨6294,0xe083c81d00b805802a4110087,4,0x20426390c7f18fb⟩,
⟨4569,0x6eaf645ac8ce8e6e82000f207883a01c00db05c02c015209e04e026c11008704001e40c20580248080036011,16,0x1a3047648890774096e0034cc3998332fa6108c37999d0a2413e0a0a1990⟩,
⟨6558,0x6eaf4dd9d112587f038019a08003c41820b004c82040f2061,14,0xaa315882ae82f08706166a1f7c3f107570eaf174e4ed061e93e9⟩,
⟨4569,0x33a224b080032018209904381e40b0049,56,0x196429040560a4d100e15685790f5e19b44764ccf19613188639cc7198e2203c44f45d3938f27261f9065184811f360034cbd0f0f1d9a3330665197e32f804a47cc9891333a662cccc8ce03314661ccc1866627d230f4c4b14fb19bc413c786997d1e184ed078c00ff⟩,
⟨6559,0x337416008e03801820a104c82000fe07d03081600a0005,6,0x38886ed0ee809349c987e4⟩,
⟨295,0x64030413208703c81680b0049,57,0x13ea28a05b40883111c28ce667c87e192631842894c6218ee31cc638cc71113c22d243c86510a3c14823f107df0a9d2d385a6c7e391d9312c4fa410e986f30126674cc5999919c004a4cc5198729f6413c786998319bc3c30cbe812727683e6c0068f991e3065e878780ff⟩,
⟨541,0x4600f20580248080032005,4,0x820d543130083⟩,
⟨4569,0xdebec8b58fa6e12584601c009804001e40cc06403081680b00500248080010005,24,0xde409d83340340030408306d7980130703788ba10ec21d7e38382e60f6600201998c21186f0bd2170410e997a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨6560,0xd37674449611808003c81e20e006082a414209804382000f206903081680b0049,44,0x16422f08a5c118331fc639c6591169148202b058a0a4d100e15685790f5e19b447647cd8f181d9a333066513e9187a5430a7d9891333a662cccc8ce03314661ccc1997d0b820d7c27c0458043a1f90006997a⟩,
⟨6561,0x36459d112584001fa0f106402f01700b0054828413008703c81d00d206102d0160092011,64,0x122252e004a18e722d40ad46848ebd085e49388bd971504ec19a02d60e341a300d000c1021c046408306d7980130703788ba10ec21d7e38382e60f6600203c60cbb8ecd1998332833313e91e1a5fbcc21199d33166664670198a330e660c2f4835f09f065fc59205c10bca08743f20f0e32fa0034cbd0f0f⟩,
⟨6562,0xd646a6f4819fd13306a426c11008003fc1e40f107403801820bc05c02c00f407602481000700370190080022005,11,0x208c49888102b1000d85e10cb231f8639cc72835f⟩,
⟨6560,0x33a224b08003c41900c1054828410e07903081680b0049,64,0x24ee5620659154601585e8882510522946202c8c1101e0ac24574cd10a3c2bca27c87af0bb619b46684b350fbe1f883c247840b0f1d5c3abccd00b2408b017042f2821d0fc800347cc8f1832f43c3c6688ecd199833280938c3d2a1853eccbe0f0d1e1c5fbcc15199d33166664670198a01fe661ccc1997d⟩,
⟨4569,0x1bd7d9169bb3a224b08c04001e40f107403801820a9050026010e08003c81980c806102d0160092020,19,0x36288ec917a06d863905c48baf0bd2179410e800d32f430f4a861987330665f4a3114fb⟩,
⟨4569,0xdebec8b4dd9d112584602000f207883a01c00c1054828013008704001e40cc06403081680b0049,9,0xb8920981f543e6879623b265e861e94fb⟩,
⟨6561,0x36fba6ece8892c2000f207883041520a004c021c0f2039,8,0x143617a458a0a4d0c4c3e6ccbd14fb⟩,
⟨4569,0xd37674449611808003c81e20e006082a414009804382000f206903081680b0049,16,0x19b42bc88ec8f1819943330c48999d33166684ccc8ce03314661ccc1997d⟩,
⟨4569,0x19d112584001e20c806082a410e07903081680b0049,38,0x2f29546043a2e503e694b82094413082918e4312c63eca370fbe1f883ab875791d93340662cccc8ce03314661c7870f0d330665f40068f991e3065e878780ff024e30f4a8614fb⟩,
⟨6560,0x67404961c009b04001fe0c105e02e016007601c00dc064019,8,0xaea1610afa0b7e0dde2f08a278c3d⟩,
⟨6561,0x34d81c107f83c81e20e806082e8152087,13,0x12712b10551ca5d94b820944148c72189631f863eca8614fb⟩,
⟨4569,0x12584001e20c806082a410e07903081680b0049,34,0x52015f433402f08cd0966a1f7a3f0c4f90f631e123ab87578cd9304a2b3478717f62ff805a431305eb2caa65d88ec94fb001a3c60ccb8ce101fe049c61e950c⟩,
⟨6560,0x3c01300790348184092005,15,0x5ff0cce81691e7c17ac76599761e8e3d106728f9b199433306688ce1⟩,
⟨4569,0x496100064030410e07903081680b0049,12,0x2d217ac787197611063c308ec99a0001a231407f8127⟩,
⟨504,0xd36092c23010007403041600a904c0160070005,7,0x639097301f815e830f4b2a997d⟩,
⟨4569,0x24b080032018208703c81680b0049,25,0xf631d3e3364cce97f62ff807e031305eb32ec2220441997d3306661c67001291d4e47640068f991e30231407f8127⟩,
⟨6562,0x19ba0b004601c009b04c02000fe07d03c81840b00500248080036005,6,0x2d306dc0e221dc83b9821d⟩,
⟨6562,0x6744496101064030415209804381e40b0049,45,0x1642262865688e418e2204a430c82607d50fa61f343f219a219442904c378fc41f7c2a74cce998b33323380094998a330e5a70b4d88871e1c3c34cc18cde32fa00347cc8f1832f43c3c46280ff0ccc4fa47e3950c⟩,
⟨2765,0x496101064030415209804381e40b0049,59,0x6244cce8a4320083a7c52015e526fa5140a518bb0236863f0c5c18ab32b46394c7318e331c44b98cc1998719c0419836f104c02523a9c37786ad0fb21f90244846b02d20b9002080f5159a0d5431301140bd665d4b2a997633445430041800d1f323c6078788c519a203fc61e8fc7⟩,
⟨6562,0x70032015009803c81a4092005,10,0x948169330e17ac787198332ec220c78608c5⟩,
⟨4569,0x125832018208703c81680b0049,7,0x2b348ec99a2024e03fc7cc800d⟩,
⟨6563,0x37ae17804001f40f206603201840b405802480e006e005,2,0x522821b⟩,
⟨6564,0x6df74da16008003f41e40f107403801820b7054828410e07903301900c205a02c0124082037,29,0x11f520aa639ccb4996b1df45824bd80ebd22f638d071e87720ee838a08bb0cc5186230c03f20ecd2a1845a4a7d8c111ecc29a4cc39983⟩,
⟨4469,0x4001fe0e807003041780b705802a4140087,4,0x22ea51a8afa150c⟩,
⟨3294,0x19d1080032018208703c81680b0049,53,0x7e628a66258376904c0de81e7866291752cd466907df19a3311661a4cce8cd9331617ac7b3199902c629a46088ce002526628cc394fb1e1c3c34cc18cde32fa3c60cbb997a1e1e3b346660cca2a18668809380ff001a2c245e78a412bca5e2c8ec8f99⟩,
⟨361,0x19d006402600f20690308124082005,5,0xf0e03fc05a42f59976⟩,
⟨3294,0x80032018208703c81680b0049,27,0x42643da0bfa15040138c939983270a661c0b2012902d20d542f5997619bc3e6c041800d01fe049c5848bcf14825e2c8ec8f99⟩,
⟨6564,0x80832018209803c81a40c2058024810406e005,8,0x19c06664cc5198b330e2a7410319a0⟩,
⟨295,0x32018208703c81680b0049,19,0x21506640ce01c983a9ccd20a671f8e3378520978b179e47640938cd1199400347cc80ff⟩,
⟨3235,0x6744496100064030413208703c81840b4058,46,0x7160fbe0ee46678a0b8d8a32c2631089e970a2b2a639cc7198e2174e0904c3787e420466258cce8ca3110e66546d20f1a331a662082788f819263c34cbf0f0c32fa65f07cd800d1f323c6078780ff024e4fa461e93b4⟩,
⟨3294,0xd64eb1c49617808003c81e20e807003341820b8058028010007902d016006e005,19,0x652cc7e15ab28dc5ec00898aaa1dca2bcc5700a4d1f363da06f19994331a36f808c0da4⟩,
⟨4569,0x6b1f53ba6ece8092c2f016008003c81e20e807003341820a804c821c10007903081680b0028,18,0x6ab05032b4c12245d61010109633780068c3d27685dd49d3197532ec3690cc40887⟩,
⟨4569,0xd36892c2000f1064030413208703c81840b4058,48,0x2d64525c5db94a92f58563cbd115ab32965654c7f18fc31f25c54a370fbe1f883ab875791d90482221c6d208eb331a66206498f0d001a3c607879987192a30f49da1655274c61bcc48999d18f2331c6518f991f3603fc7560127⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6558,0x1a6cce8092c2c011c08804001c00c1054026410e08003e81840b80580100050018008,11,0x13c015a07be0872362835687720ef60f1433313a6⟩,
⟨6558,0x37afac8d4de9b33a024b08003c41c00c1054026410e08003e81e40cc06403081680b0037,22,0x98707be0fa4130cccf009f00f234606dc854f046404605228f6e001a4e98bf7980930de624445b0883⟩,
⟨6564,0x69b33a024b08804001fe0fd07903c41d00c1054026410e020,18,0x25a84f0091210ec6c515b832ea65d85919655168863f05d8966a178c30f49d313b4⟩,
⟨6565,0x36fbb22d646a6f4d99d0125858022010007e83c81e20e8070030415009904382000f206102d016006e020,17,0x15951a3036283b587741fe26690cc3965531f263f85d8966a178c30f49d313b4⟩,
⟨1990,0x6eaf645ac8d4de9b33a024b08003c41d00e006082a013208704001e40cc06403081680b0037,27,0x8c86df0daf1a3042003e307d2334a2ec4b350fbe333c00349da13a62fde61bccce8bc6187a3b28ccc8ece3314661c7071775⟩,
⟨4112,0x1ac8d4de9b33a024b08804001e40f107403201820b7054026410e061,23,0x565468c0d8a01aa0c0c278007031f212243e90bad1758404000696552eea4e98cba997611062f1861e9988⟩,
⟨1990,0x6eaf537a6cce8092c2000f1070030415009904382000f206903081680b0037,11,0x23843e30af21e306244cce88d711aa23ac45b0883⟩,
⟨1083,0x92c2000f1064030413208703c81840b4058,36,0x87656e03e918fc334851b87df0fc41d5c3abc3e30a4020203b2847588d511ae2f1844191d92fde667463c8cc71f363e6478c00ff330e32540938c3d27683ab09d30ca3⟩,
⟨1083,0x496100064030413208703c81840b4058,20,0x13ea22204418c933310239c78d043b274c5dd4b2a8ca31f363c6007f9987192a049c9f48c3d⟩,
⟨1083,0x24b080032018209904381e40b4058,19,0x331c441997d1e7e324c4708eff332666207258ea31d4810ec7cd8f9901fe661c64a8127⟩,
⟨1990,0xd64eb1c49610007903c41d00cd06082a410e08003c81d00b0037,25,0x10542988407cca40ba72b5653b0bd8116a15543dc87728af315c029347cd93e9187a5430cca14fb31226674cca998d⟩,
⟨3235,0x69bb3a224b0e004001fa0f1074037019a0c105b82a414c03a,18,0xbbc13ec28506584c6218e331c452e0a518b211784513c9f48c3d2a1853ecb351715⟩,
⟨3271,0x3593a6ece8892c2000fd07883a01ce0dc066830415208704001e40e805801c00d8048014,23,0x5518a5b8a1a2b1a6390c7714ec31f663e46518f720a402bcc33313e92a1853ecc48999d332a66348b48a3c⟩,
⟨3235,0x19d112584001900c1050821c10007903301840b4058,52,0x1a1263f89270ca30b5817042f48626198e1b7471a17150aa0044c62a88091dc43b94766997732f44fa421d8f681bc6370008c023222d228f03e30241333a6654cc68f99001a36f86d20f1a1f3666206498f0d32fa661c64a81271e303c3c78600ff⟩,
⟨3235,0xce8892c2000c8060828410e08003c81840b4058,49,0x5a60de60314a5d04582e2618985840ed415c03bcc76b8ca30fc865e833313e908765430a7d999a1eb43da0c37989122d228f03e30241333a6654cc68f99001a36f86d20f1a1f3666206498f0d32fa661c64a81271e303c3c78600ff⟩,
⟨1990,0x6744496100064030410e08003c81840b4058,33,0xd1b28305c6050d9460194628f052087c61e303c3ccc38c9527d23c34a7d8f1a1f363c3007f82321b7c0904cce9995331a3e640068da43310324ccbe8127⟩,
⟨1990,0x33a224b080032018208703c81840b4058,46,0xaa314a32b102e9c8ae8bc331fc639cb8215a62e3033f8af28bb62cd43ef87e20eae1d5e1f181208232333a36f8a7d8eff332a369078d0f68331a6620a860c931e1a3c30cbe8f9b001a3e6478c0f0f01fe049c9f48c3d⟩,
⟨2759,0x1a6dce8092c2000c806082a413008703c81c00b0048,7,0x2b1c7870f9b01fe18982f59976⟩,
⟨2758,0x49610007883201820a904382000f206603081680b0037,43,0x56acbd80d1832943f0c6928ac61550151c5458af318aa3b687730ece1f326648cc51987192a0450bfb97fb311e5fe864b198d332a6674bfe01f8158e3d4c09394fb0c4c17accbb07c608763c6007f800d⟩,
⟨3235,0x37adb4ed7a6b1c2f010007883a01780b805802a410e08003c819c0b0038,17,0x16b8292645ecbd418e31f7a36bc8c114a51edc36f87b80ed315c03b5ccc9198a⟩,
⟨2758,0x12584001e20c806082a410e08003c81840b4058,55,0x48d4ab614a31224346004a0095081a00504260c55158c3b3865181993314661c64a88f82a185fdccbf0b232caa2d10c4797fa049e3258a43006d09124b7c2a2011432ea66347071995333a5ff00fc0ac71ea6049ca7d86260bd665d821d8f1801fe0034bba87c6⟩,
⟨1348,0x92c2000f1064030415208703c81840b4058,50,0x91a98e4249c55d08b914a30d80553036395880dde2f08a2799a11f863acc7578ac6290c3258127999d25be5ff02a20b2303f02b1ca7d950c1f363c6007f99923314661c64a812727d230f4b2a8b440228003431305eb32ec1f1821d8f53⟩,
⟨1348,0x496100078832018208703c81840b4058,40,0x329a2eb097b084b04823ef80fb0da425be1544cc4048900f2221c64980b600a0075010a97fc333a31e42a20f531f323c6078780ff024e30f4bba87d732ea045000686260bd665d83e3043b⟩,
⟨1348,0x24b080032018208703c81840b4058,23,0x7e044408832ff8324ccce99881e32239c78d05440c4c17accbb07c61f36003478c00ff330e3254093843b⟩,
⟨1083,0x12584001900c104381e40b4058,28,0xc4c17ac0fc19762ff8220ccbe88871e86667464988e11dfe6654cc40e4b1d463a902a2043b001a3e6478c0f0f01fe661c64a8127⟩,
⟨1348,0x67444960f1064030415208703c81840b4058,60,0x247449282448b210bd42ec0886966c08b0638cc7d95100c4c4608a5d8c590d1e2bccbcc91690aa238b0120989d3122044c51e0fbe333a2be808c0dbe153e66542860da41bc63da0cc6998819263c34cbe8f9b001a3e6478c197732f43c3c07f81270ccc4fa461e8fc72b8e5a6c21d950c⟩,
⟨1990,0x1a6dce8092c2020f1064030415208703c81840b4048,22,0x9870fff204a090482612df333a1224cca850c1b486634cc40c931e1a00347cc80ff2b8e5430cba9976⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2758,0x92c1e20c806082a413208703c81840b4058,65,0x5031aaa36808b38a911ee42bcc8b50eda1dcc3b3852e1891305438a83b907740a122df8a0c8bb01c1c663464b0a4832b863ec24487d22bca2a7c54e8a4d2232446080a101c21142e983e013a6209e3e6c7cc8f1801fe6648cc51987192a4fa461e8fc72b8e5a6cb4e150c2caa5dd4cba99760f8c151021d8127⟩,
⟨2759,0xdebeb1f4d99d012584041e20e8070030415209804381840b0038,31,0x290454f900402446568812877431c42e746c512e610d04b7c3ae051415e861bcbfe13e9187a3f1cae388f82a185954bba87d7022817accbb000d⟩,
⟨3271,0xd63e9b33a024b08083c41d00e006082a41300870308160070037,25,0xd8a10d04b7c303875c15e8292031213e91f8e23e0b2a97750bd665d83eb8fbd2d363f0ccc9198a2d386654cce8ac7⟩,
⟨4224,0x6ea74d99d0133092c1fc0fc04c024010007f03e81840b0038,7,0x1dd42828af4091265d4cbb07d7⟩,
⟨1348,0x4960f1064030415208703c81840b4058,34,0x802104c21006570c5b084c1482331cbe719951f863ef4cce8ac70c4c17ac56307c62caa65d82a20f991e3003fccc9198a330e32540938fc72d365a7021d88f8⟩,
⟨1348,0x24b07883201820a904381e40b4058,30,0x802104c15e86570c5b0626109817acb2a99762ff865f43e00a41333a324c54f999533103a807518ea40a8823e07cc9987192a049c61e843b⟩,
⟨1990,0x34da24b078832018208703c81840b4058,55,0x524c9a59351316a40187ff90050b6617acb89862625be316476a130e15e66668244854f0480090457d011810963d682860da411d63da0cc6998819263c340068f991e303c3c7e395c732ea65d87861891333a290454e8f6e1f7c31e42a200ff1ea6049cb4d843b⟩,
⟨1989,0x24b078832018208703c81840b4058,46,0x3e2877b268a1c4436006ad0da014d44f48db902303b046c68af215a222d846a88d70328290010a88830f8c00347cc8fc732ec2d107860fc42d385ff0c379891333a290454e8f6e1f7c31e42a200ff1ea6049cb4d843b⟩,
⟨1348,0x12583c41900c104381e40b4058,14,0x4418c9311c266207258ea31d481f142a20f9901fe661c64a8127⟩,
⟨1989,0xd63e9b04960f0070030413208704001e40d2058,38,0x76f8ece15e629705550b7e17402ec080a0f3f1e882934c4b101c170e4f6488c0ba60f804e988278f18332266289f48c3d30546244cce8f191f362220b2a977532fa543044188e7⟩,
⟨1990,0x6f5f645ac7d36092c1d00e0060826010e08003c81840b0028,23,0x1dd06c5012210d04b7c3ae0514091202d83eb93e92ff861bc44196552eea65d408a000d0c4c17accbb197d⟩,
⟨1990,0x37afb22d63e9b04960e8070030413008704001e40b0028,2,0x75187c6⟩,
⟨1083,0x92c1900c104381e40b4058,23,0x1f1857786260bd61f14cbb197d19266674cc40f1911ce3c682a20fc708763e6c7cc8f1801fe661c64a8127⟩,
⟨1348,0x2000ff07883b81d80e806082dc152087,4,0x22ec56f0a7d95f4⟩,
⟨1989,0xd3683c41900c104381e40b4058,75,0x6584c77970f226a5014a00887c10f25580a3510fb0b5a17ac360094c32ec20e878605440a2e38d03c909a612341540bd8116d03da150862a95f41dca3b347b90fc42e2a2b805798a6a13dc0904c48983303026674b3501181b7c304453c1995332829b86d20ea411d66634cc40c931e1c3c347cd800d1e303c3c07f812716122f3c52095e82bca5e2c21d8f99⟩,
⟨2169,0x37afa6c13384001820a904c821c10004101f00f0070020,8,0x9e412344eb872e30666024520997d⟩,
⟨2680,0x1f40f206101e00e0064024010007402800c,4,0x300e14cc1e28f6e⟩,
⟨2758,0xdeb6d3b58e1fc0bc04001fa0f107402f01700b0054821c10007903201680b0038,8,0x1c1c5dc06518ed31d9c6628cca999d⟩,
⟨2759,0x1bd6da76b1f4d81fc0bc04001e20c105c02a414209904381e40d206102d0160082037019008003e01d,27,0x13802918aa8300a14a82978af30a623b685630fbd14f0024c2468c301e306648584997d29f61c08367811503323044cc5000d⟩,
⟨2759,0x4001e20c806082a413208703c81840b4058,54,0x7070daf1b7c5b409a3852a223843704eb8ac713dc066457e17ce192c6654cce8879022a1b3c360100d324c6308cb0870231cc638c377913c0f8e44008278f9b001a3c6007f998a330e32540938b09148257a0af2978b1f3265d8cbe87c529f630445e7843b⟩,
⟨2812,0xd3609282000f107403801820a904c021c0f2058,14,0xc7e18e510e042b086412d228a62fe85410bcf14825794bc588f8⟩,
⟨1203,0x10007883201820a904381e40b4058,56,0x1b1412ccadb8489220e3ef87e20f951f2e308461109b510f21b0436798092fde1b00cce900d1eb46654ca518fc31841c087500e4b1d463a90c7218e531cc1bbc563913c2200413c57e14fb1e3003fccc38c95024e2c245e78a412bca5e2c21d8f9932ea65d8cbe87c5⟩,
⟨2759,0x1bd704001f40f206603201680b004101b80c8048005,5,0xa4503242d685849891⟩,
⟨2812,0x6f5f4d80b7040010406e029012008002200a,3,0xbfc1a904ce⟩,
⟨3271,0x1bd7d63e9b049410007002a010e07903481840b4058,43,0x16302b88d971e0e206c4cf01910a5e1cb808a86cf0e041b00377907b20fe122457e0ec31d7c23843e38af213dc22ec608808316122f3c52095e52f1665d4cbb197d0328003446b88d5110660a8c199891⟩,
⟨1203,0x8003c41900c104381e40b4058,16,0x11c2392c7518cc7333a220c63c84b31f3203fccc38c95024e10ec7a987c5⟩,
⟨1203,0x3c41900c104381e40b4058,48,0x2d90187c83182781b2e634083310f4028463885fd0a820bd61f5c8fa8bf8220c45a475197ce18f22a7c6f40a47187830c8ae804b332ec65f43e28f531f3600400068f1801fe6628cc38c95024e2c245e78a412bca5e2c21d8f99⟩,
⟨1266,0xd3605002380c10508264100037,3,0x13c8246997d⟩,
⟨1989,0x37afa6c13384001820b005482641100870400104070020,14,0x36786c010f240345bf1109220e5794cbb197d09e460ccc048a41⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2169,0xdd5ea6f4d824a08003c01d00e0060826410e07903081680b0028,41,0x11581f8812e05308d96129e21e46df0b5c15e63dc88a115d8110c11689748c370f8a63484eb911d09e41f1c32e198716122904af2978b301260ccc37989117f0220cbfe199d32ec65f46088bcf⟩,
⟨2169,0xdd5ea6f4d824a08003c81e00e8070030410e07903081680b0028,20,0x28d0625885612d225d2514c5fd0a8210f22904af415e52f162fe044197fc333a65d8cbe8bcf⟩,
⟨1083,0x32018208703c81840b4058,56,0x1b805cfc4d48d972144472c28b8142022863405fd0a820bd61f5cc7298e2220c47d461d8c3c1864574043c97ce15de30440068f1816122904c19989122d25794bc58f9917f0220c47397fc333a3c64cc38c95179e10eccba997632fa324ccc40f1a096603fc7cd8127⟩,
⟨295,0x1900c104381e40b4058,11,0x3bfc7a18e4b1d4610ec2599987192a049c7cc80ff⟩,
⟨1083,0x3591a9bd36092c22010007903c41d00e006c03201820a004c821c0f4061,23,0x35427804890f90412c659101331fc57949cc9010001a4ed04419395178c30f4cba197532ec5954bba997d⟩,
⟨1203,0x69b04cc24b08804041e20d806082a0140099044021c0c2020,18,0x25a84f00a121224b21100532be4060804197532ec4ed09f4977516462d10b2a997d⟩,
⟨1203,0xd36099849611008083c41b00c1054028013208703f81f40c2020,12,0x96a14142780489209612cccba997616462d10b2a997d⟩,
⟨1203,0x69b04cc24b08804041e20d806082a014009904381fc0fa061,6,0x80290180fa41f20259997d⟩,
⟨2169,0xdd5e9b347c1c006082e016e0b0054028012006102000e006e005,17,0x81812680c24ac1835209e02ec0244825001066080cce997532ec65f40ca0883⟩,
⟨3064,0x1babd646a6f4d824b07903c41b00c105b82a011008704001fc0ec07303080e006e018,31,0x35885b78b731aaa2df89880bb02390424043c98c0317c406080985d9001a628ccce93b40bd665d89f497750bdc2f1861e8b2316885954cbe8f5e⟩,
⟨2169,0x1babd646a6f4d824b07e03c81e20d806082dc15008704001fc0ec07303080e006e018,16,0x271a21e4127104b17f000349da05eb32ec17b85e30c3d16462d10b2a997d⟩,
⟨1083,0x92c1900c104381e40c205a,46,0x52088792bca12cc7e20fbe2d385a6c21d8f5e11c222d84419395178c17b8bba9655187a3c607028dfd1bf85fbccce99951bdc37a4cba19751b2c17accbb197d192666206f6064b1f323734cc38c95197e03fc6da0127⟩,
⟨1203,0x78830416e0a9050026410e059,2,0x70114fb⟩,
⟨2169,0x6b1c0e604101c009003a005,3,0x150008a86cf⟩,
⟨3064,0x6f5f4d824a080038013a09904382000c2029,14,0x2448afc20f61f1c041997532ec65f45e78a412bca5e2c0ca000d⟩,
⟨1083,0x1900c104381e40c205a,41,0xfc417f65a70b4d8bf80d8021e44708194110612cc27915e514822c24bc58bcf087636582f5997632fa324ccc40dec1b9a36d00068dfd0c966024c19999d332a37b8cc38c95197e03fc0938f99⟩,
⟨295,0xc8060821c0f205a,41,0xe0209e45794520978b0bb66308c731141209e17accbb14fb32fa66684418f4319263d684708eff33103a807258ea4087660ccc04999d332a37b83259987192a37f465f8e05024e3e6478c00ff⟩,
⟨1083,0x1c008003c81a40c205b02c0124036011,5,0x69830d213e066c8e18⟩,
⟨1083,0x34da24b078832018209904381e40c2058,46,0x34c050930de2904cce8a9f332a323821d848921025908b4e0f9b1f323f1c89e902020384e54cba0e221c423c34c71101e209e5430cae1118324e44645c614f70d5819f89f486660db665e87860e23024e3c3c78c00ff⟩,
⟨3271,0x34db9d107c03c0190069,4,0x192666206728f1a⟩,
⟨2765,0x496118064030413008703c81840b0049,23,0x41303e68b89043a2b3478c0e21187a53dc3560f0c1c4622cc2d306db0cfc4fa4093866632f43c3c07f800d⟩,
⟨2008,0xd64e9bb3a224b08003c81e20da06082e81520a004c021c0f207203081600a8048,6,0x51e0a1b0fb030f4a7b998d⟩,
⟨1083,0xd36892c1900c104381e40c2058,43,0x2bcc7690ed81edc3f107138fbe2d385a6c7e387d831226674cca998d3310324c56688b30c4c169821d800d1c3038846dc0f0d1e1c1a7c34e0f0c0d5819f89f486660db665e87878cc71c46049c07f8f9b⟩,
⟨2008,0x34da0e006401e40d2060,6,0x649998802523a90cc39983⟩,
⟨2587,0x37afa6ece88580238110070030414209e04e026410006102d816009204101b80c8030005,13,0x18c13c01afc3bd81730e201c083768124257a1f90cbb997a⟩,
⟨2765,0x375626711207f03f410007883041520a004c821c0f205b,18,0xaba16671f7c2978b230fc42a9e57d0af60b7e220a446c8868e2114825794cce94fb⟩,
⟨2587,0xdd5e9b849416008e04401e20e8070030415209904381e40c205b02c0124064018,27,0x65d850d8124257a1f90566900d31846584cad18e431cc638cc7111f52200413ca7d9169001a30445e78a412bca5e2ccce8de8⟩,
⟨3989,0x2c00e004001e40c205b02c0124040011,4,0x1c201dd025b84f8⟩,
⟨2587,0xd36832018209904381e40b0049,44,0x2e61b00377907b20fe12247ca99750f8e65d87860a1b1e303c3c0b18f0e001a600cc3497e913dc622c66c8a412bca5e2c6088bcf1bd0662cccc8ce0331410ec3ec0f9919b638600938f0d330e660c7cd80ff⟩,
⟨4112,0x66e82c011c070030414209803c81840b60580248104030005,12,0x2e616b037692ce25a412247ca87e4182217a8cbb85eb⟩,
⟨4224,0xcd265d82c00e004c02400f206102d8160092041,4,0x1f2a12243cf0c11⟩,
⟨2587,0x69b41900c104381e40b0049,55,0x1bf45ae09a90dda2bcc55f1453155451a08ba989621584130840101029f617ac2f519a2143637a0cc59999311661a4c018ce002c6336c66c8cda1f36003478c197732f43c3c70c01271e1a3c38cc5198733062c246088bcf148257a0af2978b08761f6007f8f99⟩,
⟨4112,0x1ac7d4ee6e84940f207883a01c00c1054826410e07903801840b6058,36,0x2e2a3cd068c8d8a0ed61dd038806ed02484af43f20acd32946584cad18e431c6638889e110029f6003460895e514dc2f3c54f8a412f166024c37999d332a6634cc4065c⟩,
⟨4224,0x3647ac70e004001e40e006082f01700b005001e40d206102d8160082037,15,0x3ba85b68e1316fc29bc5550fc428d051a87cd8c113328628ccce9995⟩,
⟨4225,0x1a9d0f804001fa0f1074038016008003081780b0020,11,0x5c54ada8d191b141dac3ba186f333a6654cc69988⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨2662,0x1ac7d4ee7404940f207003041600a004c824010e07903481840b6058,41,0x11570dde35583880d6021025d3c6d70a6632966584c6598ab31a04e34c7e18fa31f2420078c0db8182257a0af2966a14dc1f1c54f998d1e343e6c520978b0d800320244997533102f3c0069976⟩,
⟨4234,0x67404ce1780a0047813c09003c81840b605802080c004001a,11,0x2bcc2d10b5c0aca1c40381094f0dde2c246088a41⟩,
⟨2662,0xd63ea774dd9d012503c81c00c104c824010e07903481840b6058,51,0x4128934900d31a0630094b129727e0422843e15812ac030dc4ed8a66268a1b00064048911d659a8537180e312243c8af2997532ec1a18c37813f0f8e2a7c60890101dfe386078d0f9b32f43c60c198a412f162f3cc04999d332a6634cc4000d⟩,
⟨2662,0x69b41900c104c821c0f2058,37,0x1730d801bbc83d907f14cc65d87861010001a3c60cbd0f0f1e1a661ccc18bcf2bca3bfc70c0127153e3c687cd8a412f1610ec3ec00ff1f326024cce9995331a66206498a1b⟩,
⟨4112,0x353a26708003f41e20e807002f81600a904382000c205b02c010404001f,18,0x53e11761c241688840877b0aca1c403810a412bca6038343186f333a6654cc69988⟩,
⟨4347,0xd64e6e82300c105081e40c20580208078032005,6,0x459837f01066674cca998d⟩,
⟨4112,0x1a9dcdd099c2300f107403801820a9050826010e079030816c0b0041,18,0x93142425a41bb42f590fb202030c43f2000d32ee30445370a9f331a662052094fb⟩,
⟨4569,0x6c8f58e0fe07901e40d206102d8160082037,13,0xeea16da384c5308a6f15543f107cd8c113328628ccce9995⟩,
⟨5216,0x1a9dcdd099c2300ff07883a01c00c1054826010e079030816c0b0041,10,0x8ba901029f6579454f998d2cd429b8cc40a41⟩,
⟨1083,0x34da0c8060821c0f2058,48,0x137e362828b91c020cc1d6c97f12d2022808042f581f10fae65d8786146023b22998c48986f30666674cca8a6e1e346634cc40c93143629046088b092f162f3c21d87d8330e3c3878699831f3600347cc8f1832f43c3c07f8127⟩,
⟨2587,0x4080e004001840b605801e008003a014,5,0x6860a3c61a4c0186da⟩,
⟨2662,0xe004001840b6058020807c03a005,7,0x61b8c04077b02e61c4036506da⟩,
⟨5356,0x33a00f807883a01c00c806082a413208704001840b6058,19,0x44189c994530dde2998360100d318463988fa904f29f645a40069976179e5794bc58e23⟩,
⟨5356,0x78832018209904381e40c2058,24,0xa52045436786c017f037a0cce8c79118a220ca760f9b001a3e6478c00ff32ec30445e78e2332fa10ec0938eac⟩,
⟨3297,0x1a6c078038018209903c81a40c205b02c0124050005,24,0xa52045436786c0333a215c79f14b61e883b2c6640ce11998332870c19762bca5e2c6088bcf1c4665f47a38eac⟩,
⟨4234,0x1bd7d3608902000e006082a413208703c81840b6058,32,0x252e4fc09a286c0018e4228443045a25d230d83e2868613ae1f1c00699761612197047c104f301c61bcc4884f2306630445e7980914825e2c711997d⟩,
⟨3297,0x64030415209904381e40c2058,29,0x110618785740845111d09e460ccc04999d1e32661c64a8ce111f03e6c0068f1801fe2904af2978b1f3230445e78e2332fa10ec09394ec⟩,
⟨3297,0x32018209904381e40c2058,9,0x1987192a239c462888319c253b007f843b⟩,
⟨2160,0x1900c104381e40c2058,51,0x2920b6707742d8a362871e8870237e470485118fc324062e013c18d031ca6398c71198a23ea45a4cc390ac25a44130974906621e8514c44182060fae2fe854108bb19c23044008000d1e3003fc5848bcf14825794bc58e2332fa10ec0938f99⟩,
⟨347,0x7883201820a904c821c0f2058,33,0x124257a1f90c048acd333a2a7ccca8ea3330e6584cad0c9531c8638cc71015b227853ec0068f1801fe65d852095e52f16388ccbe843b024e3e64438065c⟩,
⟨2235,0x38019007903901a40c0029,5,0x19871d46325447088c5⟩,
⟨3297,0x36420f003c81c80d2049,3,0x33206688cca⟩,
⟨4234,0x3c01c007903901a40c0041,5,0xf431dfe2f486708ea7⟩,
⟨347,0xc8060821c0f2058,25,0x1926270a639831790c80bd62fe80ad908a110622ec43815e52f162f3c711997632fa10ec7cd8f991e3003fc70c0127⟩,
⟨1083,0x6b273740f207883a01c00d806082a413208703b01840b6018,41,0xaaf089436b820a91d6268e1a7c8e98a7c226e45a487907100e0457945208c310dda5e2c5e7812417184e4c95e87e431844480c7318e2204653ec827800d1c4236e09da1809301c6674cca998d⟩,
⟨319,0xd37674028011c06082a0142099040010406e005,2,0x9f87e4⟩,
⟨2160,0x1a9dd3767402000e006c03041600a804c8240100079030816c050005,41,0x4ff019c266c68c883a14a64c8449386ef1f884fe8aa79453318c51a8a34131a263e4e349a286c0019012241280e2127685fbccba99762bca04fc520978b179e388cc199809333a6654cc69988⟩,
⟨4358,0x19d008e04001c0099048821c0c205b,11,0x5cc37786c020fe41ec0069976179e5794bc58e23⟩,
⟨2160,0xd4ee9bb3a010007883801b00c1054026410e08003c81840b6028,41,0x42d1074105448d07100e04253c37793ef0d4c4c7094d938d268a1c7436009db019021c02448250220c1f1c9da180e32ea65d887915e5027e2904bc58bcf1c4660ccc04999d332a6634cc4000d⟩,
⟨2160,0xd3683c41900c104c821c0f2061,32,0x14c23f1052c169c16ba21c0520978b179e388c786043b332a23accc699881eb4324c7868f991e3065e87878e18024e381465f8dfd1bf803fc328815b⟩,
⟨1458,0x1a6c07883201820a904c821c0f2018,27,0x66742d91809186404903c404b30bc0413c47c000d1e3038146fe9987192a32fc0ad80ff32ec2f3caf2978b1c4665f40938f99⟩,
⟨5114,0x37afa6c080038013208704001840b6029,16,0x9122bf088307c7010665d4cbb0bcf14825794bc58e2332fa06500069809⟩,
⟨2160,0x3c41900c104c821c0f2061,26,0x5a98e191c222d687e20fbe2d385a6c9fd189d333a31e444185b2179e388ccbe88701f32049c65f8dfd01fe19440ad8eac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2160,0x1900c104c821c0f2061,69,0x1438280a5cd039112972bfe1b00874134b1e54031c8f9102c23ba62f861b95d013b653d8cb2825009121e20890111c1c0445108b491450bc043c827915e514825e2c5e79975209e388ccbb088332fa60ccc048c93333a66209ec8f1911ce3c684380eac27683e6c0068f991e30386071081271c0a37f4cc38c95197e03fc328815b⟩,
⟨1457,0xd64e9b81fe0f207883a01c00be05802a413009004382000f206102d812003e018,27,0x3628adb80ca0e941c742d89176001a3860cbb05eb2bca60cccce9995331a1e7824485ea32ee1c085e78a412f161740cbd0710⟩,
⟨5356,0x6b274dc0f207883a01c00c1054828413009004382000f2076030816c090018,36,0x11fc2468216872e082a16d434f8a5314f83f102d887100e041bb4618942432ec17ac5848a412f1653ecc071833333a6654cc6879e024c2f3c2e8000d091217a8cbb997a⟩,
⟨5356,0x6a774dc10007903c41d00e006082a413009004382000f2076030816c090018,36,0x2b4e50d068c84ff1b141ddc7090faf1f7c2dbc7098c0114c23f108ba94ec285a1224093079e001a17a8cbb8bcf14825794bc585d032f453ecc3798a3333a6654cc69988⟩,
⟨6558,0x337411c0608284130091030816c030005,9,0x1730b581bb496712d232ee17ac5e785d0⟩,
⟨5356,0x353ba6e08003c81e20e8070030415209804382000f2076030816c090018,36,0xeee38486c506f414f83fe82e686ed1c7457b0a29946a28d042b0ccf1896204a4130a76000d179e65d82f58a412bd05794bc585d032f453ecc04986f333a6654cc69988⟩,
⟨2160,0xc8060821c0f2061,37,0x9a80e5229603ce169c2d362d74a761995331a66207ad0cc719263c34786197d148265d8bc58bcf0bd6174043806511f363e6478c197a1e1e38600938cbf1bfa37f00ad80ff⟩,
⟨255,0x64030410e079,22,0x2f585b20c5a2f3c71199761e863bfc441997d1d4622ec3ec0870330e325465f815b1c30049c07f8f99⟩,
⟨295,0x1a9bce8092c3e010007882c012008003c81a40c205a02c012406e005,40,0xa06365c6aa8c991e4656b0ad5971519d23460c2391121f7c3b0866d19a315e4293478c0ecd19983328c211855312212dc3ba04f8091265d4cbb07d230de6674cc5999919c06628cc38eb8⟩,
⟨347,0x3757ac8d4de68846021d0fe06802000f807903c41d00c005b82c014c0a104e025812008804381840ba036,21,0xfae2e1e5b346590d1804f01b549450a19049c1b009500010001a4fa475c16851c682904c77194e⟩,
⟨1458,0xd646a6c46016008804001e40f10740380160080030816009202000f806c022005,10,0x68c00952b4c0ad46aa84390de40d7c3ba04f8⟩,
⟨295,0x6a6f47d9d008003c81e20c005802a413209004382000f206903081680b0049,49,0x16632e2a44348828d1802b6093836a86de0d5a16c8c6d196131ce6398c7198e2227845a48790a3f024e38d025b84890fa43e6c00686661d705a1480f965627603c60827997532ec3b346660cca2fde61bccce998b33323380cc51987⟩,
⟨347,0x6b1f3a024b0cc02a414009904382000f206903081680b0050027812406e021,25,0x5890d5a160433a8c5e1abc2a446578e0e19b42bc852686661d704ec082799762eea61bcc48999d33166664670198a⟩,
⟨347,0x6a6f4dda3ece8092c1e40f1054826412208704001e40d206102d0160092040,47,0x5d44b9d0a2a19b44d1c9a60f5e21b845a48790f9d147e29040ad87691aaa3460c771310261c3628c710ff72230448086185c327d21970bba901c2cac4ec0827885611f03c607668ccc199461bccce998b33323380cc51987⟩,
⟨1458,0x358e10107903c410007903481840be05a02c012406e005,15,0x5f247f88fbe19b4668c5790a4d19943330c48999d33166664670198a⟩,
⟨2160,0x37579a210e86802020f8078830016e0a6050827012c090044021c0c2036,14,0xb6682782f924a2850c824e2540004000693e91d705a14c77194e⟩,
⟨2909,0xdd5899849610107882000cc06403081680b0049010007c022005,22,0x6c68f5e043633f47df00952f920ad47e20d580e1c10e438886f20ccc5fbc1af877409f061bccce8eb8⟩,
⟨295,0x6a6c1e40f106402a413208704001e40d206102d0160092040,59,0x5b1cb678278268e112886e1120056a21c004986de0d5a2d74c9318da31cc638889e116921e428fc52085b20ee813e01af812709121f480ad8f9b0020003475c17752d0a4070b2b0bcc2760413c42b08f81e3065d4cbb0bcb01fe3c3c6650ccc2fde61bccce998b33323380cc51987⟩,
⟨347,0x1a9b133092c3e014c0a404001fe0f207883a01c80b003f01f00e406603201680b005002480e8022005,18,0x1a00c632e30356010580fd1f42346078f15ab2b782c78bd818951d7a3b04766835f⟩,
⟨253,0x6a6c4cc24b0f8053029010007f83f41e40f107403901c00c805c02c0152090044021c0fc07c03301900b40580280124074011,24,0x680318c6ac020b255203f47d08f1e19646480ad595bc31ce6398bd115b720443d987af015b001a661c766835f⟩,
⟨253,0x1a9b12587c029814808003fc1fa0f207883a01c80e006402c0152099048021c0fc07c03301900b40580280124074011,17,0x12a922ce56d8ad596092f606480bc918e731cc638889e11692bca03f49d8104f⟩,
⟨253,0x6a6f47d976125853029010007f83f41e40f107403801900b0054826412008703f01f00cc06402d01600a0049,24,0x246a55a892d954c2552563cc9015b52b5856f0c7218e629d25ea0bd61182294a03f42448b45203e59589d8104f⟩,
⟨253,0x35360f2078832015209904381e40d206102d0160092040,59,0x43f8a2c941f27d44d1c9a2910d21b84414af2931532c464a8c6318e331c43fdc88c12f62186170c07e8e281f7c3f107570eaf1f8e049cc279842333a662cccc8ecd19c0333066513e91d701970cc519872eea5a1480f901c2cac2f309d8104f10ac23e078c197532ec2f2c07f8f0f⟩,
⟨295,0x1ac9cd104041e209c04802000f206903081600aa005,19,0x3b485798c551f882c202a697c9018a1b5c12706c01b7c0460c48999d332a66342449975⟩,
⟨347,0x6b243e010107f83e01e40f107403801a00cd05801680b0005,10,0xbcc9713022656d0be4998d1ed0378c08c0da4⟩,
⟨295,0x353ba3ece808c04001f007903c41800b004802000f206903081680b0005,36,0xdf424d05b68eec2b163c8c77295b32b485f0438896831f88056c35686de024e5c10ad30d560a0612247cd8f1832ea65d8c3798a304826674cca998d1d705a146d21988⟩,
⟨2160,0x1a6e10e86401e20da06682e816009b0488220080018,3,0x4c388e405c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨253,0xd3683c41900a904c821c0f206903081680b0040,57,0xfea24b65794aa614e92f583470b99958f2f445ec0b248fbe1f885654ad58eae1d5e3f1c0938870048208c8cb7199d31ce6390c7298e21b7c66548118da4331a662064980fd203e5dd48129656179621585e6000d27d23ae0b4280ff0cb8660c47c13b0209e3c607878f0d⟩,
⟨295,0x69bb3a3976125850023411004801e40c205a0248104074005,10,0x33400320d9a137c27c035f091219983d0197a⟩,
⟨2909,0x1bd703f01f40f206603201840be05a02c0124082005,10,0x5000dd133462fd0c430ebf15e462445848c11⟩,
⟨2352,0x6f5f53623008003c81e20e806002c00fc07903901c00cc06403081680a0049020808003a005,21,0xc992b4c24c06748d181b1a1c680c001820d9e2c246088bd81f366024c19985530f83afcc238ec2⟩,
⟨3250,0x6eaf5e9a9bcdd65dc4601fc0f804001fe0f207883a01800b0054821c0f207003301900c205a02c0124082020,34,0x8b3975722d4371c6aa97970e1c1bc8a1e866b0d7e24c07df0b5d1c681dc83ba0e281f8a003433313e91d705a14cc3997717b03e6cc378af2312266745848c11⟩,
⟨3993,0x1bd703f81f40f207203301900c205a02c0124070005,4,0x1b1a2b4410d9891⟩,
⟨4350,0xdebea6f4dd9d1cbb889043a1f008003f81fa0f1074030015209c04c821c0fe07903901980c806102d0124082020,38,0xba614df14585c546f10a3c124e2df84218d181b1a1d4c38c87580e3406000c106cf21e21afca0d800d11f065dccbd0bd81f36602459216540d002c24333168530663044c77194e⟩,
⟨3250,0x6eaf645a9bd3767442000f207883a01800b0054826412008703c81980c806102d0160092041,47,0x3460ad3076b1aaa1c44379066b0dbc43f87df0f991f8832c8cb098e731c8638cc710e0e203c407cbb99654024e00349f48eb81d584ec08278bd81f365fbcc3798001d822bc8c4886800f4065e858486662d0a60cccce8c11⟩,
⟨4350,0x19d012588301200610248104074005,8,0x73a134c26a848932ea0798cbb0083⟩,
⟨4370,0x1babd3769033a221d08083fc1e20c0058021c0f206603201840b40580248104050020,23,0x282c9390b7e14783dc849888430eb0668c5fa071b16b43ef8be197c9001a2c24608983331226674cbe18ee⟩,
⟨5356,0x37afaf4d646a6f4dd9d1cbb83f41d80e806002c015209c04c824010e07f03c8184092041,40,0x2d6e343050f970d1478249c5bf08431a3036bc3a987190eb01c680c001820d9e43c435f941b001a661c47c197730125dcc59206800f4065e8584866630663044c71901e2ca85a149d8104f⟩,
⟨3250,0x1a9bd3703c81e20c005802a413209004381e40d206102d0160092041,67,0x641fa0c4806d22468404055b0ed61dd03ac07110e1419ac36f14ec2f825a0c7e2111232dc6394c7104df1c1c407859207442ee65950659012721fc1a003d0000d0ccc4fa475c168511f04ec08278f1832f42f607cd97ef306661bc66d0ec02fbe3364c000ec115e46244cce998b33323380cc51987161230446650ccc⟩,
⟨5356,0x3757a9b08003fc1f80f107403001700b0054822010e07903301900c205a02c0124082020,17,0xe280ee8407c5ae89bd1f7c1cf80068eb82d0a2c246088bd81f3661bccce8fc5⟩,
⟨2352,0xdebec8b5361a908003fc1fa0f207883a01800b004881e40e006603201840b40580248104040005,28,0xe1c349c3340d1812601dc83ba12f61c506528c7398e41d70661c5ec0f9b30de60007608af231223f143400b090ccc5a14c198c11⟩,
⟨6215,0x6a01e40e805c02c015209104381c80cc064,3,0x3af48639182⟩,
⟨2352,0x1babd916a6c2000ff07903c41d00c005c02c0152091044021c0f207003301900c205a02c0124082020,9,0x93029d80034c238af2312266745848c11⟩,
⟨5356,0x28013006002000e004101d80e0050010,4,0x8cc1a243331685⟩,
⟨2352,0x1babd916a6c2000f207883a01800b805802a412208804381e40e006603201840b40580248104074020,28,0xe2219a03b581801a304bd87df0f991f8824c000686661d705a145ec0f9b301261bcc000ec132946390c238af2312266745848c11⟩,
⟨3993,0x4680c205a02080e804201b,3,0x19a037a06ca⟩,
⟨2909,0x6eaf537a6e10e86402020ff07883001600a904c824410e07903301900c205a02c012408203a,32,0x1ffe123468c0d8a22241dac3ba0b2416ba26f47df073e2f923f140068eb811f0413c5ec0f9b30de14487cc98001d822bc8c48999d161230443331685⟩,
⟨873,0x1bd708d043018008003f81a40c205a02c012408203a01c0070020005,19,0x641fa0c4806d22468404055b0ed61dd03ac07110e1419a075c183330de3e643331685⟩,
⟨613,0xd4de9b81e40f106002c015209904381e40d206102d0160092041,55,0x31843ba057d1ba0375c6c682650ea6060836386cf06d23f105ae89301f3253b0c7118470a2432c88128010001a199875c16850cb83ab047c13b0209e3c60c19986f19b46084bef8cd92fe23afcc000ec115e46244cce998b33323380cc51987161230446650ccc⟩,
⟨613,0x6a6f4dc0f2078830015209904381e40d206102d0160092041,28,0x24e1d100f3067f25d61e884ed826530003b007608af2312260ccbf7999d331666646700ccc1994003433316853314661c5848c11⟩,
⟨2352,0x6a743e010007e83c41d00e70700334160080030816009e020,8,0x1f883584bd810812b566654cc69988⟩,
⟨2352,0x6a744962210f803f41e20e806e033819a0c405801e40cc06102c0130082020,23,0x3450a0c0d8a1a361dd05208d6114de3f10be4893027d23ae0608986f333a6654cc68ee533105c54b8c0d56⟩,
⟨2909,0x6a773740fd07b03c81e20e806e035019a0c805c02c015208804381e40cc06102c013008201c,27,0x4720356130e0d101bd03d007e412605a9c8b3994a3200639cc7218e331c4408c812866627d25a1407f8ee21d9a45a87729988⟩,
⟨253,0x69b41e20c8054826410e07903481840b4058,59,0x1bc435616552a8263bc51610f214c62df8357074829c453903d109db16ba38d02a8116a022631547b90ee51d9a2bcc5700241312260cc1190181333a04606df0dc0332a36906f18f68331a6620649826518222c2407e997a1e1a3c3c78c0f9b001a3ae0b4280ff1d58660c9d8104f⟩,
⟨613,0x29007903b81a00c205a02c0124022005,10,0x6c6820c18da31a40330346042813e01af8f5d⟩,
⟨2764,0xdebe5dc1e20c005802a413208704001e40d006102d0160092040,67,0x4a50ad98d5604f0342837986f22d8e49383f211d323a4645c9a2822e31c4407c5140a1622d219ac35f90f3048238d08120f36147a08c836e974e1b480888be8198d149a2c40ccd198815986618cc28bcb32f82c64707997616862f20bb999751f360040006866627d23ae0b428eac2760413ccbb8bca30de3dc86f31891⟩,
⟨3169,0xd63892c2f008003c81a00c205a02b0124070005,3,0x365c56701f9⟩,
⟨3250,0x1ec0e805d02dc1600a9050026410e036,11,0x4d3051510dc31dc638888b901c2760413c8791169⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨4370,0x358fa3e12585e01600a9050026412208704001e40ee0680308168092047,16,0x20ce09e0887154c22d243c85088a3f149a31846348c6e002000348278f72⟩,
⟨6268,0x1bd7d63e9b81e20c005802a413208704001e40d006102d0160092040,26,0xa98111a222c44607fb8ff51b14085088917752cac170c5e58bcc27d23ae0b42865c209e122456602651bcc6244c21000d⟩,
⟨6561,0x1ac911808841e20ec07403701a80d0066832015208703f81e40ee04c,17,0x14101a2834488b3916a2d4e3b947710ef21da44fa4b4280ff1ee46634c801913⟩,
⟨2764,0xdebeb1c1e20c805802a413208704001e40d006102d0160092040,39,0x3f10cca99a12b686528987022e31ce6390c7182411b8034b871a10241e6c369011117d0331a6668cc41986330a61f02448acc04ca3798c4898421f36003475c168501fe3ab09d8104f⟩,
⟨6268,0x37adac7d1f67404960e805802a413209004382000f206803081680b0049,50,0x7e18d1c0e2235602a706ef0a06083050c98ee1b2e32c8c710dd11ee444f08b487741bcc28fc520986c311e02a85268b10100e1568c1f9840307a015c15604f806be1f482448083001a4fa475c199233146654ccc998b333a5958cba9976⟩,
⟨6562,0x6d3b645ac704001e40d006102d01600a004f0268124070005,13,0x5471b7c349c6cb8c5e042860fc038988e3118015c57b020b⟩,
⟨2764,0x6a6c1e20c805802a413208704001e40d006102d0160092040,53,0x16cf268e5d4486e0cb2147e2934cd10d551a304c406c5192610e042549c398e431cc63882e18f3130f865d0cba901c2eea65d8b2b0bcb1798661481299882a746664be7198d33166654cce8acc1f3600349f48eb82d0a03fc32e0eac3314661c9d8104f⟩,
⟨2764,0x35360f106402a413208704001e40d006102d0160092040,23,0x53f458c997616862f20cba848904ca3798c489842333a6654cc69988330a4bac5df0acc001a5a145e500ff⟩,
⟨2160,0xd3683c41900a904c821c10007903081680b0040,61,0xef21f883b94b3f91672b4c346c6ab0d580a0628b02448f7210e03798c771169048208c8c48986f31ce638851f8a41333a43cc6df102520443cd810519952e9c65d46d217d0331a5dd4cb919762cac66205e588561798324c64a0acc001a4fa475c168501fe1970756198311f04ec082780fd⟩,
⟨2764,0x4001e20ee07603a01740b805802a4110087,2,0xade101f⟩,
⟨6268,0x358e0f207883a415206402d0150092047,7,0x318875e8d971ecc54dca999531⟩,
⟨3268,0x1bd7d4de8fb2ec24b07882e01600a9048022010e08103c81a00c205a02c0124080020,35,0x3310be70f6330f82b30ac79715126834607df0fc4087a3690cc582c0056a0830ccc8214014001981a3006401fc6108bf7800d330e3f1c7578eae2cac0d7c27c0489⟩,
⟨6268,0x3755ac7d1f07c02000ff07e83c41d00cd05c02c0152087,11,0x45ecb59156a29d05530bce158f2f6056d0ad59715⟩,
⟨3268,0x3537a6e07883001700a9048022010e08103c81c00d006102d0160092040,48,0x85e1ab41f5802f122e0654482843d056a02541058d1830f80798bf7183e308260f4032101f33326634799198b332a3f0c759999d198813e01af848932ea1f48cbb1656179621585e60f9b001a5a14cc9198a330e23e07e38eaf⟩,
⟨3268,0x1a9b07883001700a9048022010e08103c81c00d006102d0160092040,46,0xbd10acc22f653f4a170b1932ec1afc5a18bc832ea12241a98063045c35e471a0182048261082a80fbe1f88667410601182a6e66546d217d0331a6668cc41986330a33107cd8083001a3ae0b42997717943f1c7578eae⟩,
⟨6268,0x21d0cd06601b40c605d02dc1520a004d8264122087,10,0x9f51066268a09e086e116921e40040006904f⟩,
⟨6562,0xdebeb1f47d9a212583c41d00da054828013209104382040f206803081680b0049,33,0xa84195e6664707198b332a3ed451f95e530f831b8b8c021431c44c409870d8a222e4254c63101c223000349f4998a2760413c7578eae25d65958c211891⟩,
⟨6564,0x7883a41c00da06802e81520a004d8264122087,8,0x222c54c0a9a8ff71fea420882792eb⟩,
⟨6565,0x6b1c4960f107483801b40ba054828013209104381f80f8040,13,0x11102bca54d498a8b9d33483ef87e2198b2a744fa4cc512eb⟩,
⟨6562,0xd63e9b81e20c0054826412208704081e40d006102d0160092040,39,0x5cf4b63934730f8437070715e5332a638898a8fc31d66667488b91e7212a6318cd1101c22306694bba99762cac170c5e58bcc1f364fa475c16850cb86648cc513b0209e3abc75712eb⟩,
⟨3268,0x35360f106002a413208704081e40d006102d0160092040,26,0xca512f631c809048118fbe333a54dccca8da42fa06634cc4198533444bac662000d1d705a1475619872760413c7e38eae⟩,
⟨2160,0x69b41e20c8054826410e07903081680b0040,43,0x48d4ab5125b2a9853a0a52958f2f4456acb8a95b731c8090480f90231f7c3f10cce9537332a3690be8198d2cac662042b0bcc192632506620eae1d5e3f1c438000d1d705a1407f998311f04ec082780fd⟩,
⟨3268,0x6f5f58e24b03c81a00c205a02c0124082005,16,0x19480850cc58be818d2372cccc8a4118c237985fe8a65312261085848c11⟩,
⟨6562,0x6a6f4819d110e83fc1e20c0058021c0fa07903401840b40580248104050020,28,0x20dc49c86aa958f16fc327442189310eb0063838d8b5a1d702ff80fc8c11161260c8c480bfd3332662ccce8cc42d0a0034cc3997c⟩,
⟨6562,0x3537a40ce888c043a1f007f83c41d00cd06002c010e07903401840b40580248104050020,28,0x18be3b9810a17b01aaa38a0ad595a62f923ef4cd1199233142ff8be701f918222c24c1f988e17fa6664cc5999d19885a140069987⟩,
⟨398,0xdeb6c8b58e23010e88002f20fe07e03e01e20e806683001740b004001a00c205a02c0124040005,10,0x6c5018e2b2a3ef4b418eb82d0a6648cc517ce⟩,
⟨6565,0x3645ac70b005202340e004001fc0d006102d01600a004901d0080036005,8,0xdae365c3340c680e221dd010a0772⟩,
⟨398,0x35379d1cbb88c044221d10007c01e20cd06002c015208703c81a00c205a02c012408203a,51,0x1afc36794280e34528c49895462b163554ad98c9d1b146694b8a818e1f8666887cd8eb8332423e05ff197732f407e4a9d198a307e6238c36988f306462407cc97fd31162ff4ccc998b333a331000699870ccc65f059216542d0a2bdc5848c11⟩,
⟨6566,0x1b22d6385802900e004001a00c20580268124040005,6,0x6938c6804281dc83b58c9b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨398,0x1a9b07883001700b0054824011008703c81a00c205a02c012408203a,39,0x638cb718e731ca638cc71101e203e595024490fe15ee54e8cc5188d017c3460cd30f992ffa622c333186d311e60fcc470bfd3332662ccce8cc403f22c2460899871d705a140068bfe⟩,
⟨6562,0xd4de7441e20c005d02c015209904381e40d006102d0160092041,60,0x1aaa562c64e9540334a56cc9600fc32f825a0ccd1159516483e6ccc90af72f9c54e8cc5130e1a3066987cc97fd311607e45ff18e231ce65b8c72994a31c83cc40c714ec017c61b4c47983f0ccc3ae0c11988e306462405fe99993316304458488f8209e3ab0cce8cc4330e5a1400693b0⟩,
⟨6562,0x6a6f3a20f106002c015209904381e40d006102d0160092041,39,0x28343951401280626f4cd113e915ee5f380fc8f992ffa622c0c714ec017c61b4c47983f0ccc3ae0c11988e306462405fe9999331666746621685001a661c6088b0911f03ab082793b0⟩,
⟨398,0x35360f106002c015209904381e40d006102d0160092041,39,0x3ffc24699a2261c063881293b0209e5f3868c19a61f3253b005f18233064624047c0eac2ffa622c333186d311e60fcc470bfd3332662ccce8cc403f22c2460899871d705a140068bfe⟩,
⟨253,0x34da0f106402a413208703c81840b4058,27,0x123c0c700be30da60fcc47988e17fa6664cc5999d1988324ccc40af717fc3044584887001fa00343330eb82d0a03fccc39983⟩,
⟨253,0x1a6d078832015209904381e40c205a,5,0x1988192637b065f00fd⟩,
⟨398,0x1a6d07883201700a9044021c0f2069030816c0b0049,29,0x11c81b141e803f218e20d301a1880f0c11204a1ab0c348bcb1c4065e866c8f0d1e1e3c6075c0e181c42388c36d867e27d21998b4280ff⟩,
⟨2160,0xda86a741fa0e805c02c015207903401700b00500250124022005,12,0x29d03b5062c8066068c03f01af9842333a6654cc69988⟩,
⟨2160,0x78830015209904381e40d006102d8160092040,55,0x5794c3e1315091221c03f20c6e0ee208506c518c42b6e63887df0fc430de610880f902e20443ab8757999d2a6e0864cca97d0331a6668cc414fd330c66147110b1917982dfc5e5000d1d704ec08278e211b70373c34e06970d3a1a3833313e932fc65f07119685⟩,
⟨3993,0x69b849609004001a00c205b02c0124082005,19,0xb0005017ec307c61b0c3584df09f00d7c34304890f403ae0711868e0ccc4fa4711197a⟩,
⟨398,0x34da0f106402a413208703c81840b0049,42,0x522188d333a61acc378a410d303e746c51095223411dc2890f990d583880cbd198533105f38cc6821918222c24438018e001a3ae0cc5198733064ec08278e210db61a7c33f00fd27d21998b4280ff⟩,
⟨398,0x1a6d078832015209904381e40c2058,36,0x212a36283d007e40d301a18c37999d332a6390cc68c110d58408ccc40bcb1c4065e863e0c931928063875c0eac2760413c70c0e211c461b6c33f00fd27d21998b4280ff⟩,
⟨253,0xd3683c41900a904c821c0f2061,36,0x14302598395183309be667423b87e4332a4480be8198d204666205e58e2032f431f06498c941bea32f8702818e0d1c388c7108e1801fa413c9d8066627d25a1407f8eac⟩,
⟨398,0x3201800a803c81a4092040,5,0x197e11042f304628f0f⟩,
⟨2160,0x1a6e06002400f20610248100052005,6,0xc0e01e603662278b428bcb⟩,
⟨439,0x37afac712582000f206803081680b004902000a4030005,20,0x1948662c6e599991f8406dc6308323066c16fc0e7989130843ae0cc50194116c0d580419086⟩,
⟨463,0x33a024b079034019a0b8058029814009904b024411c087,16,0x2e684d1cb6398b423a4476c13b8fff31803fdc008000d27d25954bba904b⟩,
⟨439,0x6a6f4dc0f106002a013208704001e40d006102d0160092040,41,0x1304039e20dc83490f22762067c68c0d55147e607464d8c9d1b140298c470057119e6664cc5999d036e170c28908702f9c3d98cc6908606ac22d8441197e17982f2c041800d2d0a19707561987⟩,
⟨439,0x35360f106002a013208704001e40d006102d0160092040,37,0x11b124904c38825884d091a12249a282650d8037980c102413122610851e999d163265d4cca8b442caa65d86d2198d149a2154441198815ee2340cc281b7001a4fa475c1685⟩,
⟨803,0x37afb22d63e8fb3a024b06803341700b0050026412208703e01e40d006102d0160092029,37,0x198b1f7c666495b031b27d428fc87890f2195e073ccc5197603280d580419891106e067cc600ff72caa4fa4c6218b4319662d48e090671268068cc10000d20965f387071775⟩,
⟨2807,0x37561f008003c41a00cd05802bc0fc07c,5,0x15ba2e2a563c7df0fc4⟩,
⟨803,0x1bd7d646a6f47d9d012584001e20a004c824410e07e03e01e40d006102d0160092029,28,0x147e06d89d899990646662ccca8af7329a47249870d18126801780d181b331226108c1013e9330e2d10bba8356010600348259304⟩,
⟨3169,0x3755ac7d1f674049610007f83f41e20cd0500244110087,19,0x48d0925156a29665530bce158f2b6456e897b18b5329a3ffc8e49715261c4fa4bba9304⟩,
⟨441,0x3591a9bd1f67404960f1050026412208704081e40d006102d0160092029,37,0x9d002824142b01315034628fc520981f03726104c1e805e041634606308f671f863acccce83231f366648cc519871f8e3abc75719762caa2d100ca0356010600348259304⟩,
⟨441,0x3537a6e078830015009904381e40d006102d0160092040,21,0xa41198c27f47b4198d0372170c4380356116c2208cbf0bcc1796020c00696850cb83abc75701b7⟩,
⟨439,0x69b41e20c804c821c0f206102d0160092040,43,0x4158987084d285c49209a2848d09121b00cba835316885954cbb01c800c607ec6bc8e3403040904c21054d1f7c66741060118332a3690cc69988330a06e475701b7031c020c0068eb82d0a03fccc180fd⟩,
⟨441,0x1babd916b1f4dd9a20ce06683300da06682e81700a8050026c13209104382000f206102d0160092028,16,0x256c3ef89f50a8e21e2212c8e91006268e36bc6d90caf31226674707104b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨441,0xd63e7401e40f1066830015009904381e40d206102d0160092041,58,0x367875306d232903ba19a30b64212caf293b10372632caca98c4316a62d0c600fff20023fdc98713e91d703c60cbb16552eea1e90c19986f19b45f7c66c98001d8221d8462997117b2412c246851221fc3b005791891333a662cccc8ce033142c246088ccc19942d10b42800d⟩,
⟨441,0x69b41e20c804c821c0f206903081680b0049,34,0x693870e0ee41ab43b58c9b030034600dc8cda15e46244c379809333a662c3d219991e183380786800d1d705a1407f998a330e660c07e8b0918222f600db8f9b⟩,
⟨803,0xd7a6b1f34419a0cc03681740b80500270136099044021c1000790340184092038,8,0x268e36bc8e9017e21e21b009f5000d⟩,
⟨1458,0xdeb6ea74dd9d00ce06602800cd06002a014009d04c824410e08002080e0050020,12,0xeb01c085ad084b1f7a401835692b6268a1b78b42904b⟩,
⟨1458,0x6f5b53619e0ce06683300cd06002a014009904381e40d006102d0124082028,50,0xa2c0d551f8649b43b28a6116fc212c6cb8758276205f8367906621e20c8c36013ea0b644fa4cc9198a17b02f64cbb16550f483838bba81f918222c24c36988f3064624082590fe311a2ff4ccc998b168830cccce99871d703e6cb42800d⟩,
⟨2160,0x49620509401e40d004902080e8052005,5,0x39b111a068c0d58083⟩,
⟨439,0x34da0f1064026410e07903081680b0049,53,0x5b231966310c6818b5316863007ff8ff710ec21c09870d18091a412ccd300be21fc61b4c1f981d311a623cc47188b17fa66643d2177516885954cb8998b186666740fc8cc403722f645ec0c11161206dc7cd800d0ccc4fa475c168501fe661ccc180fd⟩,
⟨441,0x1a6e09403001200790340100052005,6,0x700489113c65d4cbb0bcb⟩,
⟨1458,0x1ac9d3703c419a0c0054026410e07903081680b0040,41,0x14b3090655a8bd1154c2b742bdcadb994d23924c1098705c3209614480dc97151f7c3f107570fc715b62be045b08eb110465d4cbf177532ec2f305e5800d27d25a1432e17d030406674cca998d⟩,
⟨2557,0x37afa6ecbb030015009004001b008203a014008003e005,7,0x20e837c80f00e90266c2449833⟩,
⟨439,0x1a6d078832013208703c81840b4058,49,0x1056256a492043b09fd285c50d09a286c032ea044c76c06f30f482d10cb899761dca3b3435688eb1e182b800c08bfe18222c242d90241312261bccce81181b7c66546d20de31ed06634cc40c93192806dc7cd800d1d705a1407f80fd⟩,
⟨550,0x33a20c8054021c0f40790308160092040,19,0x8985208cfd331a3560cc40356116c326c64e998510aa07ec5e58083001a5a1407f8f0c⟩,
⟨550,0x1ac706402a010e079030816c0b0049,22,0x4ce998503c06620c10198d333a08646198c11044c3e6c0068eb80d3e1a3833313e91e18388cb4280ff⟩,
⟨439,0xd3683c419009904381e40c2058,31,0x60803f3999d104066346198c11116a0650cc4099d179622046498c94044c3c303470e231c3006dc7cd800d0ccc4fa475c168501fe661ccc180fd⟩,
⟨1458,0xcdd092c1fa0f106c03341600a004c824410e05b,16,0x20ac4920a1a1345273c38787fb907c261c3884356067e27d2199836d904b⟩,
⟨253,0x69b41e20c804c821c0f2061,57,0x11e331801ab87fb87bb1b140f9c68c85b200f201b082592fc1f7c0cbc24486950368267407388b5313a61bcc2798332fde1ab05e58881333a3888347067e0d2e1b6c7118e21332a1a6c6f6198d331065e86498c941bea32f870281b701fa3e6c006866627d25a1407f8eac⟩,
⟨436,0x35919d012585802380ce06602000c205f02b8124082005,7,0x6003568cf30e1c1d9475c07a4⟩,
⟨439,0x6f5f4d80f106002a413208703c81a40c2049,50,0x6928d1a1b2632bc0da07720ee84c409870d8a10d0383824684891d8433682700af213166244c379833301200349f48eb82eea65d4cbb0b0918221e9065f0bd8178e3e6c71188f81994333080e0f182a1c413ca7f0b2316885954cbe9685⟩,
⟨1779,0x83410007903301900b0038,3,0x2bc8760188d⟩,
⟨436,0x34d80f106002a413208703c81a40c2049,47,0x349c6798d570de41ab436c81b40ee41dd0988130e1b14425495e10fe30d660143799995333a06dcc6218e431c447f86660cca1e3000349f48eb82eea2c2460887a4197c2f605e38f9b1c46413ca7f0b2316885954cbe9685⟩,
⟨439,0x6f5f4d80c005802a413208703c81a00c2058,24,0x22102df8520048d1ee41d8454484e01bcc2ba05670ae613166244c198e2316882c2460887a4178e5954cbe9685⟩,
⟨1753,0x19d012582400f20680308124082005,12,0x1bcc0994c1f188d091243f87118b4432ea65d86088cbe⟩,
⟨2557,0x69b01e20e006d03401740a904d8264122087,7,0x669043408f8209e1234289197d⟩,
⟨803,0x6eab58f9d012583381980b8054826410e0790340184092041,38,0x67986f2334c1ab4c36983f0dbc623cc47032317fa6308c62199931cc6388cc58f3127d23ae075619762caa1e9065f0bd81f36413c70701f918222c24bba8e23091a144836c800d⟩,
⟨436,0x1a6c078830015209904381e40c2049,38,0x6348d91042837985670ae6307c6234c3587691aae34681919310261c36284fe86d9333a06dc0da14fe2a1c00349f48eb81c465dd45918b44161230443d20bc72caa65f4b428cbe⟩,
⟨436,0xd3603c418009904381e40c2049,13,0x181d306006cc469099e110606d00068b44178e5954cbe9685⟩,
⟨803,0x67402380c004001840b004d02080c0022005,6,0x35680d0030013fc75c1685⟩,
⟨1753,0x1ba9d3605042020f106002000e406102c0140022005,30,0x7e197c91ba03ef41e006d7078a1ab4372006c00e21dc83ba00d0059c3ae03d204e016882f1cb2a997d2d0a60ccc02182e2fd860c0c369831⟩,
⟨3169,0x369db2111805e01e20e806782a410e08003c81d00b0038,6,0x8b3916a1ee43b985798ae0⟩,
⟨3270,0x6f5b69daf4d6383a019a0b805802a40f2075,10,0xb5a14e81f7a3b4c6d78f6e1dbe36f8cc9198a⟩,
⟨3993,0x6bd358f9d0125858010006102c013c040011,6,0x6af07741b4014042818eb8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6562,0xd3608c01e20e806402a410e0790308160090011,38,0x6308cc61aaa34607cc83231c1c663464b199530da6234c02199d306260bcc1718330e8013800068e232eea2c2460887a4178e6628cc38c952a1c53f85918b442caa65f4b4280ff⟩,
⟨6563,0x6b235379d0125858019c0cc04001840b0020,3,0x1da46aa8d18⟩,
⟨6564,0x37afa9bce8092c19c0cc04001e40c205802800e0040005,14,0x38606ad04721b746f199a315e41dc83ba189130de3e6c75c0e23⟩,
⟨6565,0xf106402a413208703c81a40c2058,65,0x9f104c829703ac05660e04168c52011d221b84d1436006ad030060c8c46980430146094c37186b30d461a4cd18d551a306634cca999d33484c409870d8a13fa123424499a231ce47f880e0f18002000349f48eb82eea65d4cbb0b0918221e905e38c95036823e0a87104f29fc2c8c5a2165532fa03f4b4280ff⟩,
⟨6562,0x78832015209904381e40c2058,39,0x668c988130e13fa1224cd118e730da47f8c47953917fa3258cce81b717fc66949f48eb81c465dd4cba997618221e905e3998a330e32540da104f29fc2c8c5a2165532fa03f4b4280ff⟩,
⟨6562,0x3c41900a904c821c0f2061,32,0xe8060cc270199d091a66549c38de91bd63814cd114fe27d2388cbba8b23168865d0cba9976161230443d20bc72caa65f4b429987192a06d007e80ff⟩,
⟨253,0x1e20c804c821c0f2061,22,0x4678c9618f26234cce982f3066234844199a2330e32540da0c11178e5954711997d01fa5a1407f8eac⟩,
⟨436,0x6d3b58fa6ed2068fb3a024b0bc05802900a904c821c1000790308160092040,23,0x362884a8214221e44485cd848d091228fc6f300be1510003433313e91d70388cb2a977532ea65d8670198a⟩,
⟨3193,0x358e0f003801a00c205a02c0124022005,3,0x18427c035f⟩,
⟨2698,0x6f5f69db22d63e8fb34410007e83c81b40cd05802a414009b04c824410e07903081680b0049,23,0x2a286d90a3f195e52b888798e43180658480911ef316c62d48df90672a984b007070ce0331462449d8104f⟩,
⟨3247,0x1b4ed9085e00f205802b812408e038,5,0xece15ba31886348ce0⟩,
⟨4370,0x1bd7d916a6c1c00cc03c81840b00560248080036005,8,0x438349c341998730de326c68c198d⟩,
⟨6562,0xdd5ed3b64224b06601f80f807902c015c092047,7,0x3ed46ac0a4118bc2a10c48999d⟩,
⟨436,0x6eaf69db22d4de90347d9d012583c81520a004c824410e0790308160092040,30,0x10e0d271b40668810a0c9b1a302a285cd8fbe1d5c3abc7e381b4001a4fa4cc29988331a65d87070e232eea3380cc51987308461bcc48999d⟩,
⟨436,0x19009904381e40c2040,41,0x1b6148206cc0e68882036812342448c7931226080cce8ce027b24f6879f998a330e37b46499983178e65d4cbf0b442caa388ccbb0bcd17982f2c0068eb82d0a03fccc29988331a3d0c07e8eac⟩,
⟨461,0x34da0c804c821c0f2061,32,0x1482329053906981f843310c48986f17d82baccce8ce027b43cfccc50cbe330e324ccc1800d0ccc3ae0b4280ff331066347a180fd1d582c2460881b4⟩,
⟨2698,0x1ac6ce806402c00e006883341600a0048822010e0800308160092020,6,0x37786f220cc355c8df930c⟩,
⟨2698,0x37afa6c078030013208703c8184092041,47,0x1c386c686ad1a4a060068d0a8a0ee41dd06c518b6331421a088c0ce11998332878c048d0912413c0db84e0133c276c57908d213166244c379833301200349f48eb816123044711965516885dd43d2168532ea65d8cbe8cbe⟩,
⟨383,0xdeb6ea7641ac6ce8092c2c014805c02c0152099048821c0f20680308140092041,32,0x261846a88328d57285c49209a286f21f7a346836006ad1b7234940bf8d981c6831a03b907740428003475c0c1132ec388c3d20cbe209652d82468512⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c0230044008601080208040 else 0x17e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e02981b480a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108020c0410081)) else (if page<4 then 0x20003f807e00fb01f403e407c00f701ec03d407a00f301e40c8c07880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0 else (if page<5 then 0x27404e409c0137026c04d409a0133026404c4098012f21f604b8096812c11660114095812a333c04a009301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c77c8106020a1b640820103020409940808c79 else 0x2f221e40bc017702ec05d40ba017314cc05c80b8817002de1e600b7111202da05b00b5816802ce05980b2816402c605880b0816002be05780ae815c02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c08740a28144028605080a08140027c04f409e013b))) else (if page<9 then (if page<7 then 0x37606e80dc01b6036a06cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c9019103202b1c0c799a6031a06300c599a4031406240c40187030c06140c20183030406040c0017e02fa05f00bd817a else (if page<8 then 0x3ee07d80fa8cde03e604fc0f901f103e007d023681ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801ce0398072c84301ca039207200e381c6038a07100e181c2037207040e001bf10e006f80de81bc else 0x46c08d411a0233046408c4118022f045c08b4116022b045408a4114022733400894112022304440884110021f043c087010d821a0430085c10b0214042608481088210041e0838106820c041608241040207040c081410202030404080410001ff03fc05a40fe8cc403f807ec0fd10fe024e24ac0fc01f9)) else (if page<10 then 0x4e609c8138827004de09b8136826c04d609a8134826804ce0998132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b0494092410a815b0490091c12302450488090c121024115f4090011f823e047a08f011d823a333e08e411c0237 else (if page<11 then 0x5660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a8274 else 0x5e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b4)))) else (if page<18 then (if page<15 then (if page<13 then 0x6680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f4 else (if page<14 then 0x6e80dcc1b9037106e00dbc57e036e06da0db01b5836a06d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b0335 else 0x7680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb0375)) else (if page<16 then 0x7e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e29e01df03bd07780eec1dd03b907700edc1db03b5 else (if page<17 then 0x86610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f4 else 0x8ea11d0239847208e211c0237846e08d811ac235046908d053b0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810e821c8438086e10d821a8434))) else (if page<21 then (if page<19 then 0x96812c825884b0095e12b825684ac095612a825484a8094e129825284a40946128884184a10940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c24104810f7c120023f847e08fa11f023d847a08f211e023b8476 else (if page<20 then 0x9e613c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c0f99096e3e5425b04b5 else 0xa6214c0297852e0a5a14b0295852a0a5214a050d85270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a141a5828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f4)) else (if page<23 then (if page<22 then 0xae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a185420a82150029f853e0a7a14f029d853a0a7214e029b85360a6a14d02998532 else 0xb6616c02d785b10b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba0573) else (if page<24 then 0xbe217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a10ec2e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c11442de85bc0b7616e82dc85b80b6e16d82da85b4 else 0xc6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f2))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d03198632 else (if page<27 then 0xd621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b82190d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d03398672 else 0xde21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d702d7435b86b60d6a1ad035986b2)) else (if page<29 then 0xe641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6438c07170e2c1c5438a07130e241c44388070f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f2 else (if page<30 then 0xede1db83b6876c0ed61da83b487680ece1d983b287640ec61d8849807610ec01d7c3af075d0eb81d6c3ad07c50eb21d603ab87560eaa1d5066287530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a0733 else 0xf5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa668c840877c0ef61de83bc87780eee1dd83ba87740ee61dc83b88770))) else (if page<34 then (if page<32 then 0xfe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f881f0c3e107c10f7e1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af else (if page<33 then 0x106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c40108010ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f4 else 0x10ea21d0439887210e221bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c3e3085e10ba217042d885a10b2216042b885610aa214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835)) else (if page<36 then (if page<35 then 0x116e22d845a88b4116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f10fc21f443e087b10f421e043b8876 else 0x11ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa23504698bf811a422ec46893fa11a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822e845c88b8) else (if page<37 then 0x126c24d449a0933126424c4497892e125a24b049509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c4000906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f6 else 0x12ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937)))) else (if page<44 then (if page<41 then (if page<39 then 0x136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc0977 else (if page<40 then 0x140a27d84fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7 else 0x147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d0a191430285c50b0a15142628486590a111420283c5070a0d1418282c5050a091410281c5030a04140628085008a0013fe27f84fe07c013f627e84fc89f8)) else (if page<42 then 0x14f229dc53b0a7514e829cc5390a7114e029bc53711d9210029b45360a6b14d429a45340a6714ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a else (if page<43 then 0x156c2ad455a0ab315642ac45580aaf155c2ab455604f215562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e082854b0a9510a82a505498ff115242a445480a8f151c2a345460a8b15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a else 0x15e62bc85788af015de2bb857689f715d82bac5750ae915d02b9c5730ae515c82b8c5710ae119462b8056f8ade15ba1bcc56e0adb15b42b6456c0ad7158c44f856b0ad515a82b4c5690ad115a02b3c567178115962b285648ac8195e2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7))) else (if page<47 then (if page<45 then 0x166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bec57c8af815ec2bd457a0c61 else (if page<46 then 0x16ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36 else 0x17662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c689f517162e285c48b88170e2ed85c30b85170806d05c18b8217022e005bf818e16fc2df45be0b7b16f42de45bc0b77)) else (if page<49 then (if page<48 then 0x17e02fbc5f70bed17d82fac5f50be928c040405f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42a285ec8bd817ae2f585ea8bd417a605fc5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5da8bb4 else 0x186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c09211430206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fdc5fb0bf517e82fcc5f90bf1) else (if page<50 then 0x18e031bc6370c6d18d831ac6350c6918d0319c6330c6518c83be06318c6218c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31 else 0x44c32c46580cae195a32b06558caa195232a06538ca6194a38a06510ca41942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f031dc63b0c7518e831cc6390c71)))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then 0x19ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c0337c66e8cdc19b6336866c8ce119b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc9199004a46618cc21982330065f8cbe197a32f065d8cba197205a865c0cb7196c32d465a0cb3 else (if page<53 then 0x1a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f850a0cfd19f833ec67d0cf9334233e067b8cf6 else 0x1ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d34)) else (if page<55 then 0x1b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d74 else (if page<56 then 0x1be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37940db8de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db4 else 0x1c5e38b87168e2c1c5638a87148e271c4c38947120e231c4438847100e1f1c3c387470e0b8c1c3616c870d0e19159a386070b8e16220c385470a0e131c2438447080e0f1c1c38347058e0a1c1238207038e061c0a381070184b31c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df3))) else (if page<60 then (if page<58 then 0x1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e430fb039087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e30 else (if page<59 then 0x1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f else 0x1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e98471d783aec75d0eb91d703adc75b0eb51d683acc7590eb1039a03f47580eaf)) else (if page<62 then (if page<61 then 0x1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f16198e3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1dee3bd877a8ef41de63bc87788ef01dde3bb87768eec else 0x1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e) else (if page<63 then 0x1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a01fe3e607cb8f961f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc6630f6e else 0x1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc57b8fb21f623ec07d78fae)))) else (if page<70 then (if page<67 then (if page<65 then 0x205840ac81510292050409c81310252048408cc4b10222042408080f901e203a4070566101b2034406480c1017202c405480a101320244044807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe03fbc7f70fed else (if page<66 then 0x20d641a8834906820ce4198832906420c64188830906020be41780e7905d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d else 0x215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b2112422084390852108420883f907e20fa41f083d907a20f241e04fe907730f841d883a907420e641c8838907020de41b8836906c)) else (if page<68 then 0x21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af else (if page<69 then 0x226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322224440887910e221a4430885910a2212442088391052208440c8811101220043fc87e90fc21f443e487c10f721ec43d487a10f321e443c487810ef else 0x22e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ba915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f489e113b227444e489c1137226c44d489a1133))) else (if page<73 then (if page<71 then 0x236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c60544231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba1173 else (if page<72 then 0x23e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3 else 0x246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f4)) else (if page<75 then (if page<74 then 0x24e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234 else 0x25664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a9274) else (if page<76 then 0x25e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b4 else 0x26664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f4))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then 0x26e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a9334 else (if page<79 then 0x27644ec470613b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba9374 else 0x27e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b3)) else (if page<81 then 0x286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe49fc13f727ec4fd49fa13f3 else (if page<82 then 0x28e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434 else 0x296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b1475))) else (if page<86 then (if page<84 then 0x29ea53d0a7994f229e253c0a7794ee29da53aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5 else (if page<85 then 0x2a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f6 else 0x2aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b9536)) else (if page<88 then (if page<87 then 0x2b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb9576 else 0x2be857ccaf90efa2be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b6) else (if page<89 then 0x2c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f5 else 0x2ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b1635)))) else (if page<96 then (if page<93 then (if page<91 then 0x2d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b1675 else (if page<92 then 0x2de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b5 else 0x2e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f5)) else (if page<94 then 0x2ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b1735 else (if page<95 then 0x2f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f005dfcbbf177d2ef85decbbd17792ef05ddcbbb1775 else 0x2fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b6))) else (if page<99 then (if page<97 then 0x306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f6 else (if page<98 then 0x30ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836 else 0x317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987b30f461e4c3c1877)) else (if page<101 then (if page<100 then 0x31f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9 else 0x327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f9) else (if page<102 then 0x32f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939 else 0x199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd1979))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 37, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6565) : wantedMask i=outRhs i := by
  by_cases hh51 : i<3264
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
    · by_cases hh38 : i<2432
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
          · by_cases hh36 : i<2304
            · by_cases hh35 : i<2240
              · have h := outPg2176 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := outPg2240 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
            · by_cases hh37 : i<2368
              · have h := outPg2304 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := outPg2368 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
      · by_cases hh44 : i<2816
        · by_cases hh41 : i<2624
          · by_cases hh39 : i<2496
            · have h := outPg2432 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · by_cases hh40 : i<2560
              · have h := outPg2496 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := outPg2560 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
          · by_cases hh42 : i<2688
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · by_cases hh43 : i<2752
              · have h := outPg2688 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := outPg2752 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
        · by_cases hh47 : i<3008
          · by_cases hh45 : i<2880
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
          · by_cases hh49 : i<3136
            · by_cases hh48 : i<3072
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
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
  · by_cases hh77 : i<4928
    · by_cases hh64 : i<4096
      · by_cases hh57 : i<3648
        · by_cases hh54 : i<3456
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
        · by_cases hh60 : i<3840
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
          · by_cases hh62 : i<3968
            · by_cases hh61 : i<3904
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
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
      · by_cases hh70 : i<4480
        · by_cases hh67 : i<4288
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
        · by_cases hh73 : i<4672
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
          · by_cases hh75 : i<4800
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
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
    · by_cases hh90 : i<5760
      · by_cases hh83 : i<5312
        · by_cases hh80 : i<5120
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
        · by_cases hh86 : i<5504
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
          · by_cases hh88 : i<5632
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
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
      · by_cases hh96 : i<6144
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
        · by_cases hh99 : i<6336
          · by_cases hh97 : i<6208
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
          · by_cases hh101 : i<6464
            · by_cases hh100 : i<6400
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6558, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank68768) j)) : ∀ i<6565, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
