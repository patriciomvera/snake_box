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
    let pair : Nat × Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040432de6859060f0a060632de0266670205030708080a0401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0302019c2f8502bb01d30d0907020d0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070203b50818081a020309080301b5030903211808080804080b025b33a10401a4040c03030609021b01fb0801ce0a0808080f3903050c0203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060301b55b34ed1112130b0d080303b00451030402bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c0137a401020402040300,571) else (if page<2 then (0x19d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e07032e2d2c319f01b45730481107070a0c0401cf140d030531b8297e180406018732ff020832a701e0020701a70a020733d70180080e0208060435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a040503018730e11b028301cf1110080403410b0201d7190b04033e060204872f8503b3231d143c07022d329c018d3001cf051c010e0904018734c7071107070a0711300a0236d7032404282506023484671040392f060330a403834f2407071e070304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d0315070201a011130c300503028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139061103050800,560) else (0x3a03d61a02010c0602018732e71868601807090f2e0a0b0201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b040301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c07042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b03030402ae0201e01a020109030c090101d202800702081f09090e190a0235bd0e4c4001160807020f0807021c0c0f022c5b34ce09080e1a090e0907090b0d0102e9019d2eea03e80b2401020f020408041b0e0301c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482020601b433fb01b629120e15070333ad01cf111c03090807021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a07101605050e00,572))) else (if page<4 then (0x34b30198010e040301e0100b04040333d1700c060138060232d10180700c0606060301d709100f0533060231863b0410018c050333ef0f020634e24f01190f083007025b01f72f8502b301801f192808032f8502b3018040202706023192743b1804042ffd01f90f09100f060432c51b03cd021410080719090331b45c401f090b0c111f090236e605300f040336eb2b11031c050233fb300801c7040301af0848030301cf210b042005035a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106191006036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050333ac101001a1040501c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c020c0c050600,545) else (if page<5 then (0x36de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f1801060602028f31a257202818091723050a0204872f8503ea0c38050336f60c14240403028e34e80722180304070231a2572028213a0203080201e333d7106007070a0706122b030c0337820c2c020214060130a303832010081711500802319e5b200907300643080230a302db2820101f111f31090202a5328804082f202907022f9002f8041f14240f1a080231865b2011353b060331884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080230fc02f132101f110e020f300a0301c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090233a01c0464210341070201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b320600187070201b732f45036610502319368184057050232f7080f41073f49070202bd32ab401031400e1109080a03018733cf58080b090201053f0a022d2f33f1026319060433fe17020501cf020f030701a70a020733d70180080707020f380c050a00,622) else (0x38c044106090c060234d43209140403038c0441060e07060236da250335040303ad0403082d050301c708111c04033191247428251a0a070808030b0201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f070233bc10401808091f2e08022d32980401dd01ab090c0709031b020f0d0302d231f16711080611120603050e0c0236de241a031409060201b5018733bb14531809020d2905160c0101c0201c0304039538040612030315080130a403834f110e4106020130a202f1120d230817110806110c0336890253110e0a0730080201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030330a302f043030830a103a310082810200f080301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022f8503b31f11130c250b080230a403d21108170917080809022d5a33d118630b11073a0903019f210f030436ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a0608382001170714050b00,577)))) else (if page<9 then (if page<7 then (0x1ef010701bd2001b61a080712070301b5019d32b926013007030e09022c5b30fc01d35001af110e020f0f0306080e0230a402f1017930050302a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd2858030601e430e002e64048090827080433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f2404110904048631d97b0507370208080302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df1208062407012d018702d231a01426350a17300f09180f0923100101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa08190406050336d7030413020a02170a050e1f0c0101f92f8503b31f3005035b32e71868601807090b04290b022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f050302bc01cb2f8502fd024c0718090818180c024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f05035c02fd31d9780f19170a0e0903328a260e0c17110709080230b724740c1c251a0a0708081b0c0136de180c0c2c050236e313090314050301bb140c2404020711070c0c111b0702000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c18050b00,617) else (if page<8 then (0x31b87a060859050201f92f8503b337040303db31d45b09082f2a07020230fc01d3780e010908130c09081020071f0221120233ce06084f0403019e3190245b190708193f090333ce010631b87a0640170a060231b86f0b0e1f310907022ef002a301802f300f03070235aa110c04031d013208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010809182008022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f320700804024331d9021c1f061a0a080301b401b733b50f2f070a270505072b0c0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050103ad30ce3017100801a0070202db2820100817113f080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030401b52eef03da10180503018c018630a102db106007070a08170b032d5b2d32d357204039080435a3071110040433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b7280818040232c668301711280603018730fc01d2019960010204070208071809170f022f8502b301801f211b140702029059019d31e170030c21070f0a034601dd01af111f080711080230a302a34d4b2830060334970807110f050201c11e120e24050600,657) else (0x36de08020536e303090318050236e6090310040336da0421030436e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b204205405045b01f72f8503a3101f111f080236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f101503380603581f100804032f8503b31807110718070231bd01e01f063b050a181108170b0202e833f21c070403028e33d1019c0211050201f62f8702ea1f192f1110080301b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060236de1d07030336da1c09030436e31804030c05022eef02f0431f070a071107090201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e3080403040333d9770d060121060203a4180403113f060133d23037030331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d43702043288301f10081806032f8502b30180400404029030fc03d2110707020f083c0a01432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a012f853f02fc2f180504019d5b2eab028b260a0180171807110807350e0130a302a3671907083130080230a102b318182711071140200a0231d803cb07110707111133050a00,578))) else (if page<10 then (0x1f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c0702038f050c10020d050c30090201e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c67050332d470103709050231d901ef02070601090810031d5602530e0102b343020402db1b3d41040201b632fc2040182206022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050234a21030480216060436da180409035006012e2d30fc02db583e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090130da443c1f20081901021c09084b0d0133a31812025a18040849090136da15020433af01fc0c181b4d0c031848050b00,601) else (if page<11 then (0x1e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201e330fd02ea6711103f070331a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c0211707040301c01722030401c0201801060f020808000e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018060141060600,472) else (0x33d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e0011701020411070133ab5001af11100f11010e02030d0f0d0101b22c040e050e060201c0201807040301e0180304030e060131bc03ee11030701ee0280070a2c040f070432f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06015b019d2f8603a32f3f29070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150505019d30e16001900f091f0f0a100a0336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204080700,598))))) else (if page<18 then (if page<15 then (if page<13 then (0x1b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df586805032f8502b31801211d11100f0a0e213f0d0230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060210019f070a040a061d0e050b0b0201895b30fc02cd041a60031c090f290711080f00,591) else (if page<14 then (0x1c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f070218080302eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408474006012d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060101862d32d3481f0502031d0a10050a09011f0806020f140333fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c07210f110f0802039b043e0e21080600,516) else (0x36c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040201f9010d010918160a080231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a0e18070a0600,463))) else (if page<16 then (0x400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a0710060404182504060e0403080301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c0700,536) else (if page<17 then (0x451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070133a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c0109070201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030d0600,428) else (0x1e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f0819480820080101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd0968180402107040102f060310080201c0300f030301c0350204020a02290a09060201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070231cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc023133020186020f0900,438)))) else (if page<21 then (if page<19 then (0x2a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012d2e2d339b0e172308070e13010e070a0e020f2e0a14012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18040302060202040408030101bd12111f040332ac22019e251a0a07100109050b0101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f1822060230a302cb0e0130181007032f8502cb300f210712070230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c100700,559) else (if page<20 then (0x31f301b820081949060231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b0303040418030136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f0902018060071805130603018060071806030f29080202ff2d2eac02cf0c10601f07201a0b026e2f8502bb685820100f110900,453) else (0x39901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090510080132ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f08020711070903110c1b080202a4601f06031c1c070301bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a76977201005025e04018d01f807112a02040f0503080d0201e32d34c7071148060301ef382801980721171110070a024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03012c5b32ff01cf08090e1108025b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030110900,569))) else (if page<23 then (if page<22 then (0x180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136ee042a030123060136e4010534d4010503a10105039637020432fc7d0334040407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206022d2e32b141028d0a79030e360a030390281409040436e3010603a5010603a00106039c3804060e10140700,439) else (0x30a303a317086110060130fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e040814015b32ef0d010908220e0711080907071806132912025b5b2d2d30a402ca010d12220e071108090707110d2a110107170131e120018503023288010431db047c030231df40037a040340107302040501329f035d20040231d90c0804030c1f7d0804329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070201804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e090232f11b03d21230070713160900,488)) else (if page<24 then (0x1b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef039023030230a3018b01c03f0908100808022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a10190705022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e0301019d2eeb02f40109071808111f0a042eeb02f510180811120d0a0e610b0101f92f850204028f432eac02f279050201b52eef02f21069050202d12f8602da21070811100206070a27480e0102ea20204604022eef03b30203039023020303ad02043d04022ef002ae1c460307100404070901260d03028f31c80109080817181012111506430e015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c30070133cd1051030232a738312804012eef03b3020302f0435d23040101b55b30fc02eb600711070918091f0c0130a302cb0e310a0e0908070a510b0201b5019d2f8602ca400a0707090802050a0e02030c240e1e1401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f03060818180e00,600) else (0x33ef0708090720060234c2087803030851271f040232f70187161a0402590e2018040234b377221628050132be0e0377392706012ef003a33737210501329118020333ae0612030333b80e6f030240010208200201348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d24108040301c01f1207071006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200202022f31970298271711380a0e421701060d0108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b3502190800,523)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x3c01031c0402027c01033c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805010232cf01f807110e06025a33d77908100741070134af13018703022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b0801028f32cf7a7e07151b0702348101042f33d4019a03032001030810020230a102d843201f19060333950293202048070a100f0902020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f747205028190600,416) else (if page<27 then (0x38d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03012e349a650a7207110d033d0a015b34ea04033b05010180601f0603083507011030020134c36007110706122e080101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f03060833070220200202600103201e021b0400,460) else (0x19d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030101e430fd02ea1f21200711100f2c0b0102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c71820111306011010020101cf102003150c06012020040301018061021c03063807022d2d01cb309372026c100f09012c1a0a1703100104ac010230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101e331bd070401090c08070510080721010e1305090c0b25160101f731b7018024040130a403a9085f09150601039d0105039801050394010503903c0311101c0600,511))) else (if page<29 then (0x1c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c57382006042e01b633c90c7207110f180a0a0335aa08380180040534a30608783705060434a30e77111215030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e07022c5c2d31d7018a483840201f050c102007202907091301308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030102043c030120010302083803012001030210020208083003013e0220030134e8437e0a080d23070201fe0109052211060201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f030320200203010180601f09090629011f0900,535) else (if page<30 then (0x35ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d08012d01f830c301804f0208071f090f0b0201b543319742021c3007032d33e960220e0706020180601f0a0806290701018901b532ac4808304e31080232ac0180470830050233ac4706020927060230d22a3101f30c090c0e010914371305090c0b2112010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f050202eb308502e73f1107101101073f090c02432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c04035b5a5b32ef0c0109081f1137180702170a1002018040013e050517070135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050235af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a02b0042c02085620080402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af010734b07d0207359815019b030634a50477202003060810200a00,639) else (0x32b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070130a402ca1f204859060132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f4011072008025a025930a402ca201f190f120707110f0e025b5c30fd1a02b0020c121f053c0b065b5c30fd02ca0e121f03020c0710120d075c30fd02ca0e121f28080a0707110d0d035c2d01b530a201d2780f111f190f120707110706023913012d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f090137090102bd30a202ca200817190f080a0707180605023411010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f05050730200800,557)))) else (if page<34 then (if page<32 then (0x36d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca430607018f05010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c018271805042704141809670601270414180a66060132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b10104102802022f8602ca204712050331f0054a0a040340031518030726070203c40103254002010404380301020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb4f20210600,459) else (if page<33 then (0x8010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b4010240010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106039e0106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d0710310601028e31d901f00f21203c0c02220a0236da0c09030434e04d0190030536e3010603a40106039d010603990106039501060390080403210502039d0403101105022d33a80288091003050102040520240d00,388) else (0x30a3038a10030331e037020433ad010532900709200402338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a105633050101b55b5b30a102e3081f2911070721300d015a33a026182f1029070101cb30a901c0032e303f07022d5901f731e9070702212f010a0c04250e0201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa107613040133b209710303370920510612060130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d080431fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011040270300,524))) else (if page<36 then (if page<35 then (0x319c435f0302400102081002015c2d33a90180780a023c080233cb04086a061018200f09015c2d33f82810304807035c2d33f82b02047807420902018d01f90608090e2307022d33a901f80721050301f807120f040334d231780e0e0c21070235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e070707014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070133bb010332cf402069280500,456) else (0x5c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235b2721d030235d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040231d908780f040234b3010401e333d5027e040335aa070903022d35b0020334d8010333fe010331d9018702030134a93057040308010335b1010434a901860108040201e334ce090740050110010308023e030110010308043c030132ee103060040202eb30a202ca20430412071f090232ac01804718380501184f0709093706012ef003bb0a0d1e050202eb32ec204712071f0632090133ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee08300402308803ee081020050235aa0809101718060135a301020c082b0213290900,413)) else (if page<37 then (0x1fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe01091820050131d76b3f030232c2132c0c0401338a01044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b0401019d31e530020a070c0c0a4d040a0c0131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b1018740290600,425) else (0x35af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e0a0a012f86028a019f08191f29070232f37c0708091818070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607020180403f03020408070131f32071030232840f280742050235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e022f0300,517))))) else (if page<44 then (if page<41 then (if page<39 then (0x33c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c6373007090501400808030134a220204838050301b532eb0f31192f110d1a0a06310c0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e1040115007012d592d32ab018f100849080401862d32ab018f0407339f1d1040110f09070201f00f03020438060132ac018047183105015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b1d300700,497) else (if page<40 then (0x1b70a07070907120e1110180a0c01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50802014040020201c1370721210502780103380802020404020103da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a3224510310600,420) else (0x338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a1705043c01071e2102070e2e03070705053f070304090712070201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a02071127030205070722470a360c00,597))) else (if page<42 then (0x33ef01021f02011a07022d33a901ff080404348821780e011906035c2d33a901807818060435a3010633ab01072d33a901f807110504019907070a040433ab01ff080910050334a57e07130e050333cd0183180904035c33c90c7904075c328701c00e121f0504081027100806030f0301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070235aa1818030333e76007190611060335a30721030432cf01f807110e020f070301ff081a0e080a0601400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a080201fe01110d0a19060201fe0111170811060231d901ff211a0630071008091703070d0135aa1030481e1d0205080135901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180604018a34a040480908100f1101370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c3040878360600,534) else (if page<43 then (0x3801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030040332ac245b2008194907012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030135ad020183030335aa1030030435aa202048113106010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050235a30711030301fb04080910050208105a0620050334ce10111f48190807025b33cf0f2020292607035b32cf01f807110e06035b5b33c90c720718020502210b01080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d09012d33a901f80721050333d4730711040434a0112f48090810070301ff050d0f0f1206012d33a901ff21010e0210080132f95506570402338c42061f3805025b01870233c90185080927080232f30183081020050201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d06022d35a4060816050301ff0e0a0c1a0a370700,526) else (0x1f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030434a240020535aa202048040435af7c07030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b030335af01830205018831bd1b02ce2c08381808090a0377060308040333ab01f8070a0710060234ae106519040301885a2d32cf780f092c040807220707120f0301f807050d040332fa01f807080a0f060235a307080b0e050201ff030e030d0502038d0713020c05022d5b32b301ff0918203007090535a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e08030188018731cb018478030c092c040807220707150a11035c33c6211f4811080602200a0131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040333d401f8071110011f070101f807030e13050201f80711070c1d060132ad181b03d002050c0b050c140b0101e332cf7a027c07110e11090233ab01ff030e020e060301ff03110d040334b201800870100f07020f110a012d33a901ff21010e020f080132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a071069370b00,556)))) else (if page<47 then (if page<45 then (0x31b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f0331057040238080201040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a05022f32cf01970810311807033e0a0131f501880f084019070938090131f501882848071031070132c401800f10021f060235af7c07030e050201f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c90206018732cf01f8071107070702338e07120e0a10050a0a0e08090806220f0130a102b30180083805022d31f101b80187091926220707051c20380e00,539) else (if page<46 then (0x40400202023e023f040001fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f11070134c901021f02011a033e090031ae01c03e0101820501018001015a32910410400501380101404002023c040201018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e203b0f00,503) else (0x2a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30911801c02e1109070331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e480801180e19070a07090502120a022f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091801470b01019d2fd502023801c003041f021e020711263a100132a7102831040134a3013e0504010e2217090201ff0302040830060110070220071107120e10290b012ed44302b348282006022f120e182105010110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c1020060105650214040108182f1020094007000180010102043c030103f001020404380301040c02020808300301019d329b096c040230a103a20266023f0600,581))) else (if page<49 then (if page<48 then (0x5c32fc0185730705042d33a901f9030533d801857406040435ab027e0511050333d77106090805032d33a901f8070a0710070201990711020e050234a77c07070e0c060201e32ed302cf190e09081f18110a0701e32ed302cf2709081f180809110e18060317100101fb0411030301ff05030911050234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c06012d32ab335301ff0513095710250b0c0102eb32fc3027120e1818080233ef071f030333d10197071104022f8502b3018040040334a506780e040434a70183071a040301ff0503190f050201f90611110e05022d01895a01f62f8501eb180190080710080a0e1107110708130134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12013c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e04035d01c0112e09081060400900,564) else (0x41c02021010600301202858030101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db275019060210670709091f060101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d00105018732cf01ff11070719070134cc0c0c0c040235af7d0c120818060133d40104318a0180083804023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c030534881d0183111017410700,482)) else (if page<50 then (0x32b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a01802012001020801020210020160200202101002021008080301038661081813050601018004040301100e02022d328402a70806425707031801030801030e0a0605040302060202592d33ba10610c180302470a00018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020160200202700103101002027c0408030133f006021d11050210100202100c020218080202180103080103040404030101d127020301e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030101e301f631d9183867060140200202021e60410400,378) else (0x33ff20210e1806030f080120010308020e03012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07013384403703032f338c092807090f0a1509034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c04480d00,457))))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then (0x1e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d04022d35a8020333f610020232f50878030335b250300f040233cf06027e040335aa0104038c010434b177020432fd284f070905022d35b0020333fe010333cf010432f50187020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134b177070207051b070133e767100917050130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7670204481f1f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110490700,376) else (if page<53 then (0x100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a0102b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0131990f02b005040c080403051f220806022b100132c51b02ce018c02081b070101f00c03091805011802ec019a144c0500,542) else (0x1d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030102040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a0b0101f00e0109184e060003b20102039a010202fd01021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04204d0400,410))) else (if page<55 then (0x404020102550200349e01022d33f502022d33f3020233f302018003012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c025b319702c80711073110010e230b02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408510400,411) else (if page<56 then (0x1c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0202eb33ac100710120e11080301ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180804550400,394) else (0x4100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef02ce0c190b1d1007080a0a022eef1a02e120100f09012c0901020220030132c443280201fa0f30180907120e1e0d011801012eac03a3102716050135af7c0f0c0a050131b41c2047080a260608015b028d2eef02da210719100f0a27050c011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f0701300a0e03050a070709071206020a0e10080a2e060108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d838420303081808030101800103200206590400,435)))) else (if page<60 then (if page<58 then (0x34c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a0132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a033818020301020b0a07090807120707220c020711070c050711181909021f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702bf1704055b319702c80e1138060301a001901f090f19100f0803011e0a0737080a070201b430bf02bf170a0741070302b00e010907090f070502b00e0a0709080729180903011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de09680602100601338d184f10040235ca6707010809060101e130ed5046019a100f0702080a0731995046019a1f0702010304161a052211081001045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e025f090001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a09070132ce7b0e700601070e065e0a000180010104021e0301040802020206180301181b02d1018d105d0600,579) else (if page<59 then (0x40418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d08010401dc041b0304020434043c0b0101e01f060338050301e01f060b040401ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f014039600600,509) else (0x8080202060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd0180030135a406021304012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c0272030301b60a300807180a150c0902018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030101b534a5047720050102021c030101cd2ed803b21f040233a50105292f120e040235ab027b080402020618610400,371))) else (if page<62 then (if page<61 then (0x5d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a40304019c31d908285f050135b208480302019d31d93003032e01e033ac03040328203f0401019d32890f2030050133d70277030233a7010332d451020332fa2b4f03023289202f10040135b2082850040235b23020300f050108020e03010804020202020c030131d908483609050101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa0104039407010804011004020202020469040002e92059030131e01018080b06110e0a0e0a0201b730a202ca201f190f120707110b0130a201d17920380f120707070a680c0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e02670300,436) else (0x23e3c02040204070108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f080135b1010433ce10020334b1094003025d34b8202004025c31d701f00e061c200739090135ba60020201e333de401920050101e3329f01f00f180a17070134a9087803025b34ba71030235c1403108700500,412)) else (if page<63 then (0x2d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c0601073a0e03011c03c9020232e1038b3e030232e102ca0e0109180f0908101f080c0102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b000180010102060277040001800101040206030101885a2d33df1b1508073009020404750300,488) else (0x2cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c0918202a08012eef039d022604012eef02da40080402010202350b0423070101c0300807040201c0010538060121040102cb26190908101a07013f05050711050328170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020031d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a090233bb01f00f21031d013108022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020201807b0400,494))))) else (if page<70 then (if page<67 then (if page<65 then (0x1c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e020807080301f10703042105020804030d090204251c09020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050704019d2fa002d70a0f070a1002030a0b03029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108060101870800,511) else (if page<66 then (0x101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f060332fa29080a0e100807032f8502d9220315080a060806200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f310e210101870900,481) else (0x1913f0a03050707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201c31a020501bd0a160a180503019f1038030401af1120070a050331df1018080b0608090803019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050332fb11060a16110e070402b423020b131a060501830201be140c030e0905020a031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c0380601052306022020020218010230100801870400,491))) else (if page<68 then (0x1b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504041b1b680401d317020c08040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060231d802cb0e010907061208055538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030402cb260a0f07050501e7040311090f0a01870800,536) else (if page<69 then (0x6001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a07210f01870a00,385) else (0x2d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e06021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d9210205073012030501cd01db02060e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c907111038071201870800,481)))) else (if page<73 then (if page<71 then (0x1c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d080707032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c1103045401a803180407030c0c0920040604019d2fa1018801a80e01211602080a03070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022601ca0f071008071b052201870b00,500) else (if page<72 then (0x1c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e0702018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a030601880a00,574) else (0x2b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f1003050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e01880800,460))) else (if page<75 then (if page<74 then (0x2b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5300c030918018c0700,408) else (0x2b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6300e010918018e0700,467)) else (if page<76 then (0x40010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c907181819050331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f01040801910900,437) else (0x2b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f0302031040070120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd40020220200202018731fa020330a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e01910400,400)))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then (0x200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb28170321040301960800600101080102044002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9180403113001940700,406) else (if page<79 then (0x1f807051d200502021e02014f3c26019a03112b1117090110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a2003022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d7101811072906015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b51808030140040401970400,482) else (0x1c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e231e01990800,389))) else (if page<81 then (0x4100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c0402019b0400,429) else (if page<82 then (0x18b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c180502201030019d0400,461) else (0x801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c030120080202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003061801a00800,380)))) else (if page<86 then (if page<84 then (0x2e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f04190802028918070514050201e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001a50200,422) else (if page<85 then (0x2be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090801a90500,411) else (0x6f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa01084001a90700,395))) else (if page<88 then (if page<87 then (0x1f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f09031605035b32b101f00f091801021d09017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae0700,492) else (0x3e010302a607031502190208080101fe0105011b050301fe010e0a0905030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306182001b00700,438)) else (if page<89 then (0x1f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a060108380801b70400,486) else (0x1fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013908012501f803040701020235090101f80703020c3001b80700,502))))) else (if page<96 then (if page<93 then (if page<91 then (0x100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf0800,376) else (if page<92 then (0x34aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100801c50400,323) else (0x2ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce102001c90500,367))) else (if page<94 then (0x1892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af18040201d40500,341) else (if page<95 then (0x1004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c02020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f8502f001db0300,329) else (0x282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020601e90400,303)))) else (if page<99 then (if page<97 then (0x1c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c9010101c602bf020035a0010101e2010101d9010101d6010101d1010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb02990200,280) else (if page<98 then (0x19c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001ad010101a9010101a602df020001bb010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d002c50200,282) else (0x19c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd02000195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019d0101019602ef020001ab010101a7010101a40101019f02ed0200,282))) else (if page<101 then (if page<100 then (0x7201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a003910200,254) else (0x3303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c10200,218)) else (if page<102 then (0x1533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013703e90200,232) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014333bb0200,168)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6565 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6565, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨451,0x1a6c078030013208703c8184092041,59,0x5ebc24717ab29aa5388c5d90d0223e4044c7598c71a4c42984398ca91b2c2f78a8c088111183d580e18f50093061d8c24982719ca5304bee0f7c20bc147cc4b989631263d507a28ad01ea466905f30ccc1f5a00349fb19a21eb43af45898c201c6859805a717802d2065f0cbe9984⟩,
⟨2768,0x1ac8d4de7403200d106682c0140091044021c0c205f,6,0x37e871920f435848e61318⟩,
⟨451,0xc804c821c0f2061,55,0x1c6c35d8d33030a349056807820f08365881908730930125083115181e5413b44d389e415c2236c4ca189930f060f4c0999a41bf04f987a90f51331c328c0e1997c0f6a5e005a716601c6865f4cc20ec318402c4c5c719941eaa3b0875e800d27ec3b2cb480fab⟩,
⟨258,0x1a6fd2067f72ec0f106b83201740b0054827410e08003c81840b4049,40,0x1fae457868198ea263428b88688494221045d80810f85148637cc54f0ccc19d46130c4c95412fb437306988e4404563eb4b90024c1b603b2cb480fab1fa208b0cd2000d33386650cc7998c⟩,
⟨258,0x33a20f106402a410e0790308168092040,51,0x3450ad1930224a84c681b200621b0a3f68081143a2a0e16e4b901746164639107e88d31030e09306e605f30b9c17e02fb822b045836c00b68fad010400347659690038665f85ea8ccc330633a8c2619a433385504bed1994331e66305eb0fab⟩,
⟨258,0x19d1078832015208703c8184092040,44,0x32a838a4981131a20be1f603f8006a1fa2541c7ed014a06c019945918b890d48177834e0dc402045504041000d0ce84fd8765969003862f546660cea2fb437bcc03184c31326690cce1994331e66305eb0fab⟩,
⟨258,0x1ac7ce883c419008703c8184092040,18,0x46b8d850456217c1030cbf02046690cce1994331e33a8cc60bd61f5a00347d58ccc⟩,
⟨258,0xd3683c419008703c8184092040,63,0x59b0b218ee732d43e04b8c0ae72b84015c6dd95431fac019c24d0d963340386cbec02361a483b187600fda1b3604040309992333801741170af1312e6124cd2198c00883c7cc02180330006018cc7814a06c018d00ca85f90fc85e0071a197d020433307d68082001a5a407d581c333326644cc7198a⟩,
⟨258,0x69b41e20c804381e40c2040,61,0x107d1a2e46f4c76903821b25424645172024a851000478fd10d9e01e003a006b02961da898d1310049804c8c0303480476668424a19a40c6837285228f6c016e66702fc997c1b6007f86fc8f7a2fb46650cc297801c6865f4cc78bd717ac1f846508ca202043eb40068ecb2d203eac0e18f65⟩,
⟨405,0x69b0180040,4,0x2cc02f48cc21690⟩,
⟨2958,0x33a20c804381e40c2040,64,0x24884bbca570d1512383cc092a143a330c24b04058ef60b722c8c7700d3a1c883f440c3824c1b9817cc2e70364102431f0115822c1b6005b40310220040c088c5820df30d486264c260caf1d7466907aa999c3328663c7038ca21eec66307938bd61f5a020800686741d965a400e1997e17aa04080ca8fab⟩,
⟨559,0xce8092c1e009803c8184092005,16,0x490669075d0044300c08b80a50360045e020871a17800fc8197c2fc997d⟩,
⟨258,0xc804381e40c2040,17,0x6631eaa5f68cca198f194208bc2fc8e3432fa2e380810195001a5a407d581c3⟩,
⟨165,0x1bd7d4de9bb3a20f1060026010e0790308168092041,61,0x17d323783f5c92a1720014a16e47e88187044a1de098d05ea0a3e05c06dd82031bdc5d34cc918090bb2386ca8219a02fd23b5067305f30bf017dc2fc8ceb19ca335c66a8f2a15fc1a3c0a5079904106264c3c183d300c5fe400686741d965a405898c20332266386660be41f5a1f84cbf1981⟩,
⟨165,0xce883c419008703c81840b4049,74,0x90094d531d64bc0c5e98bc317646f47e812541b8a16e42ab81840430046c6e50778263417a86dd82031c365d342f985f80bee17e424d0d240d1e17640a500be032860f0c0218762fec6124c039898312e6258c498b0319d66680aa2199218846670cd200a532fc1f84cc08be4160c3eb433a0ecb2d203eac5898c2033326644cc70213020400340e18ccc⟩,
⟨190,0xd378380100079030816c09201b,5,0x19940d48663c675198c⟩,
⟨165,0x67441e20c804381e40c2049,18,0xc02987702ce1a502ef07e1330202f80528ccc001a19d076596901f56070c6100102⟩,
⟨368,0x69bb3a214008c030013008003c816008203a0100070022005,9,0x6ff0b6613b005b067427ec5a405899981⟩,
⟨391,0xce8e5dc1e20c804381e40c2058,62,0xa848a420d8c16441bb0570060e19e42fc13f632fc6604bed0c8a1eca3730126023b1f0a2bfc08b0ef91ef437bc722055d18c83b8457518991626303008d8fad093405c00c30dca1b601a5076598780d1e19d0c1e9806001a5a403cc99a433386650cc78ca13308308008107e103863eac65100a5⟩,
⟨391,0x67441e20c804381e40c2058,62,0x3b896b222e86544c8398ee31d663a88688494030e12680b80e440aba45dc08b0c641dec3be47708f8515d42bfc11d81860498046c6e50dcc1b60303034a0fad001a3b2c5898def300c61e0c4c868f307a19d0b480c8a0f326690cce1994184004083f08ca203863eac7bd198f19423d94cc200a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨165,0x33a20f1064021c0f2061,13,0x5de1bf2197c0c3998f3302328465100a533085a407d581c3⟩,
⟨391,0x33a00c804381e40c2049,8,0x45c082800696901f56070c6100102⟩,
⟨165,0xf1064021c0f2061,76,0x1464513442b14e32b2e4360ade95be31dc63fcc7d0d141a2a3bd892a07211df23b847c2972026341b3c35d8aea15fe39107e8824c07146264440023b0aba14a8cd205b017e237286e60f1f1e5401e0cce05701b6030301a401fe3328663c65081870cd6057008b863b165c2c182fc87b52f002d38b300e3432fa02947d68082001a3b2cb480fab03862c4c6100102⟩,
⟨86,0x674419008703c81840b4058,43,0x1bfc33b09a3030860f0c0385ce04926260c4980721c362c0c02b0223334032bccc90f52334808201000ca1331e1f84cc08ae3160c19d0b480fab331c084c00681c316103c9c052998418403eb45898102⟩,
⟨302,0x1ac7078030013008003c81c80d006102d8160092005,13,0x19a430f004b834a05de0fc2660405f0ecb0d184fd833a1690⟩,
⟨86,0x33a20c804381e40c2058,32,0x148e362431881690d2466502ef198f0fc266046508ca2025c1aac35680560ce83b2cb480fab331c084c00681c316103c9c052998418403eb45898102⟩,
⟨86,0x19d1064021c0f2061,13,0xdf90bbc663ccc08ca10cbe381c666005633085a407d581c3⟩,
⟨86,0x64021c0f2061,19,0x663c6508ae30cd618ec2fc822f1c6865f402b00a518402c4c08101c31d960034b480fab⟩,
⟨165,0xcdd099849614806d82400d006002c0124088005,9,0xd641a000d3c07f036a09285090bbf13f6⟩,
⟨258,0x19ba13306a42900f207083681b00a904d826410e0680300160092044,13,0xd641a000d3c9fc80fe06d44e8024b939c319644b4c74800d⟩,
⟨302,0x353a0f107083601ae0a904b021c0ee06802c0124088008,15,0x45dc9b68ef91ac431f01a7834d30986690cce0f852a825f68cca198f⟩,
⟨165,0x1a9d13303c41c20c005c02a413209004381dc0d006002c0154092040,25,0x104117a6409824a049706bc04b8882174627b60294041169017aa6130cd2199c1b98086000690622a825f68cca198f⟩,
⟨165,0x33a20f1064026410e08003c81680b0040,47,0x290c5180bd426b04f6c8ef91e7319263d4840907e31da63a48e7903720704b2897b80a52a8241887c28a4710be2c7c6f98a9e03a22c1800699831e403288759805633426634bed189933486670cca0db0331e66305eb0fab⟩,
⟨388,0x67442000f1070836c1800b805482401100870340160092040,25,0x15a01a4a40dc07f150709282f50359977e001a19d09fb169017aa6684cc6984c33486670aa097da3328663ccc60bd6⟩,
⟨302,0x353b9ba07883841b80d806b82a413208704081e40ee0680300160092044,15,0x39d424b975e06bc3f5c0970f8401040034cce1994331e3f688311104⟩,
⟨391,0xd2089982900c003401800b00490220100022005,13,0x1411164634003508d640a0c0d3c1a880fe06d419d09fb1690⟩,
⟨258,0x33a20f106e03501800a904c824010e08103c81d00d006002c0124088040,37,0x104117a6479c24a0497030e541c8a68102148e294c579012e22085d189ed81842a8241889de000d27ec5a405ea8eb333426634bed184c31326690cce1994331e66305eb0fda⟩,
⟨83,0x69bc19008703c81600aa029,17,0x53069e0d341b080822d203eac790184c33486670cca198f33180860651000d⟩,
⟨165,0x19d1078832013208703c81680b0040,35,0x4f6c750822d3276449c98f12ca25ee040842f80531fb4029472202181b9437301158db01f5a00349fb16901e40328875980562fb46690cce1994331e66305eb0fab⟩,
⟨258,0x6b274819d1ca403c41b40d805d02a4140099,5,0x150727425504cca17da⟩,
⟨165,0xce883c419009904381e40b0040,48,0x1c5e51148109026318e3a84804993e20bc426424a09e41fb4039c0dd01d11b2c217c1030102164665ec5c493db1c661a707168dc41c640294006867427ec5a405ea8f2019443acc02b0def30546690cce1994331e66305eb0fab⟩,
⟨165,0x67441e20c804c821c0f2040,67,0xfd4692811a25b002207178dba1486408481313be31a44ea8c639023317840248e7931e20bc41ec491040e092824e848309e401ce06a80dd085f02042c8ccbd8b891c661a703528e2d1c641aa465e0ccb1c260294c2c182a334866706f797da3328663c7598ca21eec66305eb0bd51f5a003433a13f62d203eac02b1983⟩,
⟨388,0x69bb3a220c06d83001200800248104070005,18,0x33c06ff008c13b01b504940f7a2d30bbf146a289019d09fb1690330260e4bfa97ef⟩,
⟨391,0x1a6ece885001d00d806002ec152099048021c100041,11,0x1cdc3de8a1f0d621abca0789c60ce84fd8b481981⟩,
⟨404,0x6c8b4dd9d110603c81e20e807083001700b005482641200870400124082038,17,0x18cb272c63a489010302082061c9ed0184001a4fd8b48198e331466108311839⟩,
⟨451,0x3757b22d3767441e40f107403841800b8054826410e08003c81980c806002c015c092041,29,0xad81fa23f5cbcb97981d124f608f398c920fc63b4c74993e239e3b4084b131e2594065081c0ded27ec5a40573106215fc6264cd20b13⟩,
⟨404,0x3645a6ece888301e40f107403841800b805482641200870400124082038,10,0xc3950427b406500c2000d331c6628cc21839⟩,
⟨451,0xd3767441e20c804c821c10007903481680b0049,55,0x5e605590e8914624f609ac11e723be6324c7a908120fc63b4c74993e239c40e07681096263c4b2897b81941f0a2bfc6e50da30386339857f189933486648cd0106215cc394c7910ceb1e3a335c66a8f1e1e543eb49fb16901f560158cc8998e3314661058980a5⟩,
⟨512,0x358e0e004001e40e406803001680b0038,11,0x378076c0d971de637285798df331326690cce0eb4⟩,
⟨515,0x1a6ece8836c18009004001e40d005a02c0124082005,23,0x60f4cd2073d33242d98cd00af315c2625427604940f7a06105a6177e28d45120b48198e331466105899981⟩,
⟨518,0xd3767442f00d805802a413209404382000f206802d0160092041,12,0x23c0440c50e8a421f0a29ac6f9998e331466109de1062⟩,
⟨404,0x6c8b4dd9d10bc83c41c20c005482641200870400124082038,11,0x3d100ca19a4312a62647b293bc2fb06638cc51984⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨404,0x1b22d3767441e20e106002a413209004382000f206802d0160092041,17,0x20626a637b46dd8da31b942bcc0ca0e1b27b45a40cc7198a33082c4c101800d⟩,
⟨404,0x1a6ece883c41900a904c824010e08003c81680b0049,49,0x140e29385410c7714c5207e5ec8a580d962f4655041100dab18f837807838ed81de637285798df322ec6264c261797148466905f08a6c333838700ca0203001a4fd8b480fab04002c207d681c316260294cc7198a330801589de1062⟩,
⟨518,0x67441e20e106d83201800a904c824410e060,45,0x11162f5a53d0af795bd2d605c309ae926524ac51348ef954a20f641f8b9198e931f8473c83790122f3040c0820953f224e40e074486b3284851a8bbe17510ce84fd8b4813bc20c4642cc9f1954212c4c7897b92ca⟩,
⟨520,0x6c8b58e23007883841b40b00548280132087,7,0x40cc896953f27b45f609de1062⟩,
⟨404,0xd3767441e20c8054826410e08003c81680b0049,26,0xae0953f143629085f10be114d808201031954212c4c7896512f703283eac1000b081f5a070c58980a5331c6628cc20056⟩,
⟨522,0x1a9cce8832015008003c81a00b40580248104060005,19,0x37cc0338d9e312c61286e518273050609019101e516103eb4589819b06c22228cc60082⟩,
⟨404,0x6a733a20f1064026410e08003c81680b0049,47,0x60bc2c11893152c2a645210dd30b60408881311e7318e402470d931e20bc2d0c34c069b1698172445509a6138c279010501d1111406501000b0803863eb4006867427ec5a407d58056331c6628cc2066a16260294cc0998c⟩,
⟨451,0x1ac8ce8892c22010007e83c41d00e106d82e0152090044021c092041,20,0x1a4856cc3ad90312a0813b024a07bd0d662d30bbf146a289019d09fb198a33086604cc6198f⟩,
⟨522,0x33a20f207883a01c20da06c02e81700b0054826c132087,7,0x632c9cb18e9224040c08209062⟩,
⟨547,0xd9169bb3a224b08803fc1e40f107403841b40b805802a413209004381f80f80660320168092041,26,0x28300372bde0da83de914409282ca035886af281e597c4e30b4b0414627476a93da1ef0003433a13f6331c6628cc21981⟩,
⟨547,0xd64674449611007f83f41e40f107403841b40b805802a413209004381f80f80660320168092041,20,0xeb634903f8165f138c56d0896820a32a24f60c7598e92068088c9fb198a33086630cc79062⟩,
⟨547,0x6b233a224b08804001fe0fd07903c41d00e105c02a413209004381f80f80660320168092041,34,0xaf7915027b034a0cb499671ac85c742818d24006e1d6c3de94110d621abc1b515532a081268a7694ef13c8088c0e1800d0ce84fd8cc5198433026630cc79062⟩,
⟨547,0x1ac8ce884001e20c804c821c0fc07c03c81a40b4049,33,0x15c1041065501031096263c4b2897b82232ff23f5c7e899a4332466807298f2219d63c7466b8cd51e3c3ca8b480fab00ac6644cc7198a33080294cc6198f⟩,
⟨557,0x6b23536100070036c1700b0054826c11008703c81a00c005a02c0124036011,6,0x2568eb41cb83adccc7177c⟩,
⟨558,0x197604801a00b004d02480c0040005,5,0x17f830961d6c07f0494⟩,
⟨559,0x19d108003c81e20e807083341740b805802a4110087,2,0xad01030⟩,
⟨557,0x6b233a224b08003c41b60b8054824011008703e01e40d006002d0160092041,32,0x32ce5c74bce0fd12a7654f47a2022f1a4808b8116950409d812503de86b328482d30bbf146a28905df0006867427ec6638cc519841eca6604cc6198f⟩,
⟨802,0x6b1c2900e003401800b40580280124010005,5,0xd970430017c1a88eb4⟩,
⟨1197,0x1b230bc01e40d005802b812408e038,3,0x2b4863c0c70⟩,
⟨1514,0x6b1c2f014807f83f41e20e005c02c015208804381e40d006002d0160092038,25,0x17ba29a645dc77d8c7c1f0a2bc86e50d97095a31f41100d962b826544c7718eb20680034aa08eb433423db072e0eb1⟩,
⟨1734,0x35919d112583c41c00da05c02a411008704081e40d006002d0160092041,44,0x2cf235847c282371b2c0d3c5790d24064408606e5140f01fc0da86e98d972a0812686f685ea31326130cd08fd7334855045f08f6c1c2a30e47588eb41cb83eb400693f633226638cc5198416266630cc78c31⟩,
⟨1905,0x6b2353610007d03c81e20e806c02c0152099043818009c04c,7,0x4544af795b01a0035846b20d24⟩,
⟨1905,0x1ac8ce8892c1f00f207883a01c20da06c02c0152099048021c1020680300160092041,31,0x56c4b8d8c3c2ff200dc28187712e283490117036a0f7a1250a0886b10d5e597c4e3020a001a19d09fb1991331c6628cc219813318663c7ed13bc⟩,
⟨1905,0xd6467444960f807903c41d00e106d02c0152099048021c1020680300160092041,5,0x174427ac45309ea0771⟩,
⟨1905,0xd6467444960f807903c41c20da05802a413209004382040f80680300160092041,30,0xb8e8d2427f203f89d004972738659cc2613a331a04f68bce0fd1334854fc7a4153b2a7a3d103b8800d27ec6638cc519841eca6604cc6198f⟩,
⟨1912,0x1a6ece884001fe0fd07983c41d00e106d02e81600a904d826410e07c,30,0xabf15502ce451689ad167e23be51ac88113f71f9a4e58cb4196d319663a8c74902e20604ef083117d42faa5f58bd317bc331c6628cc217b4⟩,
⟨2958,0x1ac8ce8892c2000ff07e83cc1e20e807083681600a904c824010e07c0340160092041,30,0xad8971b1b2c349001b80fe06d41ef424a06b10d5e597c4e30778001a19d09fb19813318663cbeb17f930986690bd317bc331c6628cc217b4⟩,
⟨3038,0x3591a9b08003fc1fa0fa07883901c20da06a032016004c,13,0x172d1a425710b591952321065a8cb497202e3a5c6cb8a0d24⟩,
⟨3044,0x3757a6ece884001fa0fa07a03c41c20da06682e81640b0054828013609904381f80f8060,24,0x24b64fdc92114ae28d655407520fc5223e64f4ca918ee31a06328cb5996a32d265b0b90171d2e365c509de0fd7⟩,
⟨3046,0x1bab08003fc1e60e106d03601a00ba05802a414009b04c821c0f8060,9,0x13f728d63f3475118cd32d864f889193a3⟩,
⟨3263,0xdd584001fa0f307083301520a004e826412007c,13,0x124f295c48d899b18b531ac65b07e6943a26a24ef0bea15e6⟩,
⟨3306,0x4961fe08003fc1f40f6078837819809f,7,0x5c30b9195ef2e5a5174bc5167e⟩,
⟨3331,0xdd5e6eb2ee24b08003fc1fa0f307883a41c20da06602c01520a004c824010e07c,33,0x1737250a45ec84097232f7c47f4b86167226ae5c0caf7911f23be648ccb41915223c63b8c65197132dc65c8675146b2204509c65f93bc20c45f50bea97d6⟩,
⟨1905,0xd6467441e20e106d03201600a904c824010e08103c81a00b0049,38,0x5f2165f1a06125024b80fe17bc2e38c260fd733482f84bd317d82bcc5f58bea17bc2f683dd4baa07711f5a00349fb16901f560158cc7198a33086604cc6198f1fb430c461800a5⟩,
⟨2958,0xd9169bb3a20e807083681800be054826410e07c03c81a00c005a02c015809804902080c0040011,28,0x312a60e4545873c1da6244c0d0819c005e1b78364855430d6099810c011b1b94287c6d193da1ef00040006998e33146610589836a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨557,0xd6467441e20c8054826412008703c81680b0049,53,0x172d2e5e3584ca9050332d400dcb90171d2ff23f5c7e899a433382e38b8a0d24045c1fb8a0886b10d5e503c1b515532a081268a7694ef2a0c37b44f207710d8c08b483113bc001a19d09fb16901f560158cc519843318088c6180c31014a3f680ca198f⟩,
⟨1905,0x3591a9b12584001fe0fd07883841b60b004801a00b00510248104060005,21,0x19522b8865a8b9697202e3a35846920503045c12503de94242efc51a8a2413f633026630cc78d96⟩,
⟨2958,0x3591a9b12585202000ff07e83c41c20d805801e40b005102480a4022005,13,0x195232785710b97172d2e545c80b8d8d611a48140c0768d96⟩,
⟨1152,0x35e9ac7cd265dc4121500a4026412a07003401800b00510248040010005,8,0x9000d3c02502181b761b389a99351⟩,
⟨3044,0x1b4ed90885440a17803c81c80d005a02c01240880380120030010005,6,0x6cd811b159e005c1a6984a⟩,
⟨1152,0x369db22d646a6c42a20910285e02000ff07e83c41c20c8058026412008703f01f00f207203401680b00510248104052008,39,0x3a849d597521b7608605f200262bde4ef8877848016502d347518494092e2e3870d93da0ee20158cc88f65162665f8cc0819b001a22a8cc6198f2d203eacc4d184a30c65f60cc70d96⟩,
⟨557,0x6b233a20f1064026412008703c81680b0049,51,0xa0863e034d069e2bc810c0dca1b3637b424019a0036266487bc8c3933386258c2518411fac30f0cd2182730506094c12182a03ca22a803c888a045a3eb4008000d2d203eacccc9991331c6628cc20b133318088c6180c31014a3f680ca198f⟩,
⟨1152,0x6b1c2f014807f83f41e20e005802a413208804381e40d006002d0160092038,2,0x2f513bc⟩,
⟨370,0xd6467441e20e006402c013208703c81680b0049,57,0x11df26a6631c88193be1b764024521017116882d300b905c9134c27180e901aa033607bc4450480001a19d09fb16901f5619a858999813318088c6180fda20bc08b45f08eb41fae30c4cd08f6c1d62397002b182a30986264cd20c3933220650cc780a51f5a6638cc51984⟩,
⟨370,0x6b233a20f1070032013208703c81680b0049,17,0x1e525ee27900b9182a334830e47d6800d33226638cc51984014a0650cc7822d⟩,
⟨1514,0x1b2311803fc1fa0f207883401600a9,3,0x5704a9f9954⟩,
⟨1912,0xd3767442000ff07883841b40ba05802a4136099048821c0f8060,26,0xbc5176d2f7c59bcb39111f31d6631c8530be60ef065b0cb917d42faa5f582f50fd133380820cc7198a33084258965131e⟩,
⟨520,0x69bb3a210007883841900c005802a413209104381f80f8060,27,0x5c30bc795ef2cfe59f888b140f0ef05c74beb17d50bd43f5c7e8999c041065c8cb61096040c4fd8b48198e33146610965131e⟩,
⟨1912,0x1a9cce8892c1f00f1070836c1900b0054028012208804382040c0041,29,0x157e2aa05e0c83d8c3c239e60a8cb418c003ca64e8c9f09a61d12508035994241698003433a13f633226638cc51984330266307ed131e⟩,
⟨807,0x6a733a20fc07083681a00c805802a013209104382040f206802d0160082008,37,0x10221484631c19390091ba62718cd00e1b03de39a4cc9199c313260a85fe0fd118783eb49fb16901f560158ccc9991331c6628cc20fda186230c082f12ca03362228cc6000d⟩,
⟨3044,0xd916b1c3c010007e83841b40d60680280132060,4,0x2ea43a84ba293da⟩,
⟨3046,0x1e008003f41c20d50680280132060,3,0x3a84ba913d4⟩,
⟨3331,0xdd5ebdb5919d108003f41e20e106d03201600a804c824410e07e03c81a00b0049,43,0x85c1a68bde095a5f58bda0da92e822f985f20171201240204d309c603de39a4c4c984c30543f5ccd20fad0ce84fd8b480fab00ac6638cc519841626029482f12ca263c066c1b0888a3318663c041000d⟩,
⟨547,0x6b233a20f106402c013208703c81680b0049,44,0x44c3f587220dbb1cd23a845f30be4327c426470d93da3338340c1938e1c0ef00d8444502081f5a020800696901f560158ccc9991331c6628cc2198c044630c061880a51fb40650cc7905e25944c780b9022d⟩,
⟨370,0x35919d1078832013208703c81680b0049,35,0x374c70d8e6933383f58cd2182a0d66079498412f71bda2790111931e02e408b46188fda03286630cc78fad001a19d09fb16901f560158ccc9991331c6628cc200a5⟩,
⟨404,0xd6483fc1fa0f105802a413208703b81a00b0049,21,0x17ba29a645dc77c8c7c18fa08806cb05ea31dc40d8aa0906227780034bed184c33486670cca0f85⟩,
⟨547,0x34dd9d112584a01b60a804801a0070005,2,0xe1088a⟩,
⟨557,0xdebe7441b60c8054024010e07c03c81c00d005802b0154092038,25,0x91930fe085848f8266068c00b007f036a09282d30bbf088800a6088c7d680102d203eac6e5011b04300034c15184c⟩,
⟨807,0x3593a6ece8892c15009003c8124082005,5,0x8aa067401e44450b13⟩,
⟨1912,0x353b9ba10e85202000ff07b03841b80d806b826410e0680300160092044,12,0x92e0d7873a834f20ce35889b8110101040034882175e⟩,
⟨557,0x67441e20c8054026412008703c81680b0049,49,0x36a06a2125c6cb0ea51d5c64e43bc088800a66630193975e2e8c4f6c11696901f563d946f78dcc1faa5e5c5f08eb500ac6130722055d0430046c0068fad1fae30c45710f8515e46264cd2199c19cc3de8cca0dca1b6005c858980a5⟩,
⟨1912,0x3593a6ece8892c2000ff07b03c41c20d405882a41320870340160092044,19,0x4db8baf110418fa5d189ed834d28221acca07836a2a08126833a13f630986690cce1994⟩,
⟨3331,0x24b08003fc1fa0f6078836c1620a9,14,0xaec178a284665b8cb3954b2a041acca1094240ce84fd8a7794ed⟩,
⟨302,0x35939d112583fc1fa0f106e035015209904382040f20770300160092044,29,0x115232e44db8b3f1411281e2cbcaaa0b49025c5d78882174627b6340ccc6077829da53bc0ca154127ec5f686730f7a33285e5c75a8f85⟩,
⟨302,0x19d1078832013208703c81680b0049,53,0x17be28465e28ae1196832da4c1cc9e193a327264f874486b328425090ba30e69263c4b28116812e1f0a3f5c5790e44186262642ae979715c4669010c011b1b9437305f08ce6333836c075a8f7a2fb466500b90fad001a19d09fb16901f56015858980a5⟩,
⟨370,0x3645ac7cdd092c1e20b005482640c005b,13,0x13931c5a4f68bec0eb41c641ae8374868c27ec19d0cbd8e33⟩,
⟨557,0xda86c8c1fe0fd07903c41d80ba05c02c01520880438160092008,12,0x6b45ed877d97ac2f7440b4be9984c3348667081a1541⟩,
⟨1912,0x6c8c1fc0790390160092041,5,0xc311fae2f887d6999c⟩,
⟨557,0xd9183fc1fa0f207883b01740b805802a41100870390160092008,3,0x66841168f6c⟩,
⟨557,0xd91eb235360ff07e83c41b40c805d02e01600a9044021c0e40680300160092011,16,0x17bc3ac4beb17b42ea808b4b900d2401fc0da8006998e30986690cce17d3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨520,0x6b233a20f106402c015209904381e40b0049,50,0x1f98217013e34906cb1302214c40c489395411d62082024a0481045a5f4c7ec077830b061307ea99a417c23398cce017220c44ef00068056331c6628cc200a51c4c38c835506a51c661ae8cc0998c331e1ba4346012e27ec19d0b480fab⟩,
⟨1957,0x6b2353624b09483c41c20d805801e40e406802c01240820300148058022005,40,0xaf627f03d28aab104e2a2c45a8ed3148e0b20032805a013e2e380768fad333a6660589836101046094c17982430945fdcc14179718023f585ff19a033246690c4b182733326644cc7182a⟩,
⟨520,0x35919d1078832016009904381e40b0049,56,0x17c839a4804131e20bc12503d28fd617fc6680bcb8e2d27b43004139199218846670c4b17fa3348609cc12182a03ca26984450f1d04101ae871999813318663c7d68010001a0158ccc9991331c6628cc2066a014a38987190ddb0dd21a3034e012e0ce84fd8b480fab⟩,
⟨404,0x36a1ac9ce883fc1fa0f107083681600a904d826410e0790340160092038,21,0x1187291417a8774140e225a63b8573820a20680650aa0906227785f689ed979731326690cce1994⟩,
⟨1957,0x7e83c41c20d80668280132060,12,0x2cdc65a09d513af327464ecc9f0ea12e365c50b901797⟩,
⟨807,0x1ac9ce8e5d84960cc05402400f206802c0124082005,9,0xd2501fc663024a032730986690cce1994⟩,
⟨404,0x19d1078832016009904381e40b0049,37,0xbe61d38402098f105e064e1e9471686ba1c662c940ca19a12f2e3db03bc0be119cc4f6c75a97da332808200068056162602947130e320dd21a3034e012e0ce84fd8b480fab⟩,
⟨520,0x24b07903c41d00e106c02e815c0ac054826410e05b,12,0x1c5a44b0aaa154f20822cbc719069c0ce84fd89de1062⟩,
⟨2958,0x3c41900b1054826410e07902d8160092041,43,0x3cc28315ef22a265b0b8e8d2501fc125033b9411041061307ec0fd533481de05f0999c27b65f68cca198f1d663c80cc614ed29de541871892f7001a01587130e320dd21ab434613f60ce85a407d589e4⟩,
⟨3042,0x1ac8ce883c419009904381e40b0049,45,0x7a51c5a34909ed0c01188403b407318963094669024a1827305060a8445130803ca6630cc78fad001a0158cc8998e331466107130e3213c838cc35d0b250d383c745c70194014a1ba4346012e27ec19d0b480fab⟩,
⟨302,0xce883c419009904381e40b0049,33,0x87e03740c9cc1507a5334838b45f0999c27b63ad4cca0be20d7438cc5928f1d171c27900ca069c0d181ba47190e26025c003433a13f62d203eac02b00a5⟩,
⟨404,0x19d113f03c41b60c806002a413208704001dc0c004c0240104078038,20,0x170a1d9868007bd040c5090a35144827ec5a40cc08ca21d6a60f4cd2199c3328663c6509984⟩,
⟨404,0x67441f80f106402c015209904381e40b0055,45,0x1872594082889693db03285c8c8ba11771df22ba811e0c3016c83e147e88c041f5a00349fb16901f562c4c0528ca22fb43ad402b183d31326690cce19941b9463b881b13bc20c432287bd0f65331e32840971984⟩,
⟨807,0x19d10fe03f41e20db06403001520990438180090041,27,0x3c048e04ec330c55f87980494165c508c5a6177e040c1acc006867427ec5a40cc08ca233486670cca17971d6a663c6509984⟩,
⟨404,0x33a20f106402c015209904381e40b0055,35,0x4d748f0141022080828ba313db064e0454bcb8194319265a0c7698ea206c4fd8b480fab014a5f6875a80561b98046c00693bc20c432287bd198f19423d94cc2012e⟩,
⟨2958,0xd4e83c41d00e106f03701b00c0054826412c08703b0104070037018008003e011,20,0x108420688f5115113f464f839e172e0e1e03340069690306860f4cd210620e9c6670cca198f⟩,
⟨3042,0x49610007e83e81e20e106f03701b00cd,5,0x193d32d65cb8b8e9714⟩,
⟨404,0x19d1078832015209904381e40b4058,61,0x115226dc64f87c2972e171c033435d06e30aba08686928be22ebc3f5c08a8c310e9c1d688820a1f030e1fb8ba313db28221ac435986af281e541024d12f713c806506450fad0ce84fd8b480fab1eca2c4c052998119443de875a8056307a6690cce19941b98046c6d8198f194204b8cc2000d⟩,
⟨3331,0x10007f83f41ec0ee07603701b609b,3,0x5e08a109424⟩,
⟨404,0xce883c419009904381e40b4058,57,0xe752ebc4410ba313db1a063cc0bdd02161df23b84415007806ec1fcc1900115134c3f447eb84970a5a3e146180c311fb403a80cd8af215c4222878e8194023637286e60db0001a19d09fb16901f562c4c052998119443ad402b182a31326690cce1994331e32840971984⟩,
⟨258,0x67441e20c804c821c0f2058,53,0xe9c17cc3f5c8040c3126104c78415837609281fcc19000ea033626984450f1d2f2e04085970fd132f61ae89ed86a31c5a38cc34e068c0dd238c80ca18a430546690cce0eb51ef46650cc7998119423288097000d0ce84fd8b480fab00ac661058980a5⟩,
⟨302,0x36a1b23d646a6c1fe0fd07903c419a0ba05c02c01520880438178094049,17,0xc6e1df631a46b097ba1e6a3658ad7902d2b7c5f4cc2f19a4333840c4aa09720⟩,
⟨302,0x1b50d91eb233a20f207883601800ba054826410e07902d812408203a,43,0x28784b787370d7830c47eb812e1a4800d8276036a09021fc09c995411c6241889de0fad001a4fd8cc519841eca2c4c71906e90d4a1aaccbd8e3333026630cc797f9307a3f4435198a4334819d0b48199c⟩,
⟨302,0xd6467441e20e0064026410e079,32,0x3ca2698097182a334266907b6199c168833386cb8eb11d6839707d6800d2d203eac02b00a51c266604cc60dac197832f8650998f02046638cc51984⟩,
⟨404,0xd3767444180f1070836c1900c0054826410e0800300124082038,3,0x8180c2000d⟩,
⟨3278,0xd91e9bb3a214007903c41c20da06c03001600a904c821c100041,10,0x965112d030e40d010513f62d204ef08311541⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨404,0x35919d1078832015209904382000f205a,31,0x61ca8212f7199c55046678e1c032836745840fab00ac2c4c0528e133318333465e0cbe025c3320c1e99a419946638cc50ca1331e66107d68102⟩,
⟨451,0xd91eb233a211008003f41e20e106d83201800a904c821c0c0041,10,0xaa081c3040c5df0b480ca1331e66109de1062⟩,
⟨3331,0x36479d112583fc1fa0f207883841b40d805802a4132087,13,0x17372bde17a88a218ee2822503c81a020a27ec4ef08311541⟩,
⟨404,0x1ac8ce883c41900a904c821c0f205a,51,0x5ca85f10d612e36140c69200370eb61fb8a0886b10d5e0da8aa99504093453b4a7792f713c8340c6678e1c03863f447eb8c3018623f680ca000d0ce84fd8b480fab00ac0294709998c025c3320bfc99a419946638cc50ca1331e66107d68102⟩,
⟨404,0xd6467441e20c804c821c0f205a,57,0x179815643a842c1144214842d2088185b02e8240848f39026318e333c8048e1c20104c7882f06980d362d302e488aa134c27184f201e511140650c1a182a3348666c6650cc81f5a003433a13f62d203eac02b198e331419a858980a51c260408650998433026630cc7812e⟩,
⟨370,0x3591a9b12583c41c20d8054826410e079030016c092041,40,0x7e602502810494216e085c7178d241f9a1e94bcb8fd10d466290c2c19a4317a65b0cce139322464e8c0b90e31001a663871906aa0d4a38b435d068c27ec19d0374997b1c666604cc6198f⟩,
⟨451,0xa603300b804d0250124022005,4,0x7e602502810217⟩,
⟨3778,0xd916b1c2000fd07083681b00d005d02c014009b04c824410e060,6,0x81318c717c84024804105e⟩,
⟨302,0x6b233a20f1064026410e079,49,0x13081d844c7824a01c31a481e94bcb8fd00d466670c29989f33486094c1501ba134c22280b906ba1c5a38cc34e068c0d4a1aa83748e32032804b8cc08ca13318663c006867427ec5a407d5805633326644cc7198a330802947098102⟩,
⟨370,0x69bb3a20fc078836c1900a904c821c0f203a,17,0x4ec0eb412503de977e040c51a8a2416901f56029475a8056333866500971981⟩,
⟨370,0x33a20fc078832015209904381e409003a,24,0x30e541097b8cce02e432287d599841eca384c08117da1ef43ad402b183d334832886180fd13338665009700a5⟩,
⟨370,0xce883f01e20c804c821c0f205a,41,0x27a10800e8c41808380fe61ff84b1819b15ac26984450f1d02e41a746180b641fa20040041000d1626029435486742d203eacc15183d31326290cd2199c332832886658fad020437286d8012e⟩,
⟨404,0x19d107e83c41d00db06403001520990438180090041,12,0x31dc65b08181504064e1acc33a13f62d2032889de1062⟩,
⟨518,0xd91e9bb3a20fd07903c41c20da06c03001600a904c821c0f2041,8,0x1fae30c46818cce2d2060f4cd2199c⟩,
⟨404,0xce883c41900a904c821c0f205a,71,0x58309b715ef23663ab06b10d640a14028821c89081a4a2494b8d873c171c1c3cbaf06ba1fae03087068c310f7a287c0c394110d621abca078b4b2a08126897b89e4040c4410ba301941914003433a13f62d203eac7b28b13014a384cbed0f7a2ff2604cc1e99a43338665065099841b9836c0cc08ca219963eb4081179702e43ad40970056⟩,
⟨807,0xd37674449612808003c41c20db06c02801320870340180070029,10,0x84c993e26104c7874501c20d66003433a13f6⟩,
⟨2958,0x3593a6ece888c043a0e106c035c19c096048022010e0770368134074027,15,0x4a2c4aa828422ce24208da89291df23b844200f850020003442118b6⟩,
⟨3278,0xdebe9bb3a226702c815408203a01c00a404e024,6,0x49289080ffc208c41b8a47⟩,
⟨2958,0x1ac9d3767444cc24b11808743c010007883681980a004b024011008703e01e40d006002c815409a04101d009c02000c,23,0x30c456b0fc8171c5c8c1ee97251b2c3940b2f84940ce84fd85898e131d6a6264cd2199c33285d186e618cb⟩,
⟨3331,0x44819a0c806301b40d006602c014009b048822010e01b,5,0x6af24be40248371005⟩,
⟨370,0x67441e20c804c821c0f205a,59,0x5c30b9194112e4e3940751131e171c3338c9d98cb3194631cc62902622085d18193806b06ec34943f9833a0f4a269824b817101d4066c4450f1d03285e5c7ea8172330237306508ca21b60332c7d6800d0ce84fd8b480fab33082c4c0528e1302043ad402b182a33486670cca012e⟩,
⟨404,0x3647a6ece883c81e20e106c030015209904381e40b6041,10,0x1030e311c643f4435198a4334819d0b48199c⟩,
⟨518,0x3593a9dce8892c1fa0f107083681b00b00548264120087024810403c01c,22,0x692875b2e3a1fc0cb406772822271889698ea041440d833a13f62ff26690cce13bc20c45504cca17da⟩,
⟨522,0x1a9d12583f41f40f107403841b40d8056027012004c,18,0xb838d171a2c5cbc9269952323862d4cb5996a32d82f88b8e971b2e285c806929797⟩,
⟨518,0xd64ea773a224b07e83c41b00a904c824010e06002e016c092041,29,0x7f00f4a1d6c0e1820a092819dca0886af041053b4a7789e4040c003475a97f930b06690cce0e320dd21a9434613f60ce85504cca17da⟩,
⟨518,0x35939d107883601800a904c821c0f206002e016c092041,21,0x1036225a4bdc965020633180650aa0906227785f6875a8e321fa21a8cc5219a40ce85a40cce1994⟩,
⟨520,0x1a6ece884a01500680248104074005,3,0x6c84d3088a⟩,
⟨522,0x6b2449610007e83681b00d005d02c0140099048821c0f4060,8,0x2bde39d873018c7201040249fb105e⟩,
⟨518,0xd64e7441e20c004c821c0f206002d8164092041,39,0x6e843f09e404144c7824a01c31a4a663010407a50d7438b47198b25040c33340068e130d5260a8c2c0e320dd21ab4352868c0d384fd8bcb8fd10d466290cd206742d206670cca0eb5⟩,
⟨165,0x33a20f1064026410e079,39,0x828984131e092803a878e86ba1c5a38cc44501943302328810317971fa21a8c34606ad0dd238c80b918a430546690cce0eb52fb466500970e1302040294006867427ec5a407d58056⟩,
⟨258,0x69bc4960fc06e02e0140099044021c0f207103401800b0049,33,0x193e1d4040689ed972a282250906b10cb8195836581100fd718f83b987700df3148e08d47ad8a531fa22bc000693f61d666130c4c99a433386650cc7998c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨302,0xce883f41e00db06002a413208703c81a00c00580248110080010,44,0x123824b010a8a181dcc3e145218c7c1fae37cc55b02202f363f6865b8e881d1264f884b017408f466182418b4c17a851a8a24000d0ce84fd8b4819831eaa6130c4c99a433386650cc7998c092e3acc5eb0bd5⟩,
⟨370,0xda86c8f4819fd070837c1b00d705802a414009904381e40e2058,7,0x28685218a9f1fae5d7cbaf199c⟩,
⟨404,0x8c03c01780a403841bc0dc06c035c14009904b02200f20680300160092005,9,0x13751f0a31f46f982201fb4365873a8ea0⟩,
⟨258,0xce8832013208703c81680b0040,67,0x50445918e4002e41a786bf09e4148e35c44c08cac153e3d706b117231fae5c9cbaf0e4d032864ecc6518c7204c4410ba313db025c040883113bc10be125c722005304303730081822b1b60003433a13f62d20660c79399841f5a2f546510eb300ac6684cc68f55014a6130c46189931546690cce1994331e66305eb0fab⟩,
⟨302,0xdd583f00f2071034016c0b001b,8,0xd443d6c58d0b121fa22bc0c5219a4⟩,
⟨370,0x34df9d111087801fa0d806002e014009904381e80f207103401800b80580250124074011,22,0xba58e9b226c3f6807e8c6803d80e0828280fb09e0020800696901d665f68c2619a433386650cc7998c⟩,
⟨370,0x34dfa40ce8e5d81fa0da06002e81520a004c821c0f407903881a00c005c02c012809203a,22,0xaaa92f125de42980ba049402e4631cc63112c327c4e509de000d0ce84fd8b4817da27b63acccc7998c⟩,
⟨258,0x674419009904381e40b0040,37,0x8a11352217c0b9012e16462e247168e330d381a9435506ad1b8838c8081182a33483d54cce0def3328663c7598ca233182f585ea867427ec5a407d580561e4e0294cc20fad⟩,
⟨370,0xd6383f01c00790300160092041,3,0x2f8475a0e5c⟩,
⟨518,0x37560fc03c81a00b0041,4,0x18602bd87e88b13⟩,
⟨522,0x1baad3767444121700a405001b60c004001f40e20580248104070005,29,0x913148e060469386781ac81a184b981e70e7a25944dc942428d4512033a13f62d206644cc099a033242d9076982341ef26638cc51984⟩,
⟨2584,0xda769bb3a221d0a004d81800ba054829c10e08003c81c408203c,13,0x9a313e8258c4f38b81148453548bb1991331c6628cc20b13⟩,
⟨2584,0xda76c8b4dd9d1104850026c0da06c03001740a9050026410e08003e81e40e205a02c0124082010,37,0x67f0aa819e410c011b0d0c12506d1873d12ca4bd06f689e423fa2860c62912c203419d09fb1690162666045b20f8029603b9c11a000d33224ef0831112d2fb06638cc51984⟩,
⟨522,0x69bb3a20fc070830013208704001e40e206802d0160092041,52,0x1226291c0c08d270d743590343097303ce1cf44b29411138c28609ed020a092e22287698507074208d05b2183c30926224c13982f1fa06260c4b1894312662645708082001a19d09fb169033326644589998133383de4cd01992040c6638cc51984⟩,
⟨2584,0x6ea42f20fc03c816c08201b,5,0x6a3313e3f40c4a1899⟩,
⟨522,0x1a6ece883f01e00c004c821c0f20680300160092041,27,0x32d44c58a4731182fe853f0c011430268c34e06ad04146680cc90f52187408180b90fad0ce84fd8b48199933226638cc51984⟩,
⟨2742,0xd63892c1e00e004c81e40d006002c0124082005,19,0x88065a8c7c0d5a291c5740afc040029b0c260c2933483d549f38eb41cb819d0cc88b13⟩,
⟨2958,0x1a6ece885e01c20db06c030015209904382000f206802d0160092041,16,0x14344bd09650a421f0a080c5358df3001a6638cc519840d6619d09fb1690⟩,
⟨3255,0x6f5f4dd9d112584001fa0f0070836c1b009904381c00d005a02c0124082011,36,0x123803c0ab70f302290508caf799681a4e64e8c9f0d642e5c140c6cb006001fc13b01b5198e33146610c26142428425080104182a001a66185970b4c33021acc33a13f6⟩,
⟨2958,0xdebe9bb3a20f006d836018009904381e40d006002d0160092041,28,0x274664f897a0ea50928125c65b8c291fb42e381050ab6331c6628cc2189928421acc33a142027ec5df81040b4c2d206604c15000d⟩,
⟨3255,0x1bd7d3767441e00e106d836418009904382000f206802d0160092041,31,0x2e1c88b096325e829085b30f851372080c5358af31be62c34cc7198a33082c4cc1e9899289051a8359867427ec08205a61690330260a800693b3⟩,
⟨3779,0x24b11804001fa0e106d82c01520a004c824410e060,11,0x59bc88a111b2bde4c7c744996c327c5090a1013f6⟩,
⟨3779,0x12584001fa0e106d82c01520a004c824410e060,7,0x57bc98f911e212c3b0ca1213f6⟩,
⟨3792,0xd63e5d849614808003f41e00e106d82c01520a004c821c0e006803001680b0049,16,0x2bde4478693993e1ac83a242818d9600c003f81b504941d860034a1213f6⟩,
⟨3969,0x6f5f69db2103e01e40d006002d01600ac05502480e0022005,17,0x3003421b24771186b18f80d341330af2044c08606e5001031320da807f184c⟩,
⟨2958,0x6f5f4dd9d1078036c18009904381e40d006002d0160092041,32,0x1b463d547c0849425e837b47680f5118523f6865b93b3171c08205a6177e0d6619d09fb1991162666047ea820a156c6638cc519842d200034c15184c⟩,
⟨3255,0x69bb3a2140070830014209903c81c408203c,5,0x9b80ea64b283f81690⟩,
⟨3792,0x2800f606c030016e0a9050026410e08002080f0070036,10,0x5c38a3212c663d44f218c5143444a48819176⟩,
⟨4279,0x1bd7d3767441e00e106d030015209904382000f206802d0160092041,23,0x36a45f993d627b44f507680cb71ea229086e50b661f0a2b845358af31be66638cc51984162660f4c4c8e1c⟩,
⟨6565,0x1babd646a6c2000ff07e83c01c20da06002a414209904381f80e006803001680b0049,33,0x12b4272c4520c7a18d0327c3ab8af7972a1a1435846b2171b0a063658692006001fc0da824b92ca001a4fd8b4819813318663c7ea984c33484f687aa998e⟩,
⟨6566,0x1bd7d916bd358e10007f83841b00a004c822010e07903001680ac049,8,0x1cea3910baf1104044c374c6d1800d⟩,
⟨4279,0x6eaf5919d1078030015209904381e40d006002d0160092041,34,0x6cb0ea3044044805678ded334c669470d93da2fb03d447aa8c32186230a47ed10b720c46644589820a156c6638cc519842d200034c261899171c6690cc6198f⟩,
⟨814,0x1babd64674419009904381e40b4058,43,0x3b086cb0fda27b401801970f511eaa0d840cd85c9115427704f20b4b1114079410410b7171c02089fb19910cd40828cc60ab61942663c0810f271f5a0294cc7198a33080158b480fab001a60a8c4c99a4⟩,
⟨2958,0x69bb3a214007b03601800a9050026410e08002080f0070036,2,0x7680a42⟩,
⟨243,0xdd5e9bb3a20f006d03601800a004c821c10007903401800b004902080e803c01c,43,0x3cc22c8d96170a606475189630e7a3b487eb912c13462aac5580a8d14922e389ca13f6332219a87ea820a156c6638cc51984307a2bc435d169033020820c15000d1f0a37cc5b30ef315e66264cd20b13⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨243,0xdd5e9bb3a20f006d030014009904382000f407903401800b004902080e803c01c,19,0x32d4523898b134629dc6010b0d27b403cc5898ab6331c6628cc21690001a6230c4c99a4⟩,
⟨2701,0x3591a9b0a603300b80500250124018005,3,0x85c1f98d24⟩,
⟨243,0xdd5eb233a20c804c821c0f2058,55,0x31a803280fe06d4125098c8a8d0440027c6cb0ea322584e509ed17d81eaa30c861480f304101ae87168e330d381a3035286aa0d5a1ba4719032e30b06130c1519a40ce84fd8cc899810414663055b0ca1331e04087938fad014a6638cc5198400ac5a407d5800d⟩,
⟨814,0x6d3b5919d1070836c1b00c0050026410007903881a00c005a02c0124082005,25,0x193e1d104e8c4cb92f41372080c359946a289019d09fb1690311222280e41827312c2b84cc7198a33082c4ccc6198f⟩,
⟨2829,0x37adac8ce8e5dc3c019c0cc85c02800fd07903841b00d0066830013208003881a00c004902080e0060010,31,0x249448e0963265e1c5c9a886fb090a518c6b089741fac3a8c750199933226638cc51984092e6604cbe171b330c2cb8b2f998c331e1a5c33a1690⟩,
⟨2829,0x37adbaad6467443c019c0cc85c029014007e83841b00c004c824010007103401800b004902080e0020005,27,0x24b04840ee212a025cc4c5898a19fc36585868d2403ce1a5c24a09b80ce85a40cc8998c331e5f60cce19a033246638cc51984⟩,
⟨3178,0x1b4ed9169bb3a20c004001f00f207103401800b40580278124082005,34,0x393067f0dbc24b040286c91dc420002aa0dca00f001c06370da30570067c11002221958020833a1690332261acc4a1849312c60f0c4c0ae1331c6628cc20b13⟩,
⟨2829,0x37adbaad6467442e01480a003f41c20da06c033c1800b0054826410e08003881a00c00580248104070010,20,0x161a634cc9f109f224644809d1800d20464ef083117d833386638cc51984092e6604cc6198f⟩,
⟨814,0x3755ac8ce883f41c20d8060026410e08003c81c40d006002d0160092041,44,0x32763a80c63971b2e4e409867f0d241ba6079c6f689e4161a386c197169033226264c44983c3130125c28498493302418844501c8304e62585708b131ac231a8cd01992331c66707ea998c331e0034cc51984⟩,
⟨814,0x1baad6467441fa0e1060026410e08003c81c40d006002d0160092041,45,0x111d317a57bc84f8d0803ce4bd059489a304061acca120b4327b40cb86b08d6418d4125c445050903906124c44982731346258c498ae1001a19d09fb169033222c4ccc0998c331e3f54cce19a033246638cc51984⟩,
⟨2829,0xdebed3b4dd9d106c03001520a004c821c10007903881a00b0041,14,0x7680a4216cc3e1453f0af31be66264c1e9991331c6628cc20b13⟩,
⟨2829,0x6d3b4dd9d10bc03f41b00c0054828013208704001e40e206802c0124082030,22,0xc44898b307432e45c70a471fac2d987c28bfa14fc2ff85798df32d206664cc8998e331466105898b0d⟩,
⟨2829,0x6d3b5919d1cbb03f41e40e106d03601800ba054828013208704001e40e206802c0124082030,18,0x853099725e81250c4480f4312c2c34c63912c272800349fb169033146610cc6198f⟩,
⟨243,0x6b233a20c804c821c0f2058,52,0x1972262c5238fd617f429f85ff18963110609cc13182a04102c344d186ba27b438b4719869c0d181ba4719032e33405f60cc90f52187466700798ab604146604650998c331e003433a13f62d203eac02b199933226638cc50f27014a66107d68102⟩,
⟨522,0x99849614807f83f40e206802c012408c005,2,0x1100cb9⟩,
⟨243,0x33a20c804c821c0f2058,41,0xed0196e29084450ca204144f6c5b30c7c1f0a3f5c5238e3215e62ba057e0af514f62b88c4c984c307a2304614820633483d54cce0eb5332803cc5898102001a5a407d580561e4e0294cc20fad⟩,
⟨258,0xd37e9033fa24b07e03601520a004c821c10007903881a00b6049,24,0x13c825a050d0cb51f0a290c5238b0a15542c4877006a21f0038907e886ad0ce86264c5219a433386650cc7998c⟩,
⟨814,0xd4e88901c20da05d02c01520a004d824410e07903881a009201b,3,0x42980ba000d⟩,
⟨2742,0x69bf3a21fc0f006641fa0d806002e014009904382000f407903881a00c005c0250124074011,34,0x9339236226c4d4c9fc946b2e965e0c7528ea32f363cc0b8d81ec12ec03f428284f0001a4fd8b480f761d665f68c4619a433386650cc7998c31966314c6918c6⟩,
⟨258,0xd37e9033a397606c03001740a9050026410e08003c81c40d006002e016c09203a,24,0x2aaa4bc4977832e09282ad808118c7225865b0c9f139427784fd8cc18eb32fb4663ccc60e320d5a1a9433a1690⟩,
⟨2829,0xce88300150079038812408003a,11,0x22844d4885f2d2060a8cd2199c3328663ccc60bd6⟩,
⟨258,0x67441e00c004c821c0f20680300164092040,54,0xa1d166e2d7c38bcbab113628d65d2c74d971b01fa12500ba0d961d463f447eb98c61eb63d707ed112c32d864f8081139427782c347168e330d4a38c87aa999c19961aa4bed1994331e2c8c759998c17122cec5eb0bd51f5a003433a13f62d20384c65e0cbe⟩,
⟨3178,0x69bb3a21700a004401c20c005082641000710340124082038,9,0x2d706d426e03b2849725941fc0b481981⟩,
⟨4279,0x6eaf647a6ece883f01b00c0050026410e07903881a0092041,15,0x2e385288f85046a2d905850fd1162630a4c1e888a039060a8cd2000d⟩,
⟨388,0x3757ac8ce888301fa0e106d836018009904382000e20680300124082038,31,0x35844ba10121fae62f4bcd91231d864bd04dc81840d6651a8a24067427ec5a40cc5198420c422280e4182a001a31a8c46183d2ff26690cc6198f⟩,
⟨6565,0xd37674428012006002000e206002080e0062018,9,0x4590eca1a2434089a309f419d09fb1690⟩,
⟨6567,0x69bb3a217008d0440100071034016809204101d00c0036011,5,0x676096012d816b836a⟩,
⟨6568,0x1a40cfee6eb34619e07f8384140099043810407e037,8,0x21f051ac881093a0df6251c3878b87⟩,
⟨6569,0x37afb23d6467472ee2210cf03fc1fa0e106002c01520a004c821c0f2071034010406e030,30,0x6921434295c08f8367091c14a01b784928b6612c666a0006998333146610cbf198132f86618597165f3318663c34b983d185219d0b480b13⟩,
⟨6569,0x6f5f647ac8ce8e5dc44219e07f83f41c20da06c03001600a9050026410e07903881a0082030,17,0x16002288286852199a933064ef0597165f3318663c34b983d185219d0b480b13⟩,
⟨6570,0x3647a6ece885c010007f03c81c80e20680280124074030,7,0x24b04840ed812a826204c58976⟩,
⟨2589,0x3757b50d91eb233a39770d406641c20da06c030016009904381e40e20680300124082030,50,0x50e8a432eb02a10b938e4d1d405c6c6920d61195436584ba19aa1fae66a48a6998333146610c4c98aa16103eb485b8b2e0d2e19d0c9f195a2728597c635188c307a5fe46148b1311140720c1519a4001a6630cc793f62d206318c6b98c5⟩,
⟨6569,0xcff67473499770ce03f41c20b1050026408203d,7,0x48d89a892630d9c247036f0925⟩,
⟨1776,0xd2067f73759a30cc85c027c0ff07e83c81c20d8050026410e08003881a00c004101f80e806001e,9,0x6f0335025304c58d961d463f60c6b98c5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1776,0xdd5ec8f5919d1cbb84f81e40e106d036018009904381e40e20680300124082030,53,0x116128c6290c6b08a6712e83f5c37806fb0d0c2e1c4b199a9143a6348c6b98c6318a44b0cc31394165c1d44b2f997c27ec660ccc5198432fc660485b912d18d46230bfc888a039060a8006998c331e66847b60b081f5a1a5cc1e99a4185219d0b480b13⟩,
⟨2589,0xd91e9bb3a217004001c80e20680278124074030,8,0x1258242076c09501ade262c4bb0cac⟩,
⟨6571,0x1fe0fd07d03c81c20da06c03401780a004c824410e07203001680ac054,4,0x1b343a5c734979b⟩,
⟨388,0x67441e00c004c821c0f206803001680b2049,71,0x1bcc34387371508291c65c19aa1fae66aca08940e25e8427c98d8d61143a125037819a70d2e6694cd090231ed8333c70e0184216e31a883113bc301861c0c1b1819111436746d00d9c1b36072058418aa31326230c1e982a2ff230a4cc619a41eaa663c6650cc81996331c7d6800d0ce84fd8b48198e331466103350e13197832f85898102⟩,
⟨1776,0x6b234dd9d1cbb092c43a1a80c805301c20da05d02a414008804381e80b804a0248104074031,20,0x20582470af7840e1f662a34b9193191b2c40488ea849409d8279000693f633146610cc30b2e⟩,
⟨3178,0xd916b1f37424b11087801fe0fd06c034419a0b804c821c0c005b,15,0x48d89338e2f26a639b8a35974b2ebc3a6c71917d81c5a6348bcd8eb4⟩,
⟨3274,0x1ac8d4d853019805c0250124022005,2,0xe18d24⟩,
⟨3178,0x6c8b58f9ba12587803320ff07e836019a0b804c821c0c005b,6,0x6350ea32fb038b475a18c6⟩,
⟨4279,0xdbeeb1c2fc0fe07c03c810007f03d0178082037,2,0x5428ab2⟩,
⟨4422,0x3757a40cfe86641b00b0054828013208704001e80bc036,11,0x578c5051146143445d88818a43148e4ef0c7a98c5⟩,
⟨6198,0x6c8b4dd9d112585301fe0fd06c02c015209904381800b6049,41,0x12cb210224708dd0494013810646650a8d1a4836586350ea3001a1aa83528e33330c2cb834e1994225a408c9de1062327c44b09ca06ba0dd21a3033a13f61c645f607168eb4331c6628cc21981⟩,
⟨4422,0x3757b7dd9169bb3a224b07e83e01b00b0054826410e080030016c092041,27,0x42dc7eb9836228c660c35686ab165c1a70c2c18aa334844b09ca06ba0dd21a3033a13f61c645f607168eb4331c6628cc21981⟩,
⟨1776,0x1babdbeec8b4dd9d112583f41f00d8054826410e080030016c092041,59,0x2470078156e1e6059b4af395e4141445d88818a43216e3ec87eb8c6a2e36332824a12f4228c0034cc186ab330c2cb8c55193e32cc65b0c7a86f0318a44b09ca1023277844b4bec106230b066907168eb4331c6628cc219940d741ba43460e3333021a709fb06a50d541ab433a0e32⟩,
⟨4422,0x34dd9d112583c01b009904381e40e0068030016c092041,42,0x24a12f4199460d86350c320de044b0c9f0fd127284ef0351820831486160c150e2d33485f6075a19941ea63d487aa8fad001a6644cc7198a330838c835506a50d3838cc35d19810dd21a309fb0674⟩,
⟨6198,0xda76c8b5379ba12585c02980ff07e836015209904382000e2068030016c092030,24,0x92833284cb8c6a1d46003435506a51c6666509de193e22584e5035d06e90d1819d09fb0e322fb038b475a198e⟩,
⟨1776,0xdd5ec8b4dd9d1125836015209904381e40e2068030016c092041,33,0x92c042c08647798ee21210391c4a68fd7306c66803780fd10d4662a8c52188c30b066907d6800d33226638cc519840d5a1aaccc08c2913461a7033a13f6⟩,
⟨6198,0x37afb4ed9169033a39ba11806781fe0e106e83681b00cd060028013208704001e40d004101b80c003c011,23,0x46d48b38efa1f0a2aa85848b6612c65d14cd406fb2e2e03e8006998333226638cc519841626604cc1e9899⟩,
⟨6565,0x46019a07f83c81c20dc06d03601a00cd05d0280136060,4,0x2f163a80743193e⟩,
⟨6567,0xdd569bb3a217004001c40de06d0278124074030,11,0x24b04840ee212a025cccc899a033246638cc51984⟩,
⟨6198,0x37afbaad9169bb4819d111806781fe0da06c030014009904381e40e2068030017009404902080e803c011,31,0x51748b08a430df660d807d0ea02e1c5ca86b099a71314262c6650505001a660ccc08c291346665075a193e33406648cc7198a3308604cc2c188c⟩,
⟨6571,0x6d3b591a6ece8887432017007083681740a9050026c12208804001c40d0030,5,0x11d525e8265ccc51984⟩,
⟨6572,0x6b235362000f006681fc0fc07c03c01c20d806683001740a003e01c40de060,10,0x6b08e851ae23f24b4793f62d206664cc8998e⟩,
⟨6198,0xdebec8b4dd9d107803601800a904c821c0f2068030016c092041,67,0x59b4bab143a2e8a38bcb9394631d405c386b099a71f645c6ccd60f301314262cc1b0cca0a0a1250cd586a331486230c2c0fad001a1ab435506a51c662cb861489a30d38665081193bc20c464f8cb3196c32ec635cc6598c522584e5035d06e90d1819d09fb0e322fb038b475a19813340664837811462d206638cc51984⟩,
⟨6572,0x37adb4ed3767441f80d806002a414009904381e40e206802d8140092041,26,0x5c70aaa30783e1477118a3161207a03518f8016c83f4050c000d33326644cc7198a33082c4c61489a30d3819d09fb1690⟩,
⟨6226,0x369dac8d4d833010007103401700ac04a02480c0022005,19,0x31ec141097a13160d30c45184830826158c2a1852042e33286920010332266381b50505⟩,
⟨6230,0xda769bb3a217004001fc0f20710340140074030,11,0x24b04840ee212a826204c5098b33226638cc51984⟩,
⟨997,0x37adb22d3767441b00c0054826410e07903881a00c005b02b0124082011,50,0x49603e5012606704928ee21210391c4a698a531166218c2b0fd618d46148cd60505001a6664cc886ad0d541a943558c2913461a70cca13bc327c44b09ca06ba0dd21a3033a13f61c645f607168eb433026680cc906f02d206638cc51984⟩,
⟨997,0xd9169bb3a20f006c030015209904381e40d006002d8158092041,48,0xe6e291c22c8fb330786070b91988b31144c6484f99ab23aa4bd024a03e5306c6680cc906f0318a44b0811939420c44ef03350e320d5a38cc35d06e90d1830a44d191460d3819d09fb19942fb038b475a198e33146610cc09690⟩,
⟨1776,0x6f5b645a6ece8892c2e00fd06d03601740a004c821c10007903881a00c00500260124074030,33,0x10671abe408888195ef1d423a8cb950d282f3633f86b08d641fac669c79a98561314262c9fb199933225f60cd0199233485c6c69219941d686638cc51984⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨429,0x6c8b4dd9d1078036018009904381e40d006002d8158092041,49,0x737148e116465a85050de006b47e819a00d466648c44183930386128c4f984133486098c141825304860a8445020807ca38b475a000d33326644cc7198a330819a85898e320d5a1ae8cc086e90d1830a44d191460d3819d09fb1690⟩,
⟨997,0x1a6ece8892c2e01100508264100071034016c092030,8,0x5ae0da824087f00d3819d09fb1981⟩,
⟨1776,0x36a1b23cff67443500b805802a411008703901c40da066,7,0x52b88fe891c22ee24b077d8ed8⟩,
⟨3178,0x6d43647a40ce886a01700b0054822010e07203881bc0da028,8,0x23fa52c04270ee812a43bac3781986⟩,
⟨6198,0x6c8f3fd9d1cdd09f84960f206c033c19a0b1054828013208703f01e40e206d03401980b6041,45,0x12352e304d4c717973f2100440414711032bde498cab48f851a14247061411b4047e24b07798efb1db000400068fd10d466290cd20fd7333866847b60e26318a6320c6918c622584e5071906ba0dd21a3033a13f6⟩,
⟨6226,0x8841fa0e506c035419a099,2,0x9a29353⟩,
⟨6198,0x1b23d20674737424b07003601520a004c821c0fc07903881bc0da068030016c0ac0540270124082011,52,0x50e46cc8820da930a44208427093a1dd02548775983618d46320c6319a1225844b47b60cca1ac23ac475b8eb50020660ccc7198a3308389835506a5330c61600e4182a001a4ef08310d641fa21a8cc5219a433384e5071906ba0dd21a3033a13f6⟩,
⟨6567,0xd646a6c3c014c08003fc1c20d805001800b804e0250124022005,4,0x1d365ca86650d61⟩,
⟨6571,0x4421fc0f006681fe0fd07903b01c20d806883341700a004d826410e060,13,0x1267246a50e889b135327f251acba597831d365c6cbcd98d2⟩,
⟨6198,0xd37674419009904381e4092011,77,0x160c22025d18ba911031d4a57bcb950fb3256c66acc658ea3318c631489617da334e5e6cc1b0fd71e6066a84bb04e60a0a147ccc50cbc0d5a1aa83528b2e30b04ef06b20a1d1c4c3f4435198a4325064f8cb6139407ca6230bfc89a31852451871906ba33021ba4346020830546690cce01ad197c384c34e01840ce804080798f2733083eb40528056001a4fd8b480fab⟩,
⟨3178,0x6c8f4819d107903601600a9050026410e07103781b40b6028,8,0x18d466848968f6c1c4c38c89de1062⟩,
⟨429,0x69bb3a20c804c821c0f2049,53,0x109f1ac24f98bed0c6a131625d86cb10a6317a448c97a0494306c0f9450e820803906230c1517f9334866700d689a31852451859706ba1c666604006998e3314384c65f01021c4c38c8374868c0d3806100798f2733083eb405280560ce84fd8b480fab⟩,
⟨997,0x5c0280110070830014209903c81c40d005b0248104060011,11,0x241c49284bd0ea638b43f8069c0ce84fd8b480c29⟩,
⟨3178,0x34df9d111803f41b40d806002a414009904382000f407903881a00c005c0250124074011,8,0x156c44b0cb6193e2fb4663ccc613bc⟩,
⟨3178,0x1a6fce883f41e00da06c03001520a004c821c10007a03c81a00c005c0250124074011,12,0x25684e8c9ca18f418d44fd8b480f553328663ccc6051f⟩,
⟨4422,0x19ba12583fc1fa0ec070836019a0a004c82540c005b,11,0x3a6cc9e946b32d638bcb37135126b44d74b8d979b⟩,
⟨2742,0x69bf3a20fd06d03601800ba05c028013209404382000f407903881a00c005c0250124074011,8,0x156c65b0c9f10ef26464fd8b480eb3⟩,
⟨2742,0x34df9d1078036018009904381e40d006002d8124082011,54,0x4bc8d061ac43a84742993d31a065accb615ef2cdc4ef8b249643156c451835d0b2518d40f94798179b2e3625d80f600fd0a0a13c00068e261c641ba435686aa0d4a1a3034e13f61d6630a47aa97f9307a62307e886a33148669033a169033386650cc7998c⟩,
⟨3178,0x12583841420990388078038010,5,0x483273816d89d0066a⟩,
⟨3334,0x6a773a20e106c030013208703c81c40d005b0248104062010,16,0x9280cb87199123134427184d489e41c641a70635068c27ec19d03749690⟩,
⟨4422,0xd63e9bc4960fe03d01e40e20680248104060005,10,0x65a8a4703d82a1ccd0998d33386650cc7998c⟩,
⟨6198,0x1a9dcdd092c1fe0fd070836015209904381e40e2068030016c092010,16,0x1d4644b00ba139409281ae8719800d1c645f68cc78c6a0d184fd833a06e9⟩,
⟨6567,0x1a9dcdd88c01fe0fd07083681b00a9050026c13208704001c80e20680300124074030,21,0xd2533562c98798098b12ec3658c658ea3318c6314896196c327c5f68c4619a433386650cc793bc⟩,
⟨6198,0x6a744960ff07e83841b00a904c821c10007903881a00c005b02a0124060010,18,0x6dd1353204c4ca4c6519a7306c41889de0e261c641a70cc78c6a0d184fd833a06e9⟩,
⟨258,0x33a20c804c821c0f2049,62,0x8db9254287407b87d6135320fc38bcaf78dba23ce408473b0e691d4605d082f04941c662c94c1b179b228c34186350ab61fa21a8cc520c2933483d54cce17da3328663c759998d331806b434e068c0d5a1ba47190184020432f0006867427ec5a407d58056331c662879380a533083eb470980f3⟩,
⟨388,0x1ac9d3767441c20c0050826410005901c00c0022005,14,0x36786fb0dfe03089ce13a00fe066045eb1813307a6690cce1994⟩,
⟨429,0x6b274dd9d106d830010005901c00c0022005,17,0x6780dfe03083de946a289019d09fb169033022f58c09983d33486670cca051f⟩,
⟨2742,0x3593a6ece883d81800a9050026410e07d03c81c40d0059,12,0x14a22e386050b641c262c4c6148bd6307a6690cce1994⟩,
⟨3178,0x6641fe0fd07b03c81e00e106c035c1900a004b024010e060,11,0x4ad874d91011d465d78bcd98c5324c6320c9d98c7⟩,
⟨3178,0x674419009904381e40aa011,72,0x1a26498cb8d8f302d64503012f023f042a3bd85190a1a22ec3c187730a421fae2a1c6350fd1156c6468c83991431ea6318c62902622085d180d6818420c4222827d00ea0a3e00349fb1690331c66287098eb500ac66847b617da1ef460a86e60c5f01e63e1456b0c291eaa2c4c5eb0ca21f566264cd2199c3328663c65081021e4e0294cc20fad⟩,
⟨3334,0x1b23d3767441b00c0050026410e07903881a00aa031,20,0x14a007c85c706981662268c4ee000d0ce85a40c1e8dca1f0a2b586148b1317ac6264cd2199c⟩,
⟨3779,0xd4ee9bb3a224b07e836c1b00a904c821c1000710340180060010,15,0x2658744179b327c3b0c9d192f6090651a8a2413f6092e3ad4cc79981⟩,
⟨6198,0x6a743320ff07e83d81b00d7050025810e08003881a00c0030,15,0x25e46928d621b2c3a6c8808ea32ebc5e6cbed0eb5331e6314c9d98c7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2742,0x67441900a904c821c0f2055,70,0x68992632e363cc0b59140c04bc08fc10a8ef6146428688bb0f061dcc29087eb8a87306c6468c83991431ea6318c62902622085d187618fd1156c418800693f62d206638cc519a11ed85f687bd0dcc18be3e1456b0c2916262f58c4c99a43338341824b8c6a1d6a0158cc08f553328663c6508ca20204384c0798f27014a66107d68fab⟩,
⟨2742,0x33a20c804c821c0f2055,82,0xa318d21289a3a8074416b2144228c8c9d990731f663d4c6398c8318c631475191e71b2c440c9df171b132429087980fd1106406a44aa823f042a302877b09081dc2097844c084010840dd83f9833a0336222855b06971a0c125c6350f8515ac317c6e6000d0ce84fd8b480f271f5a384c079998116265f6875a805618523d540528bd619443eacc15183d31326690cce1994331e32840811984⟩,
⟨3178,0x6a743f81e00cc84381fe0fd06c02e014009b04c821c10007903881a00c005c02500c003c011,26,0x161026e013c01e012f00fc33563cc04c5098b1b2c3a8c008000d2fb43ad4bfc985831186690cce1994331e6318c6598c5⟩,
⟨3178,0x6a774dd9d112584381fa0da06c02e814009904381e80f207103401800b804a02080c003c011,28,0x9d0291c7d90a8718d444b0cb61966327c4e509de088a01d400349fb198e3314661061499a11ed85f687bd182a33486670cca198f⟩,
⟨165,0x19d1064026410e079,68,0x1fae3a8c4a69319121047bc0f709251484291c3a9873720bc116424a0c6a303a5fc07e889a30d7461a4c3386a31c5a38cc34e068c0d561a9435686e91c6417482e88ab631546290c1e8c2933483d54cce06a91d6a37bc7bd17da3328663c5eb1981194232880810e1301e63c9c052866a1f5a003433a13f62d203eac02b1984⟩,
⟨243,0x36459d1cdd032010e07902c00ec040008,21,0x24700883c7c70d814a0d3817385a6000d0ce84fd8b480fab00ac6638cc500a51942663ccca1984⟩,
⟨258,0x1b22d37674419008703c81a40b0011,47,0x1b241130fd5048e1d68cd20e1b006c0118cc917ee0bf017782fb97f3306e61a8cd00ed3029433946758cd719aa3c7c0068056332265f85898f78331c662827600f30f78147cb4800a506d43284cc79994330866045eb0fab⟩,
⟨515,0x1ac8d3767441e20e106d830013007903901a00b405802480e8022005,32,0xee23f58a83806106f460184450c311fb42cb80a5015b04061acc2fb8fad010419d09fb199933226638cc5198416260da83de051f2d2066042760bd6⟩,
⟨1905,0x1a6ece8830013008003c81d00d005801d0044010005,19,0x1180b8075130786010bfb17ed3130625cc4b189315e62c4c3de051f2d2066042760bd6⟩,
⟨2742,0x1ac707e01f00f206803001680b00550248104022005,9,0x19a01f0266487e80206333266445898dbe⟩,
⟨3178,0x6f5c2b80c003e01e80f207403401800ba05a02c01240880410180080022005,15,0x1cf05c286de0a0c1b245790351006c6264c26183d2ff25a40589836a⟩,
⟨3334,0x1a6ece8830013007203401680b004d02480c0022005,12,0x60e17e0030822e0a0465f81b507bc0a3e5a405eb1981⟩,
⟨3779,0x1a6ece884001fa0f207883a01ca0e106682e8152087,4,0x231e5688ad01504⟩,
⟨364,0x3645a6ece883c419008703c81680b0011,59,0x5b02f98ec31dce3d100d0888a005e030c3648d241a0c6680cc919a418d42ad85940c3018623f683b8989b30d615501330218023637286df02471c36080c008000d33222c4c7b28eb400ac5f607bc198e331413b007987bc0a3e5a40052836a1942663ccca198433022f587d58102⟩,
⟨258,0x1b22d3767441e20c804381e40b0011,56,0x4ce08647838ee72f4e3b0c7a219a003de6648bcb9827334834901bd1803300c08b80a506ba1c66177834606e91bb605b008104ec01e63eb40080082001a19d09fb199933222c4c7b28eb400ac5f60cc7198a06d43284cc7999433081ef028f9690014a2f587d59981⟩,
⟨364,0xd916b1f37424b04c01e40b2049,3,0x1778664064a⟩,
⟨515,0x337424b08c036c13007902c0124082005,3,0x5283e485f7⟩,
⟨3334,0xd37092c230098048016009204101d00e0062005,7,0x1042e087bc06c80208cbf1981⟩,
⟨3779,0x337424b08c038414207902c0124020005,3,0x52823187f0⟩,
⟨1135,0x6df74dd9d112585e02300f207883a01c20dc06b82a413008703c81d00e406603201800b004902080c4050010,27,0x29085590aff21b25e607ed18eb1d3a4298804131e20be341823789c61f5a4fd8cc7198a33082c4c7b2849a04063b0ccc0800d⟩,
⟨3334,0x34dc140060026012008002080e0060010,5,0x75109281ef0b481981⟩,
⟨3908,0x1bab0a004681f80c004001e40ba05a02a8104074030,10,0x343067612c61b9c5b2075a1fa219d0b480b13⟩,
⟨3908,0x1babd37050026011a07883a01c20da06b83001520a004c021c10007903001740b405502080c0050010,25,0x125f2b6641b8357957032a462d4c601008327864f874e97971e884c7882f8d0608e419d09fb0b131eca1268b480e44⟩,
⟨6567,0x66e849611804c02400b004902080e0020005,7,0x17e002084940f780d90041197e⟩,
⟨1135,0x36fbb22d3767442f014009804601e20e806002a413008703c81980c806002d0124050010,37,0x193c2b843a747e88fd7186030c47ed0f4408de39101130dca04c2091c70d97d80934603076b8f78334866481018ec3263c669c0b60b1317ac6604b48000d1d686638cc51984⟩,
⟨1135,0xd9169bb3a20f1064021c0f2069,57,0x17a12f644360adf98eb2f2e42987e886ba32a81a8c34606e91c5211bc98f105f334e3b0c10199923056624cc4f1837334012686728ceb11983c7466b8cd51e3e3ca8006867427ec66445898bd61d680158bec0f78020405b0650998f33286604052998e33146610b480fab⟩,
⟨3908,0x37afb22d63e6e849609804001e40d006002d0124082005,9,0x2471b94386c579820331326018589816c⟩,
⟨6570,0x6eab4dd9d107883681a80d006402e81600a9050026c122087,23,0x5ac092b149f20d655e8aa811752f4c5924a5c10d121b0463c86d190831d64298aa2199133246638cc51984⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6572,0x3645a6ece883c419008704001e40b4031,52,0x5040e801a7816a06c022282eb0dbe335408606e60247263c386ccd38ec304066010c2498273082625cc4b189315c26680cc919a41e880040041000d27ec2c4c75a0056020405b0650998f33286604052998e3314661023789e4138c2f58b480fab⟩,
⟨6573,0x1babd9169bb3a2100078830013008703f01e40c005a02480c4040010,31,0x39107521008044c5d7882f82470bb2171c98f0e1b0294669c7618203300c3f5ccd2000d27ec2c4c75a016c33026638cc5198413c827185eb1690⟩,
⟨6574,0x1b7cd37674449610007903c41c20db04c01f80f207203401680b004902080c4020005,30,0xb97193c1bca57086d00fd62a884c786000044300a60184d3049406c0080c5a6177e284050842fb808227ec6664cc8998e33146610cc089e4⟩,
⟨6575,0xcdd092c13009003c81a00b00550248104020005,8,0x8817e0cd3849406c80208cbf0b13⟩,
⟨6576,0x66e84960e105081e40d005802a8124020005,5,0x4406c03b0c2318082⟩,
⟨6572,0x1b22d3767441e20c804381e40b4031,41,0x4402940d802e399aa33604c78cd78dcc048e386ccd71992335a1e7c6188fda3358020800693f61d680158bec0f78020405b0650998f33286604052998e3314661023789e4138c2f58b480fab⟩,
⟨6572,0xd9169bb3a20f1064021c0f2031,65,0xd6419500fcc63418581f66349020c949f18021238835957a14305540a4e1649297045d4bd095ef21a8434486c118f21b254fcc758e2920124c7882f8494134c1208719869c0d4a1aa83568e32335827184f2067427ec6664cc88bd61d680158bec010202d83284cc7999433020294cc7198a33085a407d5846f⟩,
⟨6573,0x1b22d3767441e20db064021c0f205a,56,0x2b8464f07eb172e2a8807bc5ef8de533245e5cc4b98271b366690984131e18000110c0218033000601824a036004065df8a1006b3284217dc7d68082001a19d09fb199933222f5875a00562fb03de0081016c1942663ccca1981014a6638cc519842d203eac23799ac⟩,
⟨6574,0x6eaf645ac7cdd092c1e20da0580280130091044021c0f20680300168092041,30,0xb3f1411281e65b480419392ebc3a747eb8f851c8830c45791797044c3d10c4c820633484fd8589816c1b945d146e602471c36003498f0eb4⟩,
⟨6577,0x66e84960bb04c01e40d005802a8124082005,6,0xa5004406c01f1c2f98082⟩,
⟨6570,0x1b22d3767441e20c8054821c0f205a,30,0xcd719aa20be4fd86e619b0263c3ad098419b1335e091c70d99ad00ac11bc081016c331c6628650998f332866105eb1981014a5a407d5800d⟩,
⟨6570,0xd9169bb3a20f1064021c0f205a,41,0x28218f82bc81a7834d312c6128c208361304e60a0c12088a03ca66a810c0dca1b7c091c70d99ad1f5a0040041000d00ac2c4c5eb016c1942663ccca1981014a6638cc519842d203eac23799ac⟩,
⟨6573,0xd9169bb3a20f106402a410e079,65,0xd6419500fcc63418581f66349020c949f18021238835957a14305540a4e1649297045d4bd095ef21a8434486c118f21b254fcc758e29214c417cccc999117ac5f602378e320d5a1aa8352848226101ae834613f60ce81ba498f04941c6666a8081016c1942663ccca1981014a5a407d58eb4331c6628cc20056⟩,
⟨6574,0xd37092c3e010007f83f41e40f107403401600a0048822003c01c,4,0x2afc1adcadf91cd⟩,
⟨6575,0x369dac8d4de6e849614807f83f41e20e106e02c0140091044021c0d006002d8160092008,23,0x3b9c10c9449069e38bc6b0946b1cca3a900069991331c5e5c80406ba0d184fd833a06e91c6465b0714931e⟩,
⟨6575,0xda76c8b5379ba12585201fe0fd07882c0140091044021c0d006002d8160092008,32,0x1aac35841a796d2042e3a4c83d175e2e06349071797452e365128ba919af324864608040e29001a665071906ba0d184fd833a06e9263c5e5c75a198e⟩,
⟨6576,0x6d3b645a9b0a403fc1fa0f107403701b40d005802800d006002c0124010005,19,0x864773834f2b503584b61172a2e8a3a847520e9d33226650bcb8eb432785708bec198e⟩,
⟨38,0x6d3b645a9bcdd092c4121500a403fc1fa0f107402c010e068030016c0b00490120050020008,25,0x26002857bc10b90b41a4838bcb8d944a33606368ae1000d1eca6650bec0e320d5a19d0241131e092838cc75a198e⟩,
⟨6576,0x1ac8d4d88242900ff07883841b40c6058028012208e04381a00b00490220090028008,10,0x6a918bb2e545cb48378d6108320d3c00a000d⟩,
⟨38,0x6c8b4dd9d1078832010e079,90,0x92b106b2ae824701f117af297c34046920ee7042e086404f19b0004c419c82e99af0f463f585470bfe04ea668060082de02941a8ccc9189630c66128c02187f313e5fe8cd2019b304e60a0c129824305422280f299ad263c6618984049406c0045c59706ba090438cc2ef069c0d181ba46ed8e32335466b0237810202d83284cc78eb433283eb40080082001a19d09fb169000ac6664cc8998e33146610052998116262f587d58f65⟩,
⟨258,0x3591a6ece8892c23811808804001fe0fd07903c41d00e1054826010e07902c0124082011,26,0x8b514c02c9259b8cb5118f2b845680b8a17201a481d6ca8204ec016017e02f985ce02941ef028f800d33146610cbf1981⟩,
⟨1135,0x6c8f4dd9d112583c81e20e1054826010e0790348160092041,30,0x868908131dc47342f5105f263c1268cd38ec302043f5c6188fda18082bf87bd0f6f19cc3eb4006998116265fe4c03181331326690cce0f2a⟩,
⟨6570,0xdbf6c8c2000ff07e83c81e20e807083701ae0d005802a410e060,17,0x1177299c5eb0bd5175c2da459b0757118f32d464f0ca798ee2b8457042f5175e⟩,
⟨368,0x37afa6ece8830013008003c8160022005,14,0x36f01700e7a2c4cc1e84ec0b9c02d83de051f300c6604b480bd6⟩,
⟨6572,0xd91ea774dd9d107903c41d00e106002a413008703c81800b0011,45,0x8d0dbc0ff82d98d6201440334b8a17251b2c66a87eb8c3102e0045408d875a0e9c5d64a820db009d838702f985de0b9c17dc05b07bc0a3e003433a13f62d2066045898bd62ff26018c0999a433383db07bd198f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6573,0x1b23cdd65dc1f80c003c81a40ba05802a8104040017,16,0xb2e19e43b306e716c83c687e88c041f5a19d09fb1690162660f4cd2199c⟩,
⟨6575,0x1b23d64e9bb3a20fd07903c41d00e106e035c1a00ba05802a4136096048022010e07903a01800b0041,33,0x128b252c565c74e8284316c45d0a69919a31d228b8a849201148446d48bb8f8514ec3be457f8aea18623f5ccd50010001a2c4cc4c99a433383db07bd1797⟩,
⟨6576,0xd91ea774dd9d107903c41c20c0054826012008703c81a40c0058,68,0x289a2554519090831f663d44928f8531d21d9857f9030186245d8a848eac1f90290852385970b221c8433c86e31a4a5c8cb8a1725335e3f54cd68e440aba5d646e505b000f00dd870e0db00a420c1c08b965f169a5df871985f809281ef07d6800d0ce84fd8cbf198116262f58c03183d31326690cce198f093466b07951690⟩,
⟨6578,0x1b23cdd03f01b60c003c81a40ba05802a8104040017,16,0xb2e19e03b306e716c83c687e88c041f5a19d09fb1690162660f4cd2199c⟩,
⟨6058,0x36fdb23d64e6e81e20e106d83201600a904c024410e07903481680b0041,32,0x27203ab8c96993d31da4360bd515b82f2e66c82ae807800821484a1014210f9217dc7d693f62d203eac02b0b13300c6690cce0f2a263c046c6d8000d⟩,
⟨6578,0x1b23d64e6e84960fc07083681a00b0054826012208703c81a40b0041,20,0x25ac4024c6598eb31d243605a90ef916c83c0078d0fd118083eb49fb183d33486670795105f⟩,
⟨6058,0x1a6ece883c419008703c81a40b4058,56,0x23aa4b5851098bf319663d4a8498ed31d2290886c0f8514ec3be457f8aea18623f5ccd501152f2e66c8ba317aa023637286e60db0001a4fd8cc08b1331326690cce0f6c1ef4663c24d19ac1e544c7882f99b0194211bc5eb16901ca63c78cc20026014a01587d58f1d⟩,
⟨1135,0xd3767441e20c804381e40d2058,36,0xd6e473886290392f2e655035d19b21c52120834606e91c645ea882f931e33601268cd6198f194211bc7298f1d1e3c3ca833a13f62d200158cc200a533022f587d58026⟩,
⟨6058,0x1bd7ce883801b40c804381f80f807903401680b004101d00c0040011,24,0x165031a8c4d986b04cc089810c036a194237286df198f048a3ad4008000d2d203eac02b198e331466100528b13⟩,
⟨258,0x3591a6ece8892c23811808804001fe0fd07883a01c20cd054826010e07902c0124082011,13,0x17d62b620408a8205f3016002d83de051f001a65f8cc09714⟩,
⟨258,0x3591a6ece883c41c20c804381e40b0011,41,0xbde2fac5d507a4153b0204349007f0ca1331e6628cc20f652ff2604cc2602061fb43f5c61881700bee54102f980b60f78147cc0319812d20029444500ea001a11bc5eb0fab30546690cce0026⟩,
⟨258,0x1a6ece883c419008703c81680b0011,53,0x3e0013e365865099aa33583db07a417592fb4040805817aa2a0838702e085f80be617382fb8fd7016c30c47ed088a0f7805c0075051f001a5a4002b1984014a65f8cc08f652ff26018c09982a30982bc4c4c99a416263f54103046f17ac3eaccce0026⟩,
⟨6058,0x1a6ece883c419009004381e40b4058,61,0x17231f905c50b9285af335e19446e50c3107ac3228bac8db00cc83ad4bed15070b6022280358376331e2cb870e052102780c1c08b8ca12cbe2d34bbf05f8334e12503de000d27ec5a4002b198e33146610052997e33023d94c03181315e26264cd20b131faa08182378bd61f5666700130102⟩,
⟨1734,0x6c8f4dd9d112583c41c00da05802a412208703c81d00d006002d0160092041,29,0x10d831dc3bec2f50a8b26422908af795090d8c3d2082f8f65040c3ad4cd08f6c1d623f5c618820015e26264cd20b13331c6628cc2199c⟩,
⟨1734,0x1a6ece883c41c00c804381e40b4058,36,0x2781e7c2eb088a03ca1b1898419b11b9409141018ca1331e080075a8fad001a5a4002b198e331466100529981300c60a8578846f31326690cce002616262f587d597aa⟩,
⟨6575,0x1a6ece886a01fa0f107403841740b00548280122087,12,0x32a656fcc5f957e239e5540840917521a25e5c98f105f⟩,
⟨6576,0x69bb3a20f106402e815208703c81680b0049,45,0x14a0be21f0ca35944a1d443a849c717632ea83d20cd798eb200e40248040fad27ec01587b29797040c4c7810180a50ef02bc4237989916262f5876198063348667001306c63302003424d16901f56040882f97aa⟩,
⟨6577,0x337424b08c02ec13007902c0124082005,3,0x5283e385f3⟩,
⟨6578,0x1a9cd3767441e20c804381e40b4058,23,0x1e7c0a501d10bac22280f299b0336232847d6800d2d206610052998117ac3eacc03182a33486670013046f⟩,
⟨6576,0x1a6ece883c419008703c81680b0049,23,0x5c40cd8208111466c0cd8800d0ce85a40052998116262f587d5980630546690cce002608de36c0cc799b2⟩,
⟨6579,0x3647a6ed36892c1fe0fd07903c41c20dc06a02a41220870390180090010,14,0xb3310d8231e6540c7719aa2b8217a8645049a1eca5e5c98f0f6c⟩,
⟨258,0xd3767441e20c804381e40b4058,51,0x3a7480413082e8c0dd823185f30bee0ce80aa89a60a5a066c44519b333603f5c6188115023637286e60ae21b605f68cc799b2263c5e5c36317aa0204003433a13f62d200158cc200a5330260a81030af108de6264cd2199c004c2c4c5eb0fab⟩,
⟨1734,0x1b23d63892c1fe0fd07c03c41c00da06402e81600a90500260122087030010403c019,13,0x15ef21b24c84c771007325c4e447a406071d624fd87b2905f⟩,
⟨1734,0xd3767441e20c804381e40b0049,52,0x19d451acb8e8e2f2fac5f547e685ea32e465b0714931e0d8c417c3de07f02a085f4c0a502080ef03eb40068056331c6628cc2180630542bc4c4c99a416263f54103046f17ac66700130e320d38177805286ba0d184fd833a06e902045a407d59981⟩,
⟨6058,0xd91ea774dd9d107e83c41800a904c021c0f2072030016c0b0048,23,0x63ac85319af263c125024119ac2a083228cc20f651c6438cc35d068c27ec19d0374969033025f6875a998f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨258,0x69bb3a20f1064021c0f2058,28,0x2aa269844517aa19421b182ef069c02042bc4103046f001a19d09fb169000ac6610052998116262f587d5982a31326690cce0026⟩,
⟨1135,0x3757ac8d4de9b81e40f107403841800b0054826012008703c8124082018,29,0x116a29805924b37196832a0463cada15a02e403490058075b0eb41d382e084940f78003458997f9302666902e705f32d2017e0cbf1981⟩,
⟨1135,0xd91e9bb3a20f1060026010e07902d0164092018,39,0x3bd85288c302f4629087e890d821b266bcc75900908c64c7882f851f08de3d20a820ccf0bac33346658cc61f5a4fd8cc7198a33082c4c5eb0f6530546690cce05f31c3817dccc09690⟩,
⟨1734,0x1ac9d37674428011c060026012008002c80e0030005,14,0x2d986ff0184170424a07bc0ce84fd85eb05ce2d2017e0cbf1981⟩,
⟨6058,0xd3767441e20c804381e40d205a,53,0x16b0091c527cabd15502f4645d4b2494b821b0463c8689036321063ac8048463263c417c28f86c62a083c747050f2a001a4fd85898bd6302660f4cd2199c0bee17ccb4805f832fc6604bed0eb500ac37306d8198f194211bc32c0102004c02947d59984⟩,
⟨1734,0xd91ea774dd9d107883a01ae0c0054826012008703c81800b2018,34,0xcd500cd1fae02c02d98c310eb41d3806106c60b8212503de000d0ce84fd85898bd6302660f4cd2199c0b9c17e0cbf0eb51ed83de8bed198f2a0817cccc09690⟩,
⟨1734,0x1b23d4ee9bb3a20f106b830015209804381e40e80680300164090018,31,0x2aa86180ef914843f4486c10d9335e63ac8048463263c417c28f86c62a0832289fb198417ac3d94c4c99a4333817dc2f999812d203de875a998f⟩,
⟨6572,0x1bd706001f40f206802e01580aa041018009c048005,18,0xc470a081080151c5c2083615ac258c0cc8c1618602d90589983d313262906e5011b⟩,
⟨300,0x69bb3a20f1064021c0f205a,53,0x5f128943a5075097971fa266b0804037608c61fcc19d019b263c4c2028f89a6111404b036317aa1b943730bac8db00d523ad46f7998f194211bc70e05f30b9c17dc32c000d0ce84fd8b48005633080294cc08b1317ac3eacc1519a4333800987098102⟩,
⟨1135,0x3647a6ece8e5d81fa0f807903c41d00e106002e8152098048021c10007a01d00e0038019,39,0x28547eb94c52988252cabf1565121024707da05b0124a45d8a8485aa170e0b7039e87370d781d5403604ec09281ef0b48198117ac3d94c03183d3348667008b800d2f2e66185971504⟩,
⟨1734,0x69bb3a20f1064021c0f2069,41,0x18eb214c66bc98f0e2b08de541078e8e0a1e543eb45898e320d5a1a7071986ba0d184fd8374863b1fa21a8cc5219a40ce82f58cce00262fb4663c650864a0bbc04b0cc096901f5602940811984⟩,
⟨6058,0x1ac911888743f80ff07e83c41d00e105d02c01520a104d8240110087,15,0x4938b8d9400248855f8ac114d522ea5924a5c1201206c62d48c798ee⟩,
⟨6576,0x36fdb23d64892c1fe0fd07883a01c20dc06c03401600a9044821c0c0054,21,0x17902cd053406dd17ac2f465cb8cd515a32f2e6544ae0993c32d457088c798ee0bd45f688329067⟩,
⟨6058,0x36fdb23d64892c1fe0fd07883a01c20da06c03401900ba05802a4142096048021c0c0054,21,0x17a32ec454809b996b02e8c5c6cba9148f3360419cbd513f60bd4653ccb515c232106544ae097da⟩,
⟨6058,0x1b7ed91eb244960ff07e83c41d00e106d03601a00c805d02c0152096048021c0c0054,8,0x2ea43a8474e17aa32785708bcb97da⟩,
⟨1135,0xd3767441e20c8054824010e079,61,0x9e01f80b30b8a0d962f5416c07eb82dc186201b0276046f09281ef07d6805616265fe4c0318581c2638c86e206ad0d541a9434e0e330c76045c0068fd10d466290cd20bd6333800987b617da331e32846450e261eca661032505de014a0408a8206ba0d184fd833a06e902585a407d59981⟩,
⟨258,0x69bb3a20f106402a410e079,33,0x18eb214c66bc98f0e2b08de541064519841eca389871906ba0d184fd8374863b0c941778cc080a502043f44351812c3148669033a169017ac3eaccce0026⟩,
⟨38,0x34dd9d1078832010e079,20,0x2aa269844501020d8c177834e012c30546690cce0026001a19d09fb1690014a66045eb0fab⟩,
⟨258,0x6c8b4dd9d1078030013009003c81a00c005a02480e8030005,35,0x2ca063519a40aa8626cc358c3a186030c413307710430046c6e50dbe0492125070d85c10bf017dc7d68010162605b0cc7198a33081ef0b480bd606c80208cbf1981⟩,
⟨243,0xd9169bb3a20c8048021c0f205a,34,0x5f918971b3666900221804300060180a5010201e60d903de0082001a01585eb197e1e4e00987d697d81ef005b0650998f33286604052998e33146610b480fab⟩,
⟨258,0x2000e106e03681ae0d005d02c014009b048822010e060,2,0x74e9008⟩,
⟨300,0x6eaf6459fece8e6e84960f005802a413009104381e40d006002d0124082018,58,0x92018ea24a652b8869891c12523cc0a1d02160b723b88af786e318dc3f206920220263236580810d612e4639947a88e44186430c47ed0be01faa08987a2189930980818cd213f6332265f8cca016c20be17cc231851f1d68372810c17481b9809240068e1b0bee6638cc51984⟩,
⟨1135,0xcdd050018009803e81e40e205d02a8104060018,10,0x2d986860ea61b9c4b28b640ce84fd8b480b13⟩,
⟨300,0x6c8b4dd9d10780300152098048821c0f20680300168092018,44,0xea619fc36f06c908de079cc1e184931121550c359898312c6250cd009a315e666487a90c3a0258086008d8dca330c092497a0b2e1c3617cc2e705f71f5a003433a199116262f580b61981331c6628cc21690⟩,
⟨851,0x1bd7d9169bb3a224b07802a413009104381e40d006002d0124082008,28,0x1c880d4c113021804c209247a892f41c3630a47ed0ec33362080c7a2184c300c00349fb19941d6805b0cc0998e3314661028f905f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨243,0xd9169bb3a20c8054821c0f205a,69,0x9e7050c09d48d9907d04a01a6034d82611ac2402433b05b025e8386c6560d9605f80ac008f8ec33362080c03198043092601cbfd182f312e6258c498ae1334066487a90c3a33480d4c1b0012c20be147c079816c1942663cbec0eb433280040041000d0ce84fd8b48005633226638cc500a533022c4c5eb0fab1e4e0098cc20fad⟩,
⟨300,0xd91e9bb3a20c8048021c0f205a,25,0x5b3016e1b7868307530dfe26e03de0fad001a19d09fb169033080294cc08b1318523d540130bd61f5660f4cd2199c⟩,
⟨851,0x3647a6d078032010e07903401680b0041,21,0x20a19423f5c63e0a47331e2bf457e0a7b15d00818571800d2d203eac5898c291eaa6130cd2199c⟩,
⟨1135,0xd91e9bb3a39a30cf03f01c20cf060028010e07903881a0092030,25,0x11612e541bec5210fd70d0c2e1c5280ee612ca08d47c00b0a0e923f4400686742d2066045898c2917ac60f4cd2199c⟩,
⟨1734,0x1a6ece8850018009803c81c4040018,13,0x6de0b661d4c37f867427ec2c4c61489a30b9c6604b480bd6⟩,
⟨3058,0x33fd9d1cdd078033814007e83c81c20d8067830013009104001c80c005a02b01500820380180084038018,21,0x1253247624706cd09252e4e258c7500686289450e82d985b90ce84fd8cbf05f708c65a4028f931b⟩,
⟨1135,0x1b23d3767441800b004c024411008703c81c40d006002d0164092018,49,0x17851d403a88a3185f10dd82fc823798d231ae62f0c5d900820244c6c6b08463143a333c65f0cbc199633189fb198e33146610c460b0818523eb4589851f1c2617e470e05f713462f58cc30b2e0be61738cc096900d8c60f4cd2199c⟩,
⟨2589,0xd91ea774dd9d1cd183841b40c005d02a412208703e81e40e80710340164060021,30,0x5139009220a45d898c86fb148434943430b8714a02fa04b28c0a27ec66045898c2917ac60f4c5219a43338417c97a07f00d52663c33a1690⟩,
⟨2599,0x6eaf593a6ece883f41b00d70680300152098048821c0f20710340180038018,44,0x21a6290848e0a87124a5d784b18ea00d0c51282d985b90ce86638cc5198432fc268ccc30b2e0b9c3ad4cd08f6c2fb42c206148fad16262f5880418eb20124bd082f85f70fe01b18c1e99a40be666049fb1690⟩,
⟨2599,0x6eaf593a6ece883f41b00d706a03401800a904c024410e07903881a00c0018,20,0x2f0a3a8074a14660be21bb0513900827ec417c2fb92f40be66604b4807f00d8c60f4cd20eb5⟩,
⟨300,0xd3767441900a904381e40b4018,51,0x3c0812f0993263236585138fd1143a2b586e50dcc1ed85d646d80eb52fb4663c650846f0d8c4bd04d18e1c0be617382fb85f9001a5a4002b00a5330260f4c4c99a433382c206148f551626417c0960e1306a603cc7938fad004c2f587d59984⟩,
⟨243,0x69bb3a20c8054821c0f205a,10,0x32c012c06a603cc5eb0fab1e4e0098cc20fad⟩,
⟨298,0x6c8b4dd9d1064021c0f205a,40,0xa7c1a6059886763010099810c0dca1b7c36b817e02b004060cb008b836102d804a8650998f3328004004106742d206638cc500a533022c4c5eb0fab1e4e0098cc20fad03362228079800d⟩,
⟨243,0x34dd9d1064021c0f205a,77,0xa3c31fe63e868a8e7c24ac55dc4aa971b263246d411f8ef6123809a012f0ef91dc222607e888401f0a66b056b0dcc22105d646d806a91d6a37bccc30a42331e38704210b2e0fe006f40f285f30bee1fcc34b879916106264c1e982a0cb0384c4ee0c2933480d4c7aa999c025407700cd888a01e60040041000d0ce85a4002b00a533022c4c5eb0fab1e4e0098cc20fad⟩,
⟨298,0x69bb3a397612583c013009003c81a00b004902080e8032005,19,0xb5c7a90c3a2fec6224cd21803300c13b00a504940f783eb4cc7198a330866041b00082⟩,
⟨300,0x37afa6ece883c01b40ba054828013609104382000f20700340160092038,26,0x80498eb1b2c434011011762a1231f0a580a421dc43b9c5248f51001a6644cc7198a3308417c97a184c1be63bcc5799899⟩,
⟨300,0x37afa6ece883c01b40c005d02a414009104382000f407903901a00b005602480e802e008,23,0x62405040ed5170416981a2098b12c632d44d1812c0b5e3bcc5b30df315e64fd8b480b1317ac60f4c461899⟩,
⟨476,0x3591a9bcdd092c29010007f83f41ca0e106e0340160091044021c0d006002d8160092008,21,0x16651a4850e810b8e2f069e51ac6b08ea41cca003480406ba0dd21a309fb06741c6465b07148e2b⟩,
⟨476,0x1b4ed916a6f37424b0a404001fe0fd06802c012208804381a00c806002d8160092008,37,0xd561ac25b481a702171d2641e8baf17031a4838bc6d4971b28945d480ee0ee21dce0034cc88dc41bb6665ccca10080d741ba434613f60ce838c8c8c19241c5238ac75a198e⟩,
⟨515,0x37ae07903401940b005602480f007403800b8050010005,10,0x2d209f004cc150c56882191de606840081899⟩,
⟨330,0xdd5ec8b4dd9d1078030015209104381e40d006002d8160092019,48,0x151a027c98c8d9603b8080c7a887a3186430a47ed012c023e0528c2c184c300c0818cd2199116262f587130e321bb61ab435506a50d38045ccca0360010400347158eb4331c6628cc2105f25e81ae8374868c27ec19d0b481981⟩,
⟨727,0xd3767441f80f006002a414009104382000f206802d8160092019,27,0x4b0600811f14303000ccc9991331c6628cc20b1317ac38987190ddb0d5a1a7035d06e90d184fd833a169033020d80041000d⟩,
⟨300,0x1bd7d3767441e00da06002e81520a0048821c10007a03c81c80d005802b0124074019,8,0x23e04b0c030b1317ac0d80041000d⟩,
⟨1135,0x37adb4ed63892c2f00fd04001e40e206803201600ac04900f006402e005,12,0x30925ff4105027518f816bc3268a8e1be600407711991⟩,
⟨476,0xdeb6d3b645a9bcdd092c1fa0f006802c012208804382000f207103401900c005b02c0124032017,18,0xee179b30923914c4b046f1c4c376c35686ab0d184fd833a0eb4331c0d80041000d⟩,
⟨28,0x10007903881a00ca05802b012407001c00a0040010005,11,0x100069f041010065fa8133001c04323bcc0d08010⟩,
⟨90,0xda76b1c49611904001e80f207203881a00b004902080c0010005,9,0x5a196a079c5239849311229e0c019991⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨90,0x6c8b4dd9d1078030015209104381e40d006002d8160092019,44,0x311262584cb846f03b8047c02d001c02580b5ccd009a333243d4861d014a25e8417c7d68b1317ac38987190ddb0d5a1a7035d06e90d184fd833a1690022e66501b00082001a147c71599811d686638cc51984⟩,
⟨28,0x3645a6ece8832010e079,51,0x9d445a811f2ff40070614832c304806d40cd8208134c222802d051f02540d800b60ca1331e6650008008200ac6674ccc1991331c66285898bd61e4e0098cc20fad1c4c376c374868c0d3819d09fb0e33022e177807999812d203eac052800d⟩,
⟨90,0x34dd9d1064021c0f2058,62,0x7328df42e363ad4692998f0fe03284b91875325e8417c65a8d0816cc12505238fd713002648579817014f62bf457e0c0200ac2c4c79399841f5a38c83568e330d741ba434619811852268c34e13f6307a6230c4c888a03b63d54013000d014a3f4435198a4334803cc33a169017ac3eaccce001c⟩,
⟨298,0x36a1b23d3767472ec0c004c02400f407903881a0074005,20,0x1ac145c4840b85124a1d643aa875309281ef0b4819811852268c5eb17f9307a6230cd2199c⟩,
⟨300,0xdbf6a743c00ff07e83c01c20d806802800f2060,5,0xfac1d423a70bcd998f⟩,
⟨330,0xd91ea774dd9d107e83c01c20da06c03401740a9050026c12208703d01e40e4068030017808203a,33,0x9e042a0fbc3780ee112105424723894d14843f5c543812c31d64024804000d331c6628cc21986165c30a47aa98aa33486670cd08f6c2fb4663c82f92f4⟩,
⟨28,0x1a6ece8832010e079,54,0x6b78d6204bc264c98d93191b2c0528715812a33423db0bed198f1942192831d8e1300b43f44351888a3148268c0ed8c2933483d54cce001c0d7438cc2ef069c0d181aac35686e91c6438980798f27004c2f58cc08fad001a19d09fb16901f560158cc200a5⟩,
⟨38,0x1a6f13f03201740b0054829010e08003c81680a2011,30,0x7de15a01a0014188b50a47163e2a7858316901f563acc02b0f551e90040cbed0d2501fc3c80c2619a433386650665998f1f5a3288006998c⟩,
⟨38,0x34819d1cd203201740a9048021c0f205a,50,0x56a05062bde542458f916a2b403f6801315071ac834947a40f55069e018807f00af02060d9024a00821d660158cd0998d2fb4613066585f802da3c80b480fab014a318011599a4333866507d68ca21b94046c6d8198f331800700069986⟩,
⟨90,0x3647a40cfe83c81e20e106e03681ae0ba054828013609104381e40d006002c0100074028,11,0x290c54f10d91fb463ac0811009263c2160aa0905f⟩,
⟨243,0xd4e83d81c20da05d02e016e0b00548280136096048821c0f2071034012406c01b,7,0x52d88680a3031d663dc1971176⟩,
⟨298,0x1a40ce882c4152091,3,0x555497892ef⟩,
⟨38,0x33a20c804381e40b4040,54,0x798f85221037cc5218fda14a62c7c0810b02025405d07aa805a1d86417c28f802610be5d1859180531b9839102f985ce0bee36c0665822b02da3eb4006867427ec5a40cc180a51e40328875980562fb46018c4c99a433386650cc7998c003865f85ea8fab⟩,
⟨90,0x6c8f4819fd07903c41a00b0054825810e08003c81a00b0038,14,0x51711761f0a17a87eb8a431be62bd857a8a9e31326690cce1541⟩,
⟨243,0x69bc4cc24b03d01e40d00580248044010005,14,0x6370ee01ac808800328d080a0c03f8c2619a433386650cc7998c⟩,
⟨330,0x1b23d2067442000f207883b01cc0e106682e01520a6,3,0x5314b8a1507⟩,
⟨175,0x69bf4819d1cdd030015208703c81a00c005b02c012407002100b8050022008,74,0x92e0e2f2cd4344c93b19683234527cc8a18dc327464ecc9c993e1d485ca8b8704551ac40b080f608210a0a13c07aa814a2e360278634171f1fa200ac7838ee81f003e0c40a8fda15a42b9c57911762a122a782d105af2bde291c0798d2501fc02bc0068eb333426634bed17f930986264cd2199c3328663ccc60e320d5a1a7033a13f62d2066183f805b0⟩,
⟨330,0x1b2308003c81e20e106d02e81600a9050026c122087,9,0x10d1210263ac8e7900920724c78aa0905f⟩,
⟨101,0x34de26612583f40fc07c03d01e40e206802c0124010005,16,0x1ac8342863702171dc00d44032820a196a6130cd20fd733386650cc7998c⟩,
⟨38,0x19d1064021c0f2040,70,0xa580ee821a02b9c8bb15090b5e57bc03298eb065c2a7c54e8af01eaa05287ed0a9e04ea5ff0c0d012a08ca1250057885f02981fc016f004116460d803250634022e2e2471985de0d381a3035686e91b8838c80130bd500200208006867427ec5a407d580a51e403288759805633426634bed0def300c6264cd2199c3328663ccc6001c⟩,
⟨101,0xd37e6e849609804801e40d006002d0124082005,29,0x6c930d600c00d08266068c03f81b219a732fc00400410def300c61305898ccb18602f94630022b33486670cca0fad1b9436c0cc7998c⟩,
⟨175,0x1a6f12584001fa0f107403701b60b004c02400d005a02c0124030005,18,0xad88d251b2c03f8031049406e850902fb146a28904fd8c2619a433386650cc7998c⟩,
⟨175,0x19d106402e81600a9048021c0f205a,61,0x102d1e605424bdd080b2bde3be47708fc818f801d01bb172304400188b8a17251b2c66a8ba300af014a66347598056309805b4b480fab1fb430c46180e44045600341a99984040c1de07bb0dcc15e437286d80ccb1f5a6264cd2199c1e402c4c7a40c2917ca328801317da3328663ccc6001c⟩,
⟨332,0x19d106402e815209004381e40b403a,22,0xaaa14ed29de02bc597835319963eb4cca198f33186610032802619443c8000e00a500ac5a407d5800d⟩,
⟨364,0x34de24b07883a017609804801e40d005a0248104030005,41,0x1679046e35886cb0d25069e018811703740be01ee4ba306b10d661abca0789c60ce84fd8cd0998d3098318011582060ef03dd86e60f8515e437286d80ccb1f5a6264cd2199c3328663ccc60b13⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨175,0x67441900a9048021c0f205a,28,0x169253b4a77814c015e05b00328056014a05b4b480fab001a0d4c6658fad1e4066107a40c2917ca328801317da3328663ccc6001c⟩,
⟨175,0x33a20c8054821c0f205a,40,0x2ccc43608c7995031dc66a8ae185ea25ee4c780578f48331a3acc02b17da1fb430a45f28e4404566690006835333080818790199c0ef0332c7d680261eec3288cca0dcc1b60663ccc6001c⟩,
⟨101,0x19d1064021c0f205a,59,0x106400a01a120dc09981a318c006ec64f80810ea41d865d7898f051f2e8c21f803285f7336222200578053023637286e6077806a631807220fda1b60332c1158be502da3eb4008000d27ec5a407d59984014a3dd87900ca21d6601586f7980633486670cca198f331800705898026⟩,
⟨175,0xd37892c2000ff0788384152098048021c0f206802d8160092018,33,0x15a0298653b4aaa14f022ec5424b8a15ef1a4a03cc07f036a09282cbc2d905dd0bbc0034c2619a433381ba4356868c0d3819d09fb154133285f68cc7998c⟩,
⟨243,0x34df9bb07e83c41600a904b021c1000790340160092041,22,0x51705ea22ec36587c28a41044037cc53d8bdb001a6130c4c99a433385504bed07781eec6650cc7998c⟩,
⟨243,0x69bf37624b07883841600a904381f00f206802c012408203a010805c028008,38,0x6b20fc8069c085caf78d252a1256888b5118f06b45ec8a5817b61dd03b8010187a301e60034cd0998d1bde6130cd20b132f2e3f44cce15412fb43f603bc0f763328663ccc605b0⟩,
⟨175,0x34de24b0788384152098048021c0f206802d8160092041,31,0x5550a7694ef01e62cbc37687bc05bc01041b00117015e1de0041000d1eec6018589868c0d384fd8bcb8fd10d466290cd2067433386650cc7998c⟩,
⟨243,0x36fdac912583fc1fa0f107083681b00d006402e81600a9048021c0c0054,9,0x120131dc441c83085ea2f545504cca17da⟩,
⟨332,0x6dfb58fa9d12583f41f00f107083681b00d006402e81600a9048021c10007a03001780b80540250124082011,22,0xcb119501f6456d0ad8971b01fa141852390b71fae03cc006999b31546690cce17972a826650bed198f⟩,
⟨364,0x1a9d07883841a205c0250124022005,3,0x3f4b8a0d96⟩,
⟨243,0xce883c41900b0054824010e079,45,0xc311fae05300798fad331c6628cc2198d1c64371035686ab1fa21a8cc5219a433386650cc78e130bba05b024a05b20c9402bc0130f20014a1a309fb06e90d4a1aa803286742d203eac75980561944663000e000d⟩,
⟨175,0x67441e20c8054824010e079,22,0xaaa14ed29de03cc59785dd0bbc192805780a51e403288759801c00ac009834e00650ce84fd8b480fab⟩,
⟨243,0x6eaf37626612581f80f807903881bc09803a,6,0x4a80d64126c34286810fd1⟩,
⟨332,0x1b50d91899c1800790388104060020,7,0x2e143aa8759307a6690cce0c29⟩,
⟨476,0x3f810007e83b01b80a5,3,0x59b8a5c94c0⟩,
⟨727,0x337607903881bc09e03a,3,0x24d84a80d6f⟩,
⟨814,0xe703b81bc0d0067822410e04e,3,0x3564833905d⟩,
⟨838,0x3f81cc0e506302000fd07603a41ca0dc06d033412004c,6,0x926943a2ae8344cb3516c5⟩,
⟨175,0x33a20c8054824010e079,98,0x6dd14320f72440448d908020fc247c6af1614126e5e941a311fe065c0770cb4191a323e6450c5a98ee31ac64e8c9c993e1d425ca8b870d6205ae1fc00a611762a1257bc079971b164c3cc007e898a1c263cd4bcd8fd80a0a03e4cc384e6228c125059789a20b6417742ef063c18523d540578fad001a6638cc51984014a3dd87900ca21d660158cd0998d311838c86e206e90d5a1aa8352868c0d384fd87e886a300ca6290cd206742d203eac013199c3328663ccc6001c⟩,
⟨249,0xd9183f41e40f107083681740a9050026c122087,3,0x52897b9797⟩,
⟨1135,0x69bc4960ff07e81e40e206802c0124082005,12,0x414291c5ed8a7730986264cd2199c3328663ccc60c29⟩,
⟨175,0x19d106402a410e079,51,0x552897892ef201064e40960e1308de45184d101741eaa03e42ee85de0b6c417c32100af1f5a0034cc7198a33080294cc68f2019443acc02b17da1c641ba4356868c0d384fd87e886a300ca6290cd206742d203eac013199c3328663ccc6001c⟩,
⟨28,0xce8832010e079,29,0x7bc00820d8032506420bbc2c94057869c00ca2c4c013180633486670cca198f19443c80cc6001c014a3eb4041000d0ce84fd8b480fab⟩,
⟨38,0x1b2206402a413208703c81a4092040,22,0x9d08b9019c63ca8b30197b32f865f4bec0f7827b45e00b4813bc27683ad0cc7198a032a3eac02b001c⟩,
⟨101,0xd3765201e40f106d03601740a9050026c132040,3,0x4e4c4300902⟩,
⟨165,0x3645a6e06402a410e0790248100030011,67,0x650b290a3c1ba65a28ac50ded146428688bb11031a003e145228a471be62a647ed0e861a483590c4c984c0a04140c6cb19a400c03d48032802631f6632cc7a9966327c631480d11f3276841889de13da0b9e17e400693f62cc065eccbe197d17ae0da8cca0eb400ac5f6070d9780199038d000e1690331c66280ca8fab⟩,
⟨165,0x1b22d37032015208703c8124080011,19,0x11078f824701ee18d033500a51c36003402b0e342f000070b48198e331406547d5836a⟩,
⟨175,0x1b23d3683201600a904c821c0f2069,17,0x13d8224063a49da102e2068394c78f0f2a00ac5980bc0001c2d203eac9de1062⟩,
⟨567,0xd91ea6c1c00ba05c02c015208804381e40e00680300168092011,31,0x3c186f98efb1fae3f68ad715be2b5e08dc6b08d24206266842818d9601fc3d207b60322198e3ac472e0eb5001a66381b5184c31326690cce0f55⟩,
⟨1135,0x3647a3e05d02c01520a004c821c10007903801a00b0040,10,0x7a40a1917943e145228df3153c6264cd2199c⟩,
⟨1462,0x3647a6eca403c81c20da05d02a414009b04c821c0e0040,10,0xc7493d8206801947a413bc20c421807aa8902⟩,
⟨1613,0x6c8f5edac7133092c1e606802c0124022005,13,0xdab0430017c1a785031ac8349c07f036a30986690cce17d6⟩,
⟨567,0x1a6e06402a410e0790248100030011,32,0x199e1934af78bca0b6c4ed011b80af10c03d5483113bc0b9e17e400693f600ac38d0cbc96602f005a40cbd997c32fa0070cc7198a032a3eac48100a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨165,0xd37032015208703c8124080011,11,0x2dc2530237014a3eb40068e3400385a400ca8fab⟩,
⟨38,0x1b22d37032015208703c8124080018,61,0x28422ee441077d0dd318dc31f462702203098085c6cb19a41ac234909489009318a3d487a89012091e44b4891912000ca408c01313bc27b4173c2fc8010001a4fd8b30197b33222f5c42f090220be1250cbe197d33285f6070d9780199038d0b4804991d686638cc501951f56015800e00a5⟩,
⟨567,0x34da0c804381e40e406902c0154092019,18,0x33f86bb0aa6010401f8ce51e3e19d0b480fab0038045c31a03600104372810c000d⟩,
⟨38,0xd9169b81900a904381e4092040,34,0x35d867f004a00fc1c5809b04cc01100a68237043037286df024706c018d033500261990386c7bc00100104003433a00561c685e0000e1690331c66280ca8fab⟩,
⟨333,0x3647a6dcd103801b40ba05802a414009b04c824410e07903801800b4049,26,0x9a886cf23be1b8c88202261a48374c6cb931a04a2402481711271e9038547588eb5001a6638cc5105f334866709de0f55⟩,
⟨567,0x3647af6d3683cc1c20d904c82040fa079034012406e005,18,0x71f824e042c086454b0ede15e42a2c7c0189933486670667998e3314663cbed0a53⟩,
⟨175,0xd37032015208703c8124080018,66,0x1f8091d2e46359010b809a2afc5c3069206cf2ce43f3c7e60fd1046e447c7ed196c224663acc638a452bde11bc84b10091794333cbed17d62fa85d8cbaa131e0b6c05347aa80af0ba0173c2fc800d27ec015871a19792cc05e00b48197b331c66280ca998517ae3eac42f090220be1250052997c32fa0070cce0026⟩,
⟨567,0x3647a6d07083201600a9050024410e0790348160092038,16,0x1fb4052857f0f5519cc337078f13f62cc05e0000e16901f566264cd2199c⟩,
⟨1008,0xd9183c81e20e106d02e81600a9050026c12208703c81a00b0038,5,0xaf61fb403e40a5199c⟩,
⟨1135,0x6bdb58fa3e08c03cc1520540248100032005,4,0x2c629146d58bca⟩,
⟨1776,0x364624b04001e40e206802c0124070005,14,0x1100cb91fae31f05238afd15d037cc54f184c31326690578199c⟩,
⟨515,0x1b23d4de8fb3a024b07903401600a9048821c0f20680300160092019,56,0xb018c010b8ed8148a349010190d32e360940c758ea4201040245a7067e1b602bc4c4c8af01fb42474498946b0dfa417c7eb8f5c0de03d541f80245025a19d03350e34331c5e00b3013f60fe001042d802de022e1bb035d803f0c686018cd2199c06c002080069985⟩,
⟨38,0x69b81900a904381e4092040,42,0xb5931b26323658101846f046e091409687f00d76010401f83600cb018d033500af300c6690cce002610bc12500528082001a19d002b0e3432f25e00b48197c32fa0070cc7198a032a2f5c7d58902⟩,
⟨165,0xd91e9bb3a00f207083681740a904d821c080018,7,0x16d89da05cf0bf265eccbe197d⟩,
⟨175,0x6b241c20da05d02c01520a004d824410e07903a01a40b0038,17,0xef921b02ba8c758fda2012052898f0f2c1e543eb4bed189933486670cca105f⟩,
⟨38,0x34dc0c8054821c0f2040,58,0x5558a4704bc3d7498c97230204399408a8af01fae3d547ed0f8407e0199032880af20be217824c84940214196031a066a014a6264c0319a402363728cce17591b603ad4bed1994331e328401309021f5a00349fb00561c6865e4b3017802d2065f0cbe801c331c66280ca8fab⟩,
⟨87,0x1b22d3765d81b40c005d028013209004381e40d006002d0124080029,50,0x6af8ea223664410b96975e1ba63f5802b8fa71f003f406b087a50a0636587ed0f5200c62b842848d24334003b4cc9189630946690c139828304860a824a01c727ec5a40ccc9991117c665070d83610104003466413da1d686638cc50195⟩,
⟨165,0xd916b1f47d9d012583c4160099048821c0f20680300124080029,31,0x510875086cf1fb41b5854c80a62e8a1bf4522902620424088c63900920104c787b2800d27ec65f4b300f78199038d09ed178027683ad028f905e⟩,
⟨166,0xd916b1f47c24b07803841b40ba058028013209104381e40e006802d0124074029,21,0xa45204406f0c63833920126264c150d96334801807a90f5127ec664445f036101040034664105e⟩,
⟨87,0xd9169bb3a00c005802a010e0790340180092040,45,0xfd01d843d6c7ed0d9615c2018ccd01992312c6128cd21827305060a80dd09dc014c02949fb0b4e3332664445f0361010433209ed005727683ad011b198e33140654006888b330a2f5ccbe197d2f00598071a1690⟩,
⟨87,0x3645a6e064021c0f2040,40,0x18f80a081a7834d15e46258c25184104303728c1398283048368c0dd0ded13c8015c664036117103284cc799940020020800680561c680070b48198e3314065445f088b004c66145eb8fab⟩,
⟨165,0x3647af4d63e8f83300e0050026411008703c81a00c005a02a012405200c,20,0x110291408d1018069a4d4c2568dbb1b2e22f8c15184c31326690cce03610104003472e0cc7⟩,
⟨166,0x6f5c0aa0490120030010005,3,0x6410c011b⟩,
⟨165,0x1b23d63e8fb3a024b070024410e0790340180092029,29,0x18c7014a402424c105e048a36581910e15198e4fd871a16602f00613028f89e4014c103848781aa037460a81b08082334866700cd800d⟩,
⟨237,0x11408743c019808003c81c20da06802e814009b04c822010e060,8,0x288439f49fb91e720423a849ec18cb⟩,
⟨363,0x1b23d6388a043a1f00f407803300f107083401900af054028013208804381e40d005802a0124078029,38,0x69382f62e46085c08d1595069a570025694e71b565f58bde17b401da3f680e88fad27ec0158cbc96602f0000700cd88be309862641b0808213c806e8c1519a433385a407d5800d⟩,
⟨363,0xd91eb1f47c0f106402a013209104381e40d0049,49,0xaaf148a5e5cbcc13be01da408c6678e1302d6631cc5f18bb32a865108049008239c475882f13f632f25980bc009e4124041ec49e80a6081c243c0d501ba30540d8404119a43338066c00692ee263c0294445998500380158b480fab⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨165,0x3647a6ed36e8f81900a8048821c0f2049,75,0x59b87bf996a1a10349c69097231fae518ca358e772e405c6c7e88f801f0620a8a2c0a451fb4349076c06fd05f416c00e8854e05ec085c10c8c68007e048032c0117011e17e40b5931e25dc36c005280a620f624802070f55127a243c4ee01a6035406e81b0808200ac65f471a178000385a407d5998e3314066c00688be11de222ccc2980630546264cd2199c⟩,
⟨288,0x1b23d4e88c03c019a06d035c1740a004d826412c09104401e40d006002d0160070005,22,0x8a8af01cea3d54baf131e1fae39407c20fda15e42b88c4c99a4333837306e5011b1b604f6c75a998f⟩,
⟨363,0x3647a9dd3768fb3a02240c803841800b0054024411008703c81a00b8044,27,0x20943f9890f04bc27700f08f551a4a4c786cb048f20124fd8b3017802d20066c00688be11166614c1518583348667028f92ee⟩,
⟨426,0xdd5ea773f81cc0e507101e00c8058821c0f20710340198088029,27,0x5c6c6898fd12d6455b8931823f10123bd848e825e1dc22260bc0019b001a22f8cd20eb500ac37306d8198f1c680070b480fab⟩,
⟨288,0x6c8f53ba6ed1f0320150099048821c0f2068,59,0x5b5051902872b1441ec49e8a45104a1fd80d508421eaa1fcc98809e402d6317c3548120327662f8c8d19073228632cc7a98ca318e6320c6318c5204c441082f13db002019d09fb16602f00066c00688be11166614c1519a4333836c071a175932f25a407d592ee1d6a663c02b001c⟩,
⟨38,0x1a6e064021c0f2040,44,0x2ff6151813a859e062c071432882de007e0d7c32c05f90240046c6e50db01bde663c65080a5038e6264c151806334823bccce0057117c066c4458026330a2f5c0080082001a65f471a0b4e00385a400ca8fab⟩,
⟨87,0x36479d012583c81b00a9050021c080018,10,0x82091f31e903d5483113bc0b9e59802fc997d⟩,
⟨165,0x34df9a206c035c14009904b01e40d006002d0124022005,36,0x163e2bc83668f85327c1b9c73e0ea01fa25c9c3d28c7d1ac43658692834d069e0d4408380fe06d43acc10c184c313239101120dca19963eb4cd2199c332836c0cc7998c⟩,
⟨263,0x22407883841b40ba050026c1220880438100074028,3,0x402498f0858⟩,
⟨38,0x64021c0f2040,61,0x9e412e840247ae01741eaa041c6b10fd72e4e5d2c0ca193b3194631cc6311e720bc12500528e4431326230c2602243348014c6e50dcc333844109da17591b60332cbed19940bc617e4cc7816d1d663288790198c004c3eb4006867427ec015871a19792cc02d38bc016901f5665f0cbe801c⟩,
⟨83,0x6b1b4d997612585002200f207883a01c00ba04c824011004902080e8070028,16,0x2b3e36586930fda05b41d6c3a6836a09da12503cd089231d263b8907888c⟩,
⟨288,0x1af2d36674042a198054828013208703c81c80c805a02c015009e049,15,0x1c6037e858c152c44082d80a4623be43b49a98c6c1b7a36b4a8c1062⟩,
⟨288,0xd91038019009904381e40d2049,57,0x135123be1b3c2f786e32e9208986e601201ac6349898e131a2590423402998cb31d24104cd217f3306e483c83115181c9c3b58672888c19a639747590e141d68394c75c000d27ec015871a1660169c5e00b480fab32f865f400e0b13004c3ca84660ccd19b8335466b866a⟩,
⟨363,0x3645a6d07883201520a004c821c0f2069,15,0x47cc7409041331c3c78cc500562cc05e0000e16901f563ca89de1062⟩,
⟨372,0x36440f106402a413208703c81a4092011,45,0x7320e9a668cc1b99a119ca28e076f97d62fa83dcc9ec93d827ac4f508f9997232d863a48171126241e13b44490b2d02d659805a70b131e54233066a8cd71c3638d0bc013b40240133401316901f5600709de1062⟩,
⟨372,0x1b2206402a413209004381e40d2049,47,0x64f8752112b2e5403e8af78c321fb434986b185061b2c1d343ad80d705b413b4c1e98132ff26628cd2198e1ee03d147a88ce402e8003402b0b4e16263ca866e13b4024033ac95c84cd004c5a407d5836a092865f0cbe801c⟩,
⟨372,0x1b22d37032013209004381e40d2049,36,0x1a481d6c3d297f30eb43394cc90f511d023de0cc7198a134822300ba19a0099a33ac24a12b900ac2d38bc016901f5665f0cbe8026119833707708cd719aa4ed0090001c⟩,
⟨363,0x6c881e20e106402a413209104381e40d2028,12,0x10e64c780b593f62cc05e00b480fab1e544ed000e105e⟩,
⟨404,0x6c8b4da0f006401e40d2049,4,0x1ef06638671998a⟩,
⟨363,0x1b2206402a413209104381e40d2049,24,0x27b063a49d092f21102065076f8f5902d65980bc016901f5665eccbe197d1e54233066e0cd519ae4ed0090001c⟩,
⟨288,0xd9169b819009904381e40d2049,50,0xbcb8fd101da300cc5f18bb152c473842b0dd320fc6648811102623ce624ccd018c719ca33ac80410091d023de0cc8931e110066380ca0f1e331422300b5905e02e84ed00900e1b27ec015871a16602f000098cbc001c2d203eac4660ccd⟩,
⟨363,0xd91838019009904381e40d2049,57,0x17442da44d4c84590ed272657bc24c0faf3196147cae098ee31d2014c818903420824188a8c088c1124334872993f600ac59805a717802d203eaccbd997c32fa007079508cc1eaa33707ba8f702ff260f46020fad1fae30c457f8f6e1ede33986668b1331326690013199c⟩,
⟨372,0x19d012583c81e20e807082a4132087,13,0x150322985d0cba213d627a847cc820906227785980bc013b4⟩,
⟨404,0xd646a6f4dd9d0125847022010007f83f41e40f107082a01320900300124082005,19,0x64e49ec0ea40f4a03e8b950d2419fc35843ad80d71348133424a0b4e2f0065f0cbe93b4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨288,0x69b819009904381e40d2049,45,0x19542026570498f08800b7e0650cc5088c02e84ed00b58fd718623f686020aff3132604cbfc8f6f1edc3dd4cd20f5519cc6670090066a1f5a003402b0b13004c65e000e16901f563ca84660ccd19b83b8466b8cd5⟩,
⟨288,0x34dc0c804381e40d2049,12,0x1e3e19ac10485f90240333400696901f5665f400e0026⟩,
⟨363,0x1b22d63e9b01900a904c821c0f2069,58,0x2ac80781c880c3c7528d962ebc3a8c6190e0a1fb41d683a684cd02363728c1e97f90928374c6d199a4110237b44f2193e1e5047cc9d0939402e841889de09021f5a00349fb166032f665f0cbe8b13004c3ca8cc88e1b1c685f6074097802d203eaccc7999427683ad002b001c⟩,
⟨426,0xdd5ebd3591a9bd1f085428011008703c41c20d806402a013209004381e4060029,28,0x275636ec75080392894349036787a51b2c01183a7075a09800d74266849401040034b480fab00ac65f0cbe8b13004c66389da001c⟩,
⟨363,0x6c8819009904381e40d2048,64,0x12c63f684fd00ed0b0462f8c5d8a96239c1c3c6e9907e0b60291837e902623ce408881098c72010402498f131020bc06a8bf717f4306460e84620ed61da63b5447288f111be23844d3888c02d62cb465093b4331e3a047bc17d81d68386ccca13f600ac38d0b300b4e2f000070b480fab16260098cc70ca3⟩,
⟨426,0x67403f81a00cc04001fe0fd07883801b00d506002e0142099048022010e00f,13,0x14012e404ab0220110223c05d589a993f62d201250cbe197d⟩,
⟨444,0x1bd7cfe03f41e20ed02080c0022005,4,0x123a03c0abf0f30⟩,
⟨465,0xd91eb23537a6cd1f65d83e00f207883a01c00c004c824011007902080e8050005,26,0x21e093d1ac25664adb15c6037802886cb15c11fae30c47ed075a0e9a13b43cd049416265fe4c1e99a4333866144491690⟩,
⟨515,0xd91ebd358fa6c07e03a01740b0054828013208703c816009a041,12,0x1432291854b0dac04783e147e88c041f5a0034cd2199c⟩,
⟨566,0x1b23d36092c1fa0f106882d812208003c81a40b0041,15,0x29885338a761f904c8452315ef30686264cd2199c26345c8c98e0fd5⟩,
⟨567,0x1af4d6388743300da06c82e816e0a904d8264122087,8,0x2e904d4cb6910182116418896418cb⟩,
⟨515,0xd91ea6c1c00c804c821c0f2069,52,0x18623f2011b15ef046e3f541018e132e4634909c9931c26344b2084681d1319663a4818902e229a41889de19a1112422307b60c1711b42cb472e0e151d62394c75a800d27ec015871a1660169c5e00b480fab32f665f0cbe801c004c3ca8cc7199c⟩,
⟨566,0x3757a6cce807f83f80fa07b03d01e20c002080e006e011,10,0x399074d09da1334c1e99a4165a59805a71690⟩,
⟨762,0x1bab07883841900a904c821c0f2069,30,0x439931e092808d8cb4196d147063a8c748892241e3c78beb17d52fa805d09fb16602f005a407d5997c32fa2c4c0130f2a276800704811062⟩,
⟨762,0x1b23d6383841900a904c821c0f2069,31,0x125044084cd27421dcc7098b0c15d03bfc78a8c291eaa0be84810fad2cc05e00b480fab32f665f0cbe8b13004c3ca8c1e9899334866709da001c⟩,
⟨1008,0x19908003f41e40e106d03601a80d005d0280136060,9,0x144a27ee3a84749193b31966328c6398c5⟩,
⟨1135,0x3593a6ece805002380c0054024009a04101c00a004a005,15,0x1c1835d88450e7802300ce081313482d38266969001281250cbe197d⟩,
⟨1420,0x1a6ed3683c4190099048021c0f2069,53,0x870dbc1aec06683f0204c0dd800c846f0434025069287a5023637309ed97591b60663c4778ca11e3c00349fb00561c6865e4b301780302660f4cd213b40eb41d38266849432f865f44d20b4e00385a4017d198e162666707d58026040605ac6518120⟩,
⟨1420,0xd3703c4190099048021c0f2069,54,0x91a932a08324ef81600a46088e0c5c48489250e785128a1d135105a21b3c35d817e1eea0dec1ae819b021222302c6075a099a269024a0fad0104003433a0b4e2f005a407d5997c32fa2c4c01317f9305460f4cd2199c2768007017d020302d666386518120⟩,
⟨1462,0x34dba40078832013209104381e40d2048,22,0xc63902620124f6cbac8880331e23bc65093f632f25980bc016901f564ed000e105e263c080c0b58ca3⟩,
⟨1420,0x69b81e20c804c821c0f2069,52,0x124a1cf048485961046160840e070f148c40609a886cf0d76631c4fd8f6f02fc4024475819b2620269c4460b2d0b6c4c7882f058c001a19d09fb197d2cc02d38bc00b13004c65e0b480fab306860f4cd2199c2768007017d020302d666386518120⟩,
⟨363,0x34dc0c804c821c0f2069,17,0xb0c111830a44788f550b180be81019899334866700b58b13004c66386518120⟩,
⟨175,0x1a6e064021c0f2069,67,0x5c8c8ba117a1a00290c2d78f851df234d053b142515fe2ba8bcb97981fb465984458102202602bc722189911004c786e5055d33483cb0bac8db000f066703b512ee0a42663c09e02f20290083832c0ca11ca63c7c33581170f9417e40b581201e543eb400693f600ac65f471a19792cc05e00589802632f00070b480fab⟩,
⟨83,0x1babd6367404960f2078838015209904802200f206802c0124082005,35,0x5710b9699511fae5e786188fda1b2c54eca9e8d630e9a0b6802980d7037860f4bfc820633482c4ccc289022a102cb4b3004cd06d413b424a197c32fa2d38cc5198e⟩,
⟨288,0xda76c874d824b08083c40f206802c0104060020,11,0x5f4c7eb0c0117fc6254c1c983d0e9a3f685899999⟩,
⟨83,0x1af2d6367404960f2078838015209904802200f20680300124082005,34,0x6d6821800bc0d3cc2417f501ae36586b1959f2b600480c7718e9241e550075800531a4c08b8276836a099a1250cbe197d1d703340a840b2d33146638b300b4e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨363,0xdd5ebcb34427e12583c81e20cc05d02a414009904381e40d00500278134092041,28,0x240445d88ef95ef26a23f203678c310dc62bcc2f782261b9437506d68c6d04403f54c4c984c040c66900068b130cd433409de1062⟩,
⟨515,0xda76c874d817807402e81600a9050026410e08003c81a00b0049,5,0xa19148c3e145470df3⟩,
⟨762,0x1b4ed90ebc843a0fc07883a01b20a904382040f2068028013c092041,18,0xa6797ba22ee5d7077d0dd418dc31b463e822030982ff061e0c311f5a0034ccc8cd0⟩,
⟨515,0x369db21d7969b043a0fc07883a01b20ba05802a414009904381e40d00500278134092041,19,0x34c82ab8dad18da01c0110034f1f0061247e81897312c626410182fa3332334010b800d⟩,
⟨762,0xd7966884961980bc82e014009904401e40d00500278134092005,19,0x4d4436791df0dc617bc2ab8dca1ba836b4636807004400d3cc249897312c19a86680217⟩,
⟨1420,0xdebebcb34424b0cc02e014009904401e40d00500278134092005,13,0x13510d9e477c37185ef044c37506d68c6d044061303350cd0⟩,
⟨83,0xd796b1b3a024b07903c41c00a904c821c0f20720340180092041,49,0x17492da44d4c84590ed2bde4c847eb058c17fc0be810198e920824354aa00f6b1d6005acc668d632e463498893939326384c686cb0498211a147c029950820c44ef000693f62f0065eccbe197d33323ae0596998a331c59805a70cd0⟩,
⟨363,0x69b33a020c06002a012007e03d01e40e006802c0124082005,39,0x10a021c8d4d108224245458af2124a2d9839e02d10d76291c023050601ae130026684940ce865f0cbe8b1306c20208c1c97f52fde6214c4b18270374269c4459985165a59805a71690⟩,
⟨515,0xd1f07c01fe0fd07883a01a00b0,6,0xaab15992afc5700adf97d3⟩,
⟨762,0x36f9b21d1f65d83e00ff07e83c41a00cd0580280110010,11,0x1238aba14be2aac5ea0acc95bc2b885c80be98203⟩,
⟨762,0xdbe6c8758da3ecbb05201fe0fd07883681a00a004d82441100870340160092008,18,0x83e92881ac6359063e834f069a085cb818d2605f46550c92191823ac003428f9310⟩,
⟨83,0x6bcb58d9d007903c41c00c004c821c0f20720340180092041,48,0x43036b41a8805e1b2c0be824c105e0a3e05ac7eb0b281faa2ff86008f6b1d606258c2519a4304e60a0c15189c03740cf01b089a71116014c7b28082001a4fd871a178032f865f4ccc8eb819a06614596998a331c59805a71690⟩,
⟨762,0x37afb4ed90ebc80f807903401800b405602480e0022005,3,0x3e046d68cd0⟩,
⟨710,0xdd5ec875e5ac6ce803c01800a9048022010e0790340180092041,59,0x4a00acb18eb127a2e1c22a8878058c1cf01600ee716cc02785738af2069a2a585450ded05f445d8af78a471a1430c86188d631ac83d5c3a680d707643f54c4c984c307a5fe410319a4010438d05899995165a59801b5022e099a3340276849432f865f45a71690331466380068902⟩,
⟨762,0xdd56c874d80f80780300120072024810404000a,5,0x17f6076460e87aa0774⟩,
⟨710,0x6c875e5ac6ce803c0180099048021c0f20720340180092041,17,0x2c620c42230075182a33480be826684941f5a0208006969032f865f4cc5198e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c00761dc401d0039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c0128024004600880108020014c007c00f001d0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x1060208040808000fe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032006300c40184030032200be017802e805c00b6016402c005500a801480288050009e0138026804c009601280248048008e01180228044008601080208040 else 0x18c031406200c30184030406000bf017a02f005d80ba017202e005b80b6016a02d005980b2016202c005700ad015802ac05500a90150029c05200a301440284050009f013c027404e009b0134026404c0097012c025404a0093012402445468090011e0238046808c011602280448088010e02180428084)) else (if page<4 then 0x202040007f80fe02d8332807e81c301f803ec07d00f8156c03dc07b00f501e806f007901ad030803c407800ef01dc03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b8c6a01ac035406a00d301a4034406800cf019c033406600cb0194032406400c7 else (if page<5 then 0x288050c0a10141028004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131026004bc096812b025204a00938126024a049009181220242047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c0850109021005c00830105014a04103268103 else 0x45c06340c6018b031406240c40186030a060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb017502e605c40b7816e02da05a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a581490290051c0a30145))) else (if page<9 then (if page<7 then 0x3a0073c0e701cd0398072c0e501c90390071c0e301c5038807080e081c0037e06f80de81bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b00d581a9035007440d381a6034a06900d181a2034206800cf819e033a06700cd846f033406640cc0197032c66b00c98192032206400c7818e else (if page<8 then 0x4240844108020f041c0834106020b032808240b58207040a082010202020446080437801ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ed81da03b207600eb81d603aa07500e981d2 else 0x4ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0235046808cc1190231046008b0115822a045208a01138226044a089011102210b180828110021f043c087410e021b0434086410c0217042c085410a0213)) else (if page<10 then 0x52c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c0257 else (if page<11 then 0x5b00b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297 else 0x6320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d9)))) else (if page<18 then (if page<15 then (if page<13 then 0x6bc0d741ae035b06b40d641ac035706ac0d541aa035206a20d401a7834e069a0d301a5834a06920d201a3834506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc196832c06560ca81948328064c0c94192032306420c8018f831e063a0c7018d831a else (if page<14 then 0x73a0e701cd839a07320e601cb8396072a0be81ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f else 0x7ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e)) else (if page<16 then 0x83e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883ef07dc0fb41f603eb07d40fa41f403e707cc0f901f183e207c20f801ef83de else (if page<17 then 0x8bc117422e045b08b4116422c045708ac11540d5045408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420 else 0x93c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204cd9847f08fc11f423e047b08f411e423c0d0608ee11d823a847408e611c8238847008dc11b4236046b08d411a4234046708cc1194232046308c41184230045f))) else (if page<21 then (if page<19 then 0x9be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825604ab095412a425404a7094c129425204a309441284250049f else (if page<20 then 0xa38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a1008b428385060a0a141028185020a02140027f84fe046c13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc13941f284e409c6138827084e0 else 0xab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d)) else (if page<23 then (if page<22 then 0xb3866b42cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d else 0xbb617682ec85d80bae17582ea85d40ba617482e885d000ae173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc36305be0b7a16f02dd85ba0b7216e02db85b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d) else (if page<24 then 0xc3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585e90bd0179c2f305e50bc817882f085e00bbe17782ee85dc else 0xcbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xd3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc619883308660 else (if page<27 then 0xdb81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e66b835b06b50d681acc35906b10d601abc3570d030d5a1ab035586aa0d521aa009706a70d4c1a9405f06a40d461a8835086a0 else 0xe3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd)) else (if page<29 then 0xeb61d680a6075902401d603ab87560eaa1d503a987520ea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e else (if page<30 then 0xf3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21ddc3bb07750ee81dcc3b907700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c else 0xfbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e903d187a20f421e803cf879e))) else (if page<34 then (if page<32 then 0x103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd066707f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df else (if page<33 then 0x10ba217042d885a10b22160083885710ac215442a085310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f else 0x113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e)) else (if page<36 then (if page<35 then 0x11be237846e88dc11b6236446c08d711ac235446a08d311a4234446808cf119c233446588ca1192232046388c6118a231046188c21182230045f88be117a22f019388bb117422e445c08b7116c22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e else 0x1240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023b847688ec11d623a847488e811ce239847288e411c6238847088e0) else (if page<37 then 0x12c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126024bc497092d125824ac49509291250249c49309251248248c4910921 else 0x133e26784ce899c133626684cc8998132e26584ca8994306c264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5185612d225a04b3896612ca25904b18962)))) else (if page<44 then (if page<41 then (if page<39 then 0x13be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0 else (if page<40 then 0x1440287c50f0a1c1436286850c8a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc2e3876809fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e0 else 0x14c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05130a251448288c5110a21)) else (if page<42 then 0x15462a885508aa0153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f15182a2c5448a88150e2a1885b8a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d066a05338a6614ca29905318a62 else (if page<43 then 0x15c82b8c5710ae115c02b7c56f020015ba2b7056d8ada15b22b6056b8ad615aa2b4c5690480159e12b45670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa4 else 0x164a2c905918b2216422c345900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c2c5850b0916102c1c5830b0516082c0c5808b0015fe2bf857e8afc15f62be857c8af815ee2bd802d0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae5))) else (if page<47 then (if page<45 then 0x16c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a432dc5a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28164e0b5c59300f3 else (if page<46 then 0x17482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b95172800985c98b9217222e3c5c68b8c17162e285c48b87170c2e145c20b8317022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6633522d945b20b63 else 0x17c61de05f08be002e42f7c5ee8bdc17b406545ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac00ca2eac5d50ba917502e9c5d30ba5)) else (if page<49 then (if page<48 then 0x184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180408186008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd81a98bf517e82fcc5f88bf017de2fb85f68bec17d62fa85f48be817ce014c1630be5 else 0x18c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36030e30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c23) else (if page<50 then 0x194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d231a06338c6618ca31906318c62 else 0x19d833ac6748ce819ce33986710ce119c0337c66f0cdd19b6336866c8cd819ae335866a8cd4029a33446680ccf199a33306658cc91990331c6628cc4198633086608cc0197c32f4cd30cbc197632e865c8cb8196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d17bc347068d8d1a1a320d1868c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0a34106810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced else (if page<53 then 0x1ada35b06b58d6a1ad235a06b38d661aca35906b18d621ac235806af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d51065c35406a78d4e1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d else 0x1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e)) else (if page<55 then 0x1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae else (if page<56 then 0x1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee else 0x1cd23b087340e671ccc03b40810e651cc8398c7310e611cc004b072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a15a039247240e471c8c39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e))) else (if page<60 then (if page<58 then 0x1d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e8807e03a1c74319a51d0a3a107418e821d023a0073f8be417cc1e9473f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d335639b07358e6a else (if page<59 then 0x1dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d8801587608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea4 else 0x1e4a3c907918f221e423c8078f8f1e1e3a02bc78e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee6)) else (if page<61 then 0x1ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47938f26 else (if page<62 then 0x1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f003df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f68 else 0x1fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc197e3f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f5800707d58faa)))) else (if page<69 then (if page<66 then (if page<64 then 0x204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe8 else (if page<65 then 0x20cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4117902c205640a88149028 else 0x214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a08dc846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a48341067)) else (if page<67 then 0x21c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217666bc85d10b9217042d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e03e40a510a6 else (if page<68 then 0x224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e4 else 0x22c645888b0916022be45788ae915c22b645688ac915822ae45588aa915402e8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124))) else (if page<72 then (if page<70 then 0x234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b29164 else (if page<71 then 0x23c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4 else 0x244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e4)) else (if page<74 then (if page<73 then 0x24c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224 else 0x25464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce49989329264) else (if page<75 then 0x25c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a4 else 0x26444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c012a25ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e4))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x26c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c949921323 else (if page<78 then 0x27444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b21363 else 0x27c44f849f013df27bc4f749ee13db27b44f609eb93d627aa4f50c2913d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a3)) else (if page<80 then 0x28445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e3 else (if page<81 then 0x19d45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a121423 else 0x29425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a319462))) else (if page<85 then (if page<83 then 0x29c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f01dc297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a2 else (if page<84 then 0x2a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a8095000bd453fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e1 else 0x2ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a909520)) else (if page<87 then (if page<86 then 0x2b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab11561 else 0x2bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b86080cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a1) else (if page<88 then 0x2c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e0 else 0x2cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b109620)))) else (if page<95 then (if page<92 then (if page<90 then 0x2d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3296642cc65988b309660 else (if page<91 then 0x2dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a1 else 0x2e3e5c78b8e971c2e365c68b8c8be22e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e1)) else (if page<93 then 0x2ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b909720 else (if page<94 then 0x2f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb09760 else 0x2fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd497a82f4e5e98bd297a42f465e88bd097a0))) else (if page<98 then (if page<96 then 0x3040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e1 else (if page<97 then 0x30c66188c30986030be6178c2e985c30b66168c2c985830ae6154c2a185330a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc111821 else 0x3148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc43188431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c329864)) else (if page<100 then (if page<99 then 0x31c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a5 else 0x3248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e5) else (if page<101 then 0x32c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc931925 else 0x3348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb31965))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank69971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6528) : wantedMask i=outRhs i := by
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
  · by_cases hh76 : i<4864
    · by_cases hh63 : i<4032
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
      · by_cases hh69 : i<4416
        · by_cases hh66 : i<4224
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
        · by_cases hh72 : i<4608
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
          · by_cases hh74 : i<4736
            · by_cases hh73 : i<4672
              · have h := outPg4608 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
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
    · by_cases hh89 : i<5696
      · by_cases hh82 : i<5248
        · by_cases hh79 : i<5056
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
        · by_cases hh85 : i<5440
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
          · by_cases hh87 : i<5568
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
              · have h := outPg5632 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
      · by_cases hh95 : i<6080
        · by_cases hh92 : i<5888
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
        · by_cases hh98 : i<6272
          · by_cases hh96 : i<6144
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
          · by_cases hh100 : i<6400
            · by_cases hh99 : i<6336
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases hh101 : i<6464
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6565, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank69380) j)) : ∀ i<6528, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
