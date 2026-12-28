import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c0602019d3291281807050c101e290a032f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040432de0266670205030708080a0401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0302019c2f8502bb01d30d0907020d0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070203b50818081a020309080301b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c0309050137a401020402040300,560) else (if page<2 then (0x110e050c140b0d070231880180043d3b080c070230a40482020601b433fb01b629120e150808021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e070331b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702028d432eac02eb064238080f111f0b03019c31e128561107020f0821071103050e00,553) else (0x20401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b0403019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c044557290708022d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b03030402ae0201e01a020109030c09012c5b34ce09080e1a090e0907090b0d0102e9019d2eea03e80b2401020f020408041b0e0301c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c031107050800,515))) else (if page<4 then (0x2e9019d3291281807214708022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050330a103a328070731060334e24f01190f083007025b01f72f8502b301801f192808032f8502b301804020050330a103a32818270927070201b532eb0f01111f192f190821260c023192743b1819050303db31ff0c0401ac11060301882c2e5901f92ef22b6c2108543b070a161a050219070809081f070a1a035b019d31f61b4005065b019d31f0211f08192721081f0b0236e605300f040336eb2b11031c050233fb300801c7040301af0848030333d60820018804045a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d807380504019d31f167192611060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040434b11006610910062a080401c03008030401c1300707040336f22d0b041805022d02a531860183043420070404892ef202b0030a12090830401f0b04018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106190504019c2f8503a340180f111008036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c01602080709090301b45b5a019e2f855b01f001020b01091f19087808080f1302318a0180610304318a7b085e180e0c050800,633) else (if page<5 then (0x36ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080336de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f1801060602028f31a257202818091723050a0204872f8503ea0c38050336f60c14240403028e34e80722180304070231a2572028213a0203080237820c2c0202140601319e5b200907300643080202a5328804082f2029070232c63601080f1a1015130f1128280d022f9002f8041f14240f1a080235af3c4007070a080601181109030c0e0231865b2011353b060331884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090233a01c0464210341070201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b320600187070201b732f450366105023193681840570c050700,615) else (0x19d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a0231e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f0503328a260e0c17110709080230b724740c1c251a0a0708081b0c0133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200803038c044106090c060234d43209140403038c0441060e07060236da250335040303ad0403082d0503601f0908030c21070301c708111c04033191247428251a0a070808030b0201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f07022d32980401dd01ab090c0709031b020f0e0e0236de241a03140916070101c0201c0304039538040612030315080101e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030330a302f043030830a103a310082810200f080301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a0714050c00,567)))) else (if page<9 then (if page<7 then (0x31b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b7280818040232c668301711281707022f8502b301801f211b140702029059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e020401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f1017930050301da071f0304030702021b050401d6030710080719070332c7600187030432fd2858030601e430e002e64048090827080433df01f8020501c01f020501885b34ed0208070811080301862d30eb01b701851804033c200809300d0430fc019008292f050402850804032d050403860d0102190607110804048631d97b0507370208080302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d018702d231a01426350a17300f09180f092310012c5d2d34a57c07111b1511220b012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa08190406050336d7030413020a02170a050e0b0236974304110c0601141109031f0c010290028d432eac02d8132040280b0c210c022d01f931866f1c042c251c1b050b00,619) else (if page<8 then (0x2d32b301f00f031e203711240a0236e3080403040333d9770d060121060203a4180403113f060133d23037030331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a013297039308091b0c0603019d31a90180401f05042f853f02fc2f1808070702025b2c01b4019d309101c03f0908100522180702180635130130a302a367190708310703019d2f8602a34d33182830080230a102b31818271107114020330b0131b87a060859050201f92f8503b337040303db31d45b09082f2a07020230fc01d3780e010908130c09081020071f100401892c5b32cf01f8030418070904339f1c144c0719060221090233ce06084f0403019e3190245b190708193f090333ce010631b87a0640170a060231b86f0b0e1f3109070235aa110c04031d013208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010805055b33ca30025307010918200a0235a307020501091b1d08022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070201b733f308091b0c070a080231f320700804024331d9021c1f061a0a080301b401b733b50f2f070a270505072b0c0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050103ad30ce3017100801a0070201b5019d2f8603b3271632070231b8018008382f24050700,674) else (0x2d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c67050332d470103709050231d901ef02070601090810031d5602530e0102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050202ba33bd145324050234a21030480216060436da180409035006012e2d30fc02db583e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336da0421030436e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060236da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440050400,533))) else (if page<10 then (0x1e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c070201e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c3050600,513) else (if page<11 then (0x32c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06015b019d2f8603a32f3f29070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201e330fd02ea6711103f070331a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c0211707040301c01722030401c0201801060f0208080002a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180810070400,564) else (0x33ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c001300e0403634f2907050906035b34ab0801c0040401a70e231104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df586805032f8502b31801211d11100f0a0e213f0d0230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060210019f070a040a061d0e050b0b0201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e0011701020411070101b22c040e050e060201c0201807040301e0180304030e060131bc03ee11030701ee0280070a2c040f070432f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f1807050c080700,598))))) else (if page<18 then (if page<15 then (if page<13 then (0x5f01031030020220200202380810030140020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060201b5338e301008120d111018170b02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b0333ae29773818051c080800,475) else (if page<14 then (0x1f90109019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a7081106032d04b32ed20701a4019f19070a100502120707070131060a140336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a0801019501f0010d01091b130a1f0a0234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f070218080302eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408474006012d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a0107019710090a00,545) else (0x48631d908420234060c2513220b0136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d01060398300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a0710060404182504060e0403080301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b020032dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e78260a0600,506))) else (if page<16 then (0x18070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c0109070201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380c0800,422) else (if page<17 then (0x33bd0968180402107040102f060310080201c0300f030301c0350a09040201c03f030204180601019d2fa001f16808070910100712073f07020f0217120134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070133a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0504380e0800,440) else (0x2e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18040302060202040408030101bd12111f040332ac22019e251a0a07100109050b0101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d901091f1917070330a302cb0e0130181007032f8502d901210719100712090230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040202ea202011040303ad020c1f6105015b028d2eef02cb01020b0207080702080719171227120202ea09081a0610090609021511500d01019d2f8602da405605022eef02ea404604022eef03aa083e4b050101b50130a202cc020b011005082b180a151218100201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e18100500,589)))) else (if page<21 then (if page<19 then (0x32c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906025b59019e2f85028b0a0e29020b0908070218180f120608191f1117024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b0303040418030136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e090b0332bd61020c09085a061f0504380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f090202a32d2f8602cb060a0f03021c0f0810120e092f11035931f63850304007110e0217210c0202ff2d2eac02cf0c10601f07201a0b02019d319158101817080812073f090c0330a1028b01c03f07021807022d01f730b87a46201f1101082808180d0302e932ee3f03020401071713063f0a170e0230a302eb2018220d4907036e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c030907050220040c110400,586) else (if page<20 then (0x13038c0502160204122b0902328f201030061d02051e090231a76977201005025e04018d01f807112a02040f0503080d0201e32d34c7071148060301ef382801980721171110070a024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f301b820081949060231f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920110600,492) else (0x44002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136ee042a030123060136e4010534d4010503a10105039637020432fc7d0334040407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206022d2e32b141028d0a79030e360a030390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a09060301b401b5019d32d81110170703070705100d0132ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f08020711070903110c1b080202a4601f06031c1c070301bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c07162b05140800,483))) else (if page<23 then (if page<22 then (0x24002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030102e94330fb3c47100c050314210b0201ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a201060397010603920106038f1806011130060134a57e070301171d0a08022d328901e201803607180a1f01210b014331c7018040380606070201804d022f0404018040380601051c07014201b60711012906010e130a010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c027204016001010840150300,443) else (0x2eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a10190705022f8501b301c0170922057908012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e0301019d2eeb02f40109071808111f0a042eeb02f510180811120d0a0e610b0101b52eef02f21069050202d12f8602da21070811100206070a27480e0102ea20204604022eef03b30203039023020303ad02043d04022ef002ae1c460307100404070901260d03028f31c80109080817181012111506430e015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c30070133cd1051030202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d23040130a302cb0e310a0e0908070a510b0201b5019d2f8602ca400a0707090802050a0e02030c240e1e1401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0130a303a3170861100601019d31910180281f0851070230fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e040814015b32ef0d010908220e0711080907071806132912025b5b2d2d30a402ca010d12220e071108090707110d2a110107170131e120018503023288010431db047c030231df40037a02040601329f035d200402329f010631dc037a020103180700019d5a30f83e0227018107010180010103f06002012001020840170300,643)) else (if page<24 then (0x348818103060050334ab08701f2a050201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d24108071006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200202022f31970298271711380a0e421701060d0108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef039023030230a3018b01c03f0908100808022eef03ad02040180180600,541) else (0x1c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805010232cf01f807110e06025a33d77908100741070134af13018703022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e7671f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e2018040234b377221628050132be0e0377392706012ef003a33737210501329118020333ae0612030333b80e6f03024001020820190300,427)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x19d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03012e349a650a7207110d033d0a015b34ea04033b05010180601f0603083507011030020101ff041e1a04025b32cb0401fb0408090f0c0c260b0101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c0201e04024331dc020431df40020431bc207d02011b0600,434) else (if page<27 then (0x338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c71820111306011010020101cf102003150c06012020040301018061021c03063807022d2d01cb309372026c100f09012c1a0a1703100104ac01020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d0601308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050230a35b01f001020b01091820100f096a0e022ef002ca2047080a69021c0900,503) else (0x31d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c57382006042e01b633c90c7207110f180a0a0335aa08380180040534a30608783705060434a30e77111215030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e07022c5c2d31d7018a483840201f050c102007202907091301019e2f85028b018018283f090808080b01308501f601f1182711070504200a000180010135d81e384704031e0240030102043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f030320200203010180601f0909062907022d5b31bd7601ff21101030071011170a170f02019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a781e0800,555))) else (if page<29 then (0x19d2f8602db30053b072117210a010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f050202eb308502e73f1107101101073f090c02432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f07021808012d35ab021c600718090803160b0234eb3f080801b0050334881b023c7f0503018041023c04035b5a5b32ef0c0109081f1137180702170a1002018040013e050517070135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050235af3c473804032d31bc03a7470805042d34e347030530060301cc2ed71a01f168182720090f200b0301b534a53c47040601ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060333ae3a0607111020070335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b3f070435af3c4f300404338a02b0042c02085620080402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a606045030810200800,610) else (if page<30 then (0x2eef03bb020432880c0204328c010561082f03031731a240181111260703200103019d2f86028b4f403818202009010701090e02170181070202b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180021e0301018001034004020202021c0301018a01020180010340100202020e0202040c020208081003011338107004023384084709084719070801019d2e2ef201f15f090f0920071946020f020621110002e9019d329118101860070130a402ca1f204805022e01b6019c2f8502a3182016191018120e590e0132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f4011072008025a025930a402ca201f190f120707110f0e025b5c30fd1a02b0020c121f053c0b065b5c30fd02ca0e121f03020c0710120d075c30fd02ca0e121f28080a0707110d0d035c2d01b530a201d2780f111f190f120707110706023913015a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f090137090102bd30a202ca200817190f080a0707180605023411010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d090101b543319742021c300708020180601f0a080629070132ac018047083021200700,654) else (0x180010102d0182a0678050132b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c01827180504270414180967060101f72f8502da091f190710120902270414180a66060132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b10104102802022f8602ca204712050331f0054a0a040340031518030726070203c40103254002010404380301020e0202040c0202080830030131d702f21e7a040230a302da40086805022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a08480403328804372020210600,420)))) else (if page<34 then (if page<32 then (0x40010210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f050230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106039e0106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c0102380802020404250300028e31d901f00f21203c0c02220a0236da0c09030434e04d0190030536e3010603a40106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060202cd3e050330050401b70a260a0e050231c2027701051c1d11080334ec3707073b050401af12020501b70a300707050235aa1237030434c90f053408010605080102e9019d2eea048e041407020f02030b0101c0300807030224070001c03f0307040302ca430607018f210600,442) else (if page<33 then (0x33c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c060132fc300f38090f3907012eac038a105633050101b55b5b30a102e3081f2911070721300d015a33a026182f1029070101cb30a901c0032e303f07022d5901f731e9070702212f010a0c04250e0201f0080721040201f00f02050609020501f80703021c20060132fa310a130704580702019c2f8502db300f38191f19090132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa107613040133b20971030337092051040302b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b4010240010308040c0301041ad00202041acf08270400,482) else (0x33fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050201b401b430a302cb261a2712090203080908201010022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e070707014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f280c00,464))) else (if page<36 then (if page<35 then (0x33f6010334dd7a020334b301045d34b1020433d70104037710030231d908780f040234b3010401e333d5027e040335aa070903022d35b0020334d8010333fe010331d9018702030134a93057040308010335b1010434a901860108040201e334ce090740050110010308023e030110010308043c030132ee103060040202eb30a202ca20430412071f090232ac0180471838050133e76710093705012ef003bb0a0d1e050202eb32ec204712071f0632090133ef0711030433cf08701008070731080134af020c6407070218080235a307070c0e05022f32cf01857307110709080233d770070916022f07012d35b8020301e334de020334860103358c010433d70187020335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee08300402308803ee081020050234b377211718050135a301020c082b02130801319c435f0302400102081002015c2d33f82810304807035c2d33f82b02047807420902018d01f90608090e2307022d33a901f80721050301f807120f21050235a307071a170a060202010234af027007091820010e090101803d1229070509290800,444) else (0x338a01044532c70878082e060031bc3e02019204010180010131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b0401019d31e530020a070c0c0a4d040a0c0131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235b2721d030235d3010334d01040290400,406)) else (if page<37 then (0x1b01db762b4f0f030621090231ff01f00f0918030617080101811e213f0402019d2f86028b651b40071820090234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e090201e0019d30e101f00106080918160a0231fc01f00f09180102130a09012f86028a019f08191f290702019d31915807061209170b02010212072028100232f37c0708091818070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607020180403f03020408070131f32071030232840f280742050235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c070809181801070c0102d32f8527036b01b50b06160d0c0a0717120e0701112a06301600018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe01091820050131d76b3f030232c2132c0c2e0500,539) else (0x34ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c6373007090501400808030134a220204838050301b532eb0f31192f110d1a0a06310c0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e1040115007012d592d32ab018f100849080401862d32ab018f0407339f1d1040110f09070201f00f0302043806015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101862d31cd5e018f0a073f0a070f090c0301f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419300700,537))))) else (if page<44 then (if page<41 then (if page<39 then (0x3da010303d6010303d3010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b01018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f0402019d2f8602d901190f1908080712460c0230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b10310800,442) else (if page<40 then (0x1c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e10050331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e13080331a40201b00e021e110806021101510d01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe011110200501338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a02071127030205070722470a0b01712fb2019501f5030c0c105c040a01019d31914a1e1817090712073f050402360f00018001014201014001010a010101a50802014040020201c1370721210502780103380802020404330300,577) else (0x348821780e011906035c2d33a901807818060435a3010633ab01072d33a901f807110504019907070a040433ab01ff080910050334a57e07130e050333cd0183180904035c33c90c7904075c328701c00e121f0504081027100806030f0301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c140a0801400103083802024343173085019f1e410712460a033e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a080201fe01110d0a19060201fe0111170811060231d901ff211a0630071008091703070d0135aa1030481e1d0205080135901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c01370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c33506012160360700,534))) else (if page<42 then (0x40c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b3171030040332ac245b2008194907012f33c60e02304842070101b633c906067b0502060240030135ad020183030335aa1030030435aa202048040333c9020c6f08113107010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b0721060235a30711030301fb04080910050208105a0620050334ce10111f48190807022f33d473030418040508025b33cf0f2020292607035b32cf01f807110e06035b5b33c90c720718020502210b01080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d090132f95506570402338c42061f3805025b01870233c90185080927080232f3018308102005020233c9067806050401b632c9018006067201051c090301fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d06022d35a4060816050301ff0e0a0c040333ef01021f02011a07022d33a901ff0819170a370800,530) else (if page<43 then (0x18732cf01f80711070722080130a102b301800838050234a50a010869072107022d31f101b80187091926220707050b0301f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030434a240020535aa202048040435af7c020501e343328b01212007130f07070b045b2d2f2d319702bf093f28020a0535a30106110403339e3111710e050301f80705030401ff03020c040301ff060b030335af01830205018831bd1b02ce2c08381808090a0377060308040333ab01f8070a0710060234ae106519040301885a2d32cf780f092c040807220707120f0301f807050d0f050201ff030e030d0502038d0713020c05025c32fc01857304062d5b32b301ff0918203007090535a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07060534ca0611030433d7700709080e06030188018731cb018478030c092c040807220707150a110335aa404811070706035c33c6211f4811060533e76007070a08060220090131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421011f060101f807030e13050201f80711070c1d060132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af010238080180030140010308047c030102a3140d210707720701400103081070370400,557) else (0x31d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132c208022015050132ca02022013050103f02ed51b03cd0203080223120a0131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060202bd019d309101c03f09081005221128060d0102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f0331057040238080201040101019d31de7a3f01390600019d3191580709181708081207480c0131bf0450280a05022f32cf01970810311807033e0a0132c401800f10021f060235af7c07030e050201f80703020c050231d9780d030301f807060b30050133ef07031504035a34c90711070722380800,533)))) else (if page<47 then (if page<45 then (0x23e023f040001fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005013801012d2d2d2fdb019f1c301107580a0203ad2d3284241008500702404002023c040201018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc0311130419060101fc0303012c1106012eef028b018523183f0602019d31915f211f08200830090201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180253b0600,523) else (if page<46 then (0x1c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a10070402a630d60117021e11090502590b0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30911801c02e1109070331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e48080130f26401980303120c040f2010120c022f30a25d3004018c670704019e2f8502d901091f1917080a0a021f031d0a071111070802019d31d1180e200a07091801470b011f071909082a060232ee0e01291f1112460801019d2fd502023801c003041f021e020711263a100132a7102831040134a3013e0504010e2217090201ff030204083006012ed44302b34828202107012f8502cb101611090f0810120a030110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601019d31d00e02304821180801056502144005000180010102043c030103f001020404380301040c300301019d329b096c040230a103a2026604024040023f0400,605) else (0x34a7040182030301fb04031e040233ab01ff080217050235af010501b533a97c030534881d018303042f32cf01851367050435a406020435ab027e051110060234a77c07070e0c060201e32ed302cf190e09081f18110a0701e32ed302cf2709081f180809110e1806030f0233d7106719060217070101fb0411030301ff05030911160601318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201e32d01cb2f857d01dd111007380a071f090b0f0201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204080602019d2fd33e01c0010509131d090107700d010503042d3034018c0c0309030b11080908026e12013302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c04404081060400900,555))) else (if page<49 then (if page<48 then (0x35b205135f040203060a09372840070133d90f0810490502019d31915810180512100909073f0c015b34b60864023e060103105f04040202023c0301018901b530a102db572006022f8502d9020f310506019e2f8502da3110050602d9020f07200a0710080401b4019d2f861b02bf31170808090402d9020f072a050730a302da3110070907120e090234a30e6f030335b9011110202a0508080202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa03020330060103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a01800817040302bd019d2f8602d901091810100710120e0d03081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db2750050331d71b02c0074030060330a302da3127120e060301872d019e2f85028b0a0e181001020b11070218180f12060819160210670709091f060101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f060233e967110e040234d00105018732cf01ff11070719070134cc0c0c0c040235af7d0c120818060133d40104318a0180083804023384500828122e060202bc019d2f861b03101d10243c019e010908050b030d1007130e010e2117411b00,574) else (0x1e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020160200202700103101002027c0408030110100202100c020218080202080103040404030101d127020301e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030101e301f631d9183867060140200202021e0202041c0202101060030101b534a504770402028f33c90e030301e333cf086f040201895a33cf185f40410700,371)) else (if page<50 then (0x5b34e60204348e010433cf0197020434da3037070110060108020e03010804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07013384403703032f338c092807090f0a1509034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c04480d00,453) else (0x31107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d1030218038666030230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040232f50878030335b250300f040233cf06027e0905022d35b0020333fe010333cf010432f50187020334bd02730303368237020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e8070110490500,506))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x6301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e06013806032d33bd0e060119100f0a090201e0100e0146050301f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a4e0c0003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c04200301100103040818030135af7c0609101406011010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f41011620080210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c454c0900,466) else (if page<53 then (0x3a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030102040c03012001030208080301600103021e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e010504784e0800,348) else (0x1c01010801030210100301180741370a05011801021e020803010401011e0102180802020602020101f80106111001570700349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f806011110050133c62068041b020256080001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c025b319702c80711073110010e230b02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0402540d00,405))) else (if page<55 then (0x1e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a040233c701020b011108080719280127065a0f0001800101028f2eef02d33d23050201f82eac02d35a02043f0701300a0e03050a070709071206020a0e10080a2e060108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c91078040232ad3302ca10250b48070230a303b2200302019d2f8602cb0e0111050b0f09081018010e21100134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d430817220701060220570400,428) else (if page<56 then (0x31d702db10200641060201e131bd01e1020d0f09083027190b0130fc02d3186804023395016118040134c2010333e76d020234f0066703025a13130301319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135b20612383f050213382f10040235ca6707010809060101e130ed5046019a100f0702080a0731995046019a1f0702010304161a052211081001045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e080001800101040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c0901020220030132c443280201fa0f30180907120e1e0d011801012eac03a3102716050135af7c0f0c0a050131b41c2047080a260608015b028d2eef02da210719100f0a27050c011c01021e02045b0400,512) else (0x31e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005030199030b11070204041609040196019a0e1104050b07050196019a0e110705080196019b0d110502020803090546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c801103004025b31e701e0031c070406080401e0031c0c053006030c10090b2d07390701338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a011f0302043807030e2809015b33c7180a0202030a04200a033818020301020b0a07090807120707220c020711070c050711181909021f0908010e0a18180802019c020b0a0707112008042f8502db16110818060433df08060a0719071008035b33ca2304120c180704020b111107121707080301080f110f02180502120a025b319702bf1704055b319702c80e1138060301a001901f090f19100f0803011e0a073705045b01f731de0110212707045b33c7031c07020807191007080a0d0201b430bf02bf170a0741070302b00e010907090f070502b00e0a07090807291809030b3d4801980e11070a161a0502110d031f05020307160608011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0101b630a102db30064119600800,652)))) else (if page<60 then (if page<58 then (0x3a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030104892efe0702dc04241226080101b534a5047720050102021c030101cd2ed803b21f040235ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a07100a0232ef0102150e020807200940600c00,434) else (if page<59 then (0x33cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa01040394070108040102bc019d32a92f090706011004020202020469040002e979020102e92059030131e01018080b06110e0a0e0a0201b730a202ca201f190f120707110b0130a201d17920380f120707070a680c0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd0180030135a406021304012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a60c02640400,403) else (0x358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f080135b1010433ce104003025d34b8202004025c31d701f00e061c200739090135ba602003010216111907090712080201e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d80810030507410804019d2fb42134043404018c0303080203110804070f0a070d06050901151a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd0203019c31d908285f050135b208480302019d31d93003032e01e033ac03040328203f040133d702770302019d31de4b2f040201892d34821801310f2010090135b2082850040235b23020300f050108020e03010804020202020c030131d908483609050101e333cf018708690500,449))) else (if page<61 then (0x1b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b00018001010206027704000180010104020603010404020108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060132ad18039a4b08050202060202040408710400,444) else (if page<62 then (0x1800181020031d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b080202d32f8502cb030b0121031d100f090c0432ad3301ab0801b806020c0c1007080809080109027c13000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a06000180010101e133ad0f04085c06014f01012f8502d9010907093f07035830a302da030530a302d80231271206021d040c28043404019208010908040804040c060a140b09010e18011c03c9020232e1038b3e030232e102ca0e0109180f0908101f080c0102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180780400,524) else (0x18d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050704019d2fa002d70a0f070a1002030a0b0310018d01c00102040f0a07130a04029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c09182007022eef02cb0e01210304192a09012eef039d0226040130a302ce1c2018050202bc32ee01020c21161108022eef02da40080402338627040607070602010202350b0423070101c0300807040201c0010538060121040102cb26190908101a07012eef02cb030b0110180f2109022eef02d91a0f20090707023f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0702013a07071005032eef02d91a2f0907080b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e010080703050101b532fc0137040632fc0a2e0208072107020e012120071a070201860900,533))))) else (if page<69 then (if page<66 then (if page<64 then (0x550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f030801e10e0109100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7280f020807070301f10703042105020804030d090204251c090203da2f8502d901082019101809020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401b70a020501c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b707231706042f8502e31028070907070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d100f090101870a00,525) else (if page<65 then (0x1a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f060332fa29080a0e100807032f8502d9220315080a060806200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e70207090204410101870a00,455) else (0x18d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f190405019d30a901ab0c09072707060a072003040a07090f090201c31a020501bd0a160a18050301af1120070a050331df1018080b0608090803019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d90820030512090804031906050708090729050609100f110810060402e12002060c011d040708070a0709070b0302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050332fb11060a16110e070402b423020b131a060501830201be140c030e090502080a01870d00,506))) else (if page<67 then (0x180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504041b1b680401d317020c08040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060231d802cb0e010907061208055538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b0419100f0a01870a00,523) else (if page<68 then (0xe10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804052d34b10a0e111906051001db0d03050a0e111108050502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c0330507040201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a05021209013001022020020210010238081001870400,399) else (0x20010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e04032f8502cb0e0a0711060402be0117030502be0a0e0a040431a701e00e020807060301e00712030402a7150a08060503110c0708043006022f852602b32908280602029e1e0a0e121e06022f8502d90a18071b021308022f8502d90109073806031a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a070509060301b5019d2f8502cb1f0711090f080a032d32fb01c03804042f8502d9011031050402c9070829040432a101df02052f8502e3071819050431d802cb0e1804072f8602cb0e011711081108042f8602cb180e19070a070401c031020502d92102050730120707101201870800,504)))) else (if page<72 then (if page<70 then (0x1c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d080707032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c1103045401a803180407030c0c0920040604019d2fa1018801a80e01211602080a03070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070133d038020334aa0731030307020f1907192101870800,501) else (if page<71 then (0x1d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b0102807090711080102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e0702018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f03020401880a00,572) else (0x1bb0c020501c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f1003050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e0703061801880900,454))) else (if page<74 then (if page<73 then (0x30cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f1c0311018c0a00,418) else (0x1bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b37040201ab01c0051b1f11060101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c018e0700,447)) else (if page<75 then (0x1ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d32970908040233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c017180907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130501910900,451) else (0x2ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f0302031040070120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd40020220200202018731fa020330a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c01910400,400)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090201b70c1d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1180403113001940700,413) else (if page<78 then (0x4001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e0180711040202bf020407030e060201e01f020501f80703020c30060101d7101811072906015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b51808030120010302040401970400,468) else (0x1fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b33e6020402ab11070140050120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b53393020402be010502af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212201990900,392))) else (if page<80 then (0x1fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a520402019b0700,431) else (if page<81 then (0x1e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838019d0400,468) else (0x5001010801020440020101fc03111037050102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c030120080202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c030140100202020e0202040c1001a10400,368)))) else (if page<85 then (if page<83 then (0x2e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f04190802028918070514050201e130be02e8030401cf290204030c1804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01a50200,425) else (if page<84 then (0x34b1010402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e060134e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e040030230100202019d31e0020402bb010402ac370203019d3290020402e3070908040131f302b1020b0121200701a90900,414) else (0x6f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308084001a90400,399))) else (if page<87 then (if page<86 then (0x32b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f09031605035b32b101f00f091801021d09017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e01ae0900,494) else (0x1ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b050301fe010e0a0905030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b3020730ce01f1020c040402aa020b0109182001b00800,432)) else (if page<88 then (0x2501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e270a01b70700,497) else (0x2200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b90200,473))))) else (if page<95 then (if page<92 then (if page<90 then (0x420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e010080704012002060301100c020218010308080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff030608102001c0070002043c030102080202040438030102100202040c020208083001bf0400,370) else (if page<91 then (0xc0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c60800100102082001c50300,334) else (0x2b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c03030110100201cb0400,374))) else (if page<93 then (0x31a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b618040201d40500,341) else (if page<94 then (0x34aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c02020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc0900,330) else (0x1f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce020308080801e90400,302)))) else (if page<98 then (if page<96 then (0x1ca010101c6010101c1010101be02c7020001d0010101c402c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101e2010101d9010101d6010101d1010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f702990200,282) else (if page<97 then (0x1970101019302f10200019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001ad010101a9010101a602df020001bb010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d102c70200,284) else (0x1940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b02f10200,282))) else (if page<100 then (if page<99 then (0x6801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b0200019803990200,244) else (0x2e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b03c50200,220)) else (if page<101 then (0x2d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013503ef0200,245) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef0200,116)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6490 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6490, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3039,0x34dc24b07883001600a904c821c0f2041,61,0x557138c28b4538072c14163da085e858319b446903a913130dc01a5c21a01721a0233206cc04652dbe49c03a884942d384b58b4d0d3530625fe4bf897d017be6564ca88bf40f7e2fc8c9f993917ec625cc3f98a31fce4de09bd14e7326664d86d90d92001840607a80f4d159839d45ef0bd4⟩,
⟨3058,0x6c8c1e40e904001e40e0038,7,0x2b087708ed01ea06144cac9951⟩,
⟨3060,0x34dd9d012583c41800b004c821c0f2041,34,0xb518f7c2236284036e86860df01c4c38f07230d48134822e8bf22ff26564ca88d970f0664b4b9f161d1ba664c87a80db21b243c247a70f4d15982f785ea0bdf⟩,
⟨3062,0x6b1f37424b07903c41d20e0058026410e08003c8164082029,14,0x2328dc9089c37486cd00e217e45ad0b51000c20303d407848acc⟩,
⟨3062,0x69b84960f106803001600a004c821c0f2041,27,0x1dfc343905026d044687848acc17ec216473a8f4e326c24f05ef06a4131c3d346d90d921ea05fe4cac8be517e82f7c7a90bd4⟩,
⟨2446,0x34dc24b07883001600a004c821c0f2041,32,0x18a33202328d980e341d443bf92d62d3434d45fb098e1ea064d86d90d9200183d345660bde10b264fcc9c97b62ff260c4cac8be517e82f7c5ea0f52⟩,
⟨2446,0x1a6e12583c41800b004c821c0f2041,27,0x1ff8469834b11e0111438f06570e7a166c3df898e2ff25f9c0c4195910b22f945fa0bdf1ea40e3831e863300182b305ef0bd4⟩,
⟨1827,0x1a6ece8092c1e20c004c821c0f2041,30,0x7be16a30dba446c50806860e3c1c8c37c06a42ff21c4ccac99511b2e1e0cb9f0dd332643d406d90d921e123d387a68acc17bc2f504d8898e⟩,
⟨3039,0x1a6e12583c41800a904c821c0f2041,17,0x19592ff265445fe0d97257053146e814e71ea036c86c90f4e17bc2f504c70723⟩,
⟨1827,0xd37092c1e20c004c821c0f2041,29,0x34b0ffc119446992ca11e01c4438d071e0e0819803bc97f92fce0620cac885917ca2f7c39189b1131c2f785ea0acc1ea40e3831e800c⟩,
⟨1913,0xd9182000fa079034013406e005,5,0x222142e6564ca88a19⟩,
⟨2446,0x1af4d63e7404fc24b10e866023c0d806603241520a104c821c0fe07d02780dc040011,20,0x276a49649898261234845d489d10bd1ae656b02490f7927684060007800c2c3a5cf89bd1881⟩,
⟨3028,0xd91ebd358fa3ece8092c4602240cc03fc1e40f106482e01600a104c821c0b204f0188080038011,26,0x483924412142d1cbb483f2271035ccb8110be218240cc8d213be2626102434c0686276836c880c19322e7c5f54cac9951⟩,
⟨2446,0x1b23d7a6b1f47d9d013f092c1e40f106603241600a9050826410e07d02c813c09a031,29,0x39d0d581a9c0880bd41ef826383da98a10112003022e97d02faa6564ca889d83102627c7f393781b645cf87f1137a29ce587480c13b4⟩,
⟨1170,0x6b1f47d9d012583c81e20c906002c01520a104c824010e06002c813c09a031,59,0x23a0902931d244423b4bb7946e2348475c1e3100b217c45d46af0c231ae634d82490f681eec2638c9d07b51b6a374cc6018c81a6a5a68c5096df2d383854c3498a0312e628c044800c08ba5f54c08995932a2397c88489d83102627c7f393781b645cf87f1137a29ce587480c13b4⟩,
⟨1170,0x358fa6e12583c81e20c906002c015209904381800b2040,48,0x1ab44c580b391a40d4642f046d06c30d0c102805e009709245f40bdb19591a023320ca8969c2d3434d46da8e5f1cc011745ac07b51fc438548848b6e26f4539c9da0db2001840605ce193f173e374cb0e973e326064c4c990b9b⟩,
⟨1973,0x3755ac7ce8092c1e40f104c821c0f2059,9,0xf4f2d703668ca399511ea036c8ca30dd3⟩,
⟨289,0x34dc12807903c41d20da06002c013608803c8100030005,2,0x908ed0⟩,
⟨1170,0x1a6e12583c41800b004c821c0f2060,24,0x35e22945ac0f4f0242216824913b40c6636c800610181ea05cf8c9d0b9c2fce65643da8b9b0e463d347a70d92⟩,
⟨1170,0xd37092c1e20c004c821c0f2060,18,0x7a788a51da006bc969082d092436c80060b9c2fce65643da8b9b0e463d347a70d92⟩,
⟨2446,0x33a024b0cc058023c0d805c026411008003f81840a004f02680dc040011,12,0xb06469023793130dae1a6034306ab0ea43430c990e75⟩,
⟨2446,0x3757b23d6469b84960f207883a01b00c906002c015209904382000c2040,44,0xdc01a183a900b919b43da04c709d81a025b7c664189731025a70b4d0d353146627c88d8fe81fc44de05b7137a2768003080c0b9c327e2e7cb0e973e326064c4c9917d02faa60c4cac8e7508ba1eb85ac0b9b⟩,
⟨289,0xd37092c1e20c0058026410e079,61,0x1037120e098485e87f2318656b050811da22e832b06808d04101e138c6640f140696123c06280d603102228269085a131c1eb822e8b5802423d481c713b40c6636c880c0f50001e00305ce993f173e5874b9f193a17385ed8bf399590f6a3d3473a8da11b30365c2490d921e9c374c5cd8723⟩,
⟨289,0x69b84960f1060026410e079,59,0x497c4838261217a1fc8c6195ac142047688ba0cac1a0234102718cc81e28203c24780c5116c0d2c5f904650f5c06bc0c4088a25a420b45c609b10242365c6cc0da11cea1248bf397b632b21ed4c988dd3326464fc5ce0b9b173e1c8c7a68f4e1e120e386d90d9220303d40007800c⟩,
⟨1170,0x6ea84960f307802640f2041,6,0xc9f994317f0651cbcc979c⟩,
⟨1827,0x6b1b3a024b0a003c01b00c005802a413208703c81a00c0041,22,0x969905d1994119486f01ca09441efc4d587401df43800c9f99431ea04ed0006161d16145cf8c989932⟩,
⟨1856,0x4481e807c03cc1d20e106d02e81600a9050026c122087,4,0x25be4174bb89779⟩,
⟨1856,0x1a6ece8092c1e60e906002c015209904381e40c0041,40,0xd9a233834309e50d4c23c037c071c0e3c128826584650e8063e47e490de26e42f9c9d20ef60e464de87a913b41b64364880c0f502c3a2c28b9f192d326264c8bcd97f932b212480908ed0⟩,
⟨2446,0x6b1b3a024b11883cc1e00c0054026410e07903401800b2041,31,0x3328820811f03942f9c232846903103be83f4010112e8216c700193f32863d489da06331b6400306e9961d16145cf8c9899321e305f9ccac8492⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1856,0xd3767404960f3074830016009904381e40c0041,33,0x6e901c6128822c95ac21de4dc84d48be727483bd84c71876310063e4a5407401da03d486c9000c20303d4056617712ef25e4cbcd97e72ff265642490121⟩,
⟨1827,0x33a024b07983c01d00d806002c015209904381e40c0041,9,0x72317a44e908830f501e305fe4cac8492⟩,
⟨2520,0x6b1b3a024b07803a01b00c005802a013208703c81c80c0041,23,0x4dacc3992d3210433280e5046508d222f477d010112e8216c700193f32863d487a8000c2c3a2c28c989932⟩,
⟨2904,0xf307403841b40d806482e81600a004d8264122087,5,0xfb823be4b5482a9018⟩,
⟨1827,0x69bb3a024b079830016009904381e40c0041,30,0x37480e3094411945ac137213522f9c9d20ef613b01c8c3a00f50276836c86c9000c15985874b9f193132643c60bcd97e72ff265642490121⟩,
⟨1827,0x34dd9d012583cc1800b004c821c0f2041,9,0xdbb1df4369073407231b2404846e9973e⟩,
⟨1856,0xce8092c1e40f007482c015209904381e40c0041,4,0x17b253a85fb8f50⟩,
⟨241,0x358d9d012583c01800b0054026410e07903401800b2041,40,0x250c4ed4c44188130e461c4823908208ca11a408f87e8199403c456118512fce07285f3995903103be8ca8897410b63800c9f99431ea04ed03198db200182b306e9961d16145cf8c989932⟩,
⟨2520,0x19d012583c81d20e106c03241800b004c824410e060,43,0x54209231217281847fcc4418b02e925dd034c187530e461c47260e4b2eb81a78815167d2cfe5c0836190c12066475487990ed1fa046ac9b518c530fa3edc7e10fb825aa41549da101832645874b9f1372⟩,
⟨2926,0x34dc17008802a010007103401340740300140080022005,5,0x8f51024256006304e2⟩,
⟨233,0x6d3b645af4d4de68846014107903841b40d806803341740a004d826410e08003c81c40d006002080e8060011,19,0x59bc8ea9702218643cc8d580e93190003080c0f502ff25fccbe597f4309a5fd4c2097f6⟩,
⟨233,0x6d3b645af4d63ea6f34414107903841b40d806803341740a004d826410e08003c81c40d006002080e8060011,15,0x63108ea93052cde5c0c861931c21e646ac9b70fc9310003a480c0f50⟩,
⟨233,0xdd56c8b58fa6ece8092c1e40e1068030015009904381e40d006002080c0050011,31,0x33200748b6e2f666104bfb06e92768003056619322c3a2c289b904a2329236ec6e9973e327e2f5c7a80db21b243be4ca30c0102423d48caa9947⟩,
⟨3028,0xce8092c18009004001e40e204101800a4014005,21,0x3770d9a23c0343071e0e38010cbfa97b42f545f8cbf297e1065a038c5660b0a09441194c989932⟩,
⟨233,0x1baad916b1f4dd9d012583c81c20c0054026412008703c81a00c0041,28,0x30822594bfb00e90dd22f50caa8c01328e3be47a9038e00182b30ca3097116141288232993132646524c9f8bd71ea004846d90d92⟩,
⟨1210,0xd916b1f4dd9d012583c81d20e106002a013209004381e40c0041,24,0x9742fc437480df2ff25fc4bf3872632b203a46d90d9200180484566173e1da065184b88b0a09441194c989932⟩,
⟨3039,0xd3767404960e9070830016009904381e40c0041,26,0x3748bd42ff22f9ccac8efa32a212e8251046512e227607a8038e1b6400305660b0a326264c807887400e463b400908d92⟩,
⟨3060,0x6bd358fa6ece806602f0136054028013208703c81c40d005902080a004201b,17,0x9c80aae35e05d8864f1ae62088361858321e643b47e811ab1b6440607a80acc⟩,
⟨3060,0xdbf6c8f5e9ac8d63e9bb3a024b0bc05c026c0b0054026410e08003c81c40d004101800a0042010,28,0x1d1834384a509611a02332069a908420c03ee0c3a187d30fc2fd0c9f885b0c7a4ed06c910181ea05874b9f195608d21194c989932⟩,
⟨3062,0x6bd358f9d00cc05e02800d8060028013208704001e40e206802080c004201b,11,0x2c984968bb10c9e35cc36190f31fa040607a80acc⟩,
⟨3064,0x1a6ece8092c1d20c0058026410e0790300104042010,59,0x21acad60a101d025b2040601d312c25b7c69a908420c03ee0c3a187d30fc2fd808f87c203102fd031e93b40c6636c80061018159858747300db517925cf86e98f101bf426a477d0bd91ea05f9cbf897f930886144cac93a517be651807887400e463b400908d9208d21194c989932⟩,
⟨3068,0xda86c8f4dd9d012585002500c005402000f20710340104040006,15,0x1ff8122880d0f8423c03f107240df01ba438f071c071c2b3058509a9⟩,
⟨1856,0x69bb3a024b074830016009904381e40c0041,26,0x5fc04a217f86558bfc97e71e20656477d0dfa17924e945ec8bdf328c03c43a00ed01ea03648007800c0242374cb9f0723⟩,
⟨3039,0x33a024b07903c01d00d806002c015209904381e40c0041,26,0x34306a608241c7838e00972ff25ed85f39959099634d477d195108d21efc8020bd91fa24de05fb863d001840607a8173e⟩,
⟨241,0x1ac6ce8092c1e00c005802a013208703c81800b2041,7,0x22f442d8e00327e03c4ca1961d⟩,
⟨3063,0x1b22d6383a01b40b0050026412208703c81800b4059,6,0x82812d51c2036687a80db2⟩,
⟨3064,0x33a024b07903a01a00c9058026410e010,8,0x1f84446880c173e08d21194c989932⟩,
⟨3060,0x69bb3a024b06002c013208703c8180082010,54,0x43595ac14203a04b64080c023e1f080c40bf417f8074c4b0995617a43c406fd0db51cc04b4c96a8d3517f06144c2217f92fe25f9c4d48be732b23be8ca88bf72dbe420c23284691ea018cc007800c1598374cb9f1931326403c45ef87400e4636c80908d92⟩,
⟨233,0xdd56c8b58fa6ece8092c1e40e106002a013209004381e40c0041,4,0x1d23b447a90121⟩,
⟨3027,0xd916c874dd9d0125850026c12808803f41e40e106002a013208704081e40c0041,10,0x5e98bf11efe5cf8c9f8bd71ea004846d90d92⟩,
⟨233,0x6c8b58fa6ece8092c1e40e106002a013208703c8180082011,20,0x1be22ec3748bd32ff25fc4bf397b60e4c6564074800c02422b30ca304f509441348c96961d⟩,
⟨3027,0x1b23d3767404960f006002a012007902080c0040005,9,0x6e92ff22f505f399591df465441c70acc⟩,
⟨241,0x34dd9d0125830016009904381e40c0041,18,0x748d9a17a6134825104f517e803c45ef87401b64364800601211ba65874c968723⟩,
⟨241,0x1a6ece8092c1800b004c821c0f2041,26,0x2348eea09261cc8bfc993f32b2650c77c8d411a861e0c7340d771abe2f7873a80f10e463d406c901211598374c585173e⟩,
⟨205,0x33a024b07983c01d20d806002c415209903c8180082005,35,0x334bac96a10d2c12f89b90a100d4c5e549d206f80e381c405f3994309443128c9f8465105c4a409bd08cd19303d405661931326426c478c17932ff265642490ed0⟩,
⟨205,0x19d012583cc1e00e906002c413208703c81800b2041,35,0x59d48ea921821864ed480f91ab21964b5494593a424ec631cc5e098e31526218c4018f831ea63e4a5400cd1da03d489da0db2001840607a8161d2e7c5c48bb89779⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1827,0x67404960f307803a01b00c005882a413208703c81800aa041,38,0xb6f8ca722302d140e918c80e3c2a388d90ebf17ce4dc877117952748650c251193f08ca20b894808cd1ea4003080c0f50159864c4c9909b11e305dc4bbc97932ff26144cac8492⟩,
⟨1856,0x1ac6ce8092c1e60f006002c413208703c81800b2041,39,0x5b7c6539001101c63206650a8e131c07285f387c2031022bc77d082e1c0064fcca1800c20302b30b0e8b0a13625e4cbf3985132b2124839180cd0b463c6064c0f500c6636286e98db2⟩,
⟨2446,0x49623007983a01c20da06c03241620a004c824410e04c,25,0x132d26f64f28ad6122730f6332c8bf91ab2dbe40e489f90c322304778c6418c027684060b8917212f2661cc9b592d5⟩,
⟨3039,0x37579d012588c43f81ec0cd03cc1e00e106483001780ac04c824411a07102080e0060021,18,0xb140f762a3c24bc91092180c9e4ed436187be0c7a4ed0b0e973e2f225e4cbfc9959⟩,
⟨1484,0x34dd9d012583cc1d00e1060026412208703c81c4098041,33,0x8ce11e01be038e0bdf123c5440913901f26d017304c7191e31f8620c9b592d51ea018cc6d90d9215982c28b9f192d136203c4bfc9959092404849b90be7⟩,
⟨205,0x34dd9d012583cc18009904381e40c0041,36,0x9442f4c23285cc03a42a3875f8be71dc45e549d207400e460334c2899590b461248bbc97711e303d4864c0f500c6636c86c9000c02422b306e99931326426c46c500f1⟩,
⟨237,0x6b1b3a024b07903c01d20c0058826410e079030016408200a,49,0x64f0d86164882410be22ea5c086b590410b46047c4078ac20fd011a46650bd40e2a6144bfc97e701da07285f39959031053a877d1951105c3800c9f9943193018f49da06331b64003080c0f501598374cb0e8b0a2e7c26c46c50ed0⟩,
⟨1484,0x6c8b58e0f206d02e81620a004d826412208703c81680b2056,19,0x5428927925f04c24720c3e987b21e642f88ba8d7325aa36ec6cd0db220303d40007800c⟩,
⟨1827,0xdbeeb1f4dc23007903841b40d806a03401800ba05882a014009904381e40ee028,21,0xa051044497c5388261316062a8b8e11c830f64ce087990be22ea5c087a910181ea0003c0060f26⟩,
⟨1827,0x6df75edac7d3703c81c20da06c03501800ba05882a014009b04c824410e07903b8130050021,14,0x66412182e2e4ed487987be203e6218c400723327e216c96a8f50⟩,
⟨1856,0x67404962300a003f41e40e406c03501a00c9063026410e08002080f8070030,10,0x2c91675217c4754b8118c8318018cc80c173e⟩,
⟨1827,0xd3767404960e9070830013208703c8180082010,68,0x23aa59d4c6198bb2dfa43cc82098800e80193c361904822ec3a7c7520e81101a047c40787c203101c8c96a863d203064b8ca80d6b17f8655878817e7252036c8bfc800f03a42a382d18c981ea018cc4d8800c15846144cac995115982f9c7680efa0b981194c98993208d203b41c700cd1b1403c4b9f161d1ba636489da0121⟩,
⟨1856,0x6d4364619907903a41b40d806a03401920c605d026c13209104381d00e2044,23,0x3dd874c81fe250c3a449da96752cfe41208ea91c800184060768195932a26204c3d9888317861f0c63187e⟩,
⟨1827,0x69bb3a024b074830013208703c8180082010,59,0x3a90a508eaa04c8258492b0d350e8061f885f117517ec35cc6da872317f82a386118d691ad665582d18f1015846144bfc97e717ce656477d19510b984a402328469193018f49da06331b6440607a8000f00182b306e9961d2e7c64c4c9909b11b143b4007680cd01e204846c9038e⟩,
⟨237,0x6c8b4dd9d012583a418009904381e40c0041,18,0x5ea935409744dc86cd13b41b64374cb0e973e01da033407881211b240e3827a8723⟩,
⟨237,0x34dd9d012583a418009904381e40c0041,12,0x17a653a807684a209ea1c8c7a8000c024226c407880cd⟩,
⟨233,0x3645a6ece8092c18009904381e40c0041,49,0x15aa2f444c90b5096f32b58442c7f9976b20086288c8500e9201a6200c3f187c30f6119487990be22ea35ac2e60d731a84650cc9f93721b762f5c5d10f5219304ed06d90d9220303d400908dd32c3a5cf8c9899321b1403c406680ed⟩,
⟨458,0xd91eb1b3a024b07903c01d00c0058826410e0790300164082010,34,0x88d104125a6332808f81ca15841f080c408b0105c64fcca18f50276818cc6d9000c1598374cb0e8b0a2e7c26c45f38efa2fce6144cac995108d21194c989932⟩,
⟨1210,0xce8092c1e40e8070836016209904381e40c0010,41,0x1673291a4e0cad416fd32145d24c6218c31c9655288d012212a20430c86093b5244e46ac86590f331e0407c9b4136e310c620088e136b22344b547a913b420303d40b0e973e08d21194c989932⟩,
⟨458,0x6c8f3a024b07903c01d00c0058826410e0790300164082010,37,0xeaa12c23a0469a8e9f2008467cc4010f322ea2a386b58eba1e2035cc6a08dfa1b6a12e80e5046508d236c880c0f501598374cb9f1931326426c46c50be71df46144cac9951⟩,
⟨205,0x1a6ece8092c18009904381e40c0041,30,0x46706cd13d01a185a386a611e01be038f071c17a6128827a81ca2ff22f9ccac8efa32a203a407680cd1b6436480060121161464b44d880f1⟩,
⟨205,0xd3767404960c004c821c0f2041,18,0x45308392ff264fccac99431df235046a18e681abe39d40668d8a01e2374c6c90121⟩,
⟨233,0x12583cc1e00e907083601600a004c824410e079,28,0x199656b067116df219e408484213cd30e6417486f14a823aa63e4c64104f20a0415496a8f52276840607a8173a2ee25de4bc91793⟩,
⟨237,0x3647a6ed20674734619e0bc05001ec0e106002a414009904381e40e206802c815c082030,14,0x517055b125a27285930d761af02ec42bf99361b642b30c9c0be7⟩,
⟨241,0x12586601c20d806482e0140099048021c0e2010,5,0x131308a646948659018⟩,
⟨458,0x6f5f647a6ece883d81b00c0054828013208703c81d00e20680220104078030,10,0x47b81fe11bc285849689ca00182b305f397f9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1827,0xd37092c1e60c005802a413209004381e4082010,59,0x4fc8a360f760d2e239c59106a611e00728c3e00f1199007485470c231ad23528076988f21bc4de87a819331b6436480060acc2f245e5cbca8be71d7e3d48bfc985132b2124823413a4130a3b88bbc9771328664fcc9c80cd1e300484c988dbc1ba45ce8c9d8aea2c382c242329936⟩,
⟨233,0x69b84960f3074830016009904381e4082010,37,0x76731f21f080c414a810b21c8c38d0b093262261423280e908d03d40c9b0db21b24003056613a417ce3afc77117792ee23c60ca1993f327203347a917e72ff265642490121⟩,
⟨237,0x6eaf4dda40ce887f033c0f3070830014009904381e40e205902b8104038011,31,0x5d642ad8f7213941a607bb0b2601da35d86bc0a91176215fc6d90acc2f245e545f38ebf328664fcc9c8f522ff26144265885901c60030bf39959⟩,
⟨1371,0x6eaf647ac8d3767fb3a21fc07d03d81e80e1060028013208703c81c80e206802c8154082011,26,0xb1415352dae3dd84738cc8164423c059401d203942a386118d691b642b30c9f993917ce6144265885901c60030bf39959⟩,
⟨237,0x3757af6d3769033a21fc0cf03cc1c20c0050026410e0790388164082011,25,0x71c09002c980768bb11a90156cc9d97121e305c84bc897922f265e5cbca8ebf328664fcc9c8f522ff26144cac84cb⟩,
⟨1982,0x69bb3a224b0a003001760900400104070030,7,0x1e2c388867b0cf264d831e93b4⟩,
⟨237,0xd37092c1e60c0058028013208703c8180082011,65,0xa3214203df025f17591c985b5cb4c8cc803de607cc0e8f760b4819b46bc8dbc0ab603b4c47992131e643789b18c981ea018cc6d90d922e745e44bc917932f2e4e90bca8ebf1ea46144c2d885901c60030bf3993b15d41ef827a866009965fe4cac849217ce3b88bbc9771328664fcc9c80cd1e30048431e8acc⟩,
⟨237,0x69b84960f306002c013208703c8180082011,26,0x34c06a60d821b14587136026b81efc07684cb326c2b309d20be71dc45de4bb89943327e64e40668f182ff265642490121⟩,
⟨2094,0x69bb3a224b07983a01c20d806482c014009904381c4082031,5,0xb58130a26509da173a⟩,
⟨1827,0x69b84960f306002c015209904381e4082010,14,0x39190741ea036c86c9046827480484ca1993f32720334c9b00e9⟩,
⟨2105,0xe807083601920b00500264122087,6,0xc6411db20a0415496a9018⟩,
⟨2214,0x69bb3a21b60a004a01e60c004b01e40ea07102080c0052024,18,0x50589fb0f942d1c743892d1d382c98bc90be7101e1f085660ebf328664fcc9c8f52⟩,
⟨233,0x34dc24b079830016009904381e40c0041,56,0x199620380e90ac4114c62a8c3d91ab2dbe430c88c11de319063003b3871a3262119441c87c2031021643918660105c03a423400ed326c18f46d90d92001840607a80acc2f264e90bca8be71d7e3b88bbc97711e30650cc9f9939019a3d48bf397f930a265642490121⟩,
⟨237,0xd37092c1e60c0054828013209104381e40c0041,72,0x30a65f70572825607f629c048b0eae1ef85d6432804111c043dd834288d319901dc059106a611e007480e50a8e184635a42d18dce0e2219ec33c93cc25aa4ad464c0f50326c4ed03198db21b24003c00617922f265e5c9d217951d7e3d48c2898611b1419804d880e92ff265642490be71dc45de4bb89943327e64e40668f18024218f456608cd⟩,
⟨237,0x69b84960f306002a413208703c8180082010,49,0xf76164a2c880e50c231ad26220c9d85a330f82ba86e900f10f7c1194076937a19303d40c9986331b643648bc917951d7e3d486c50660136203a4bfc995909242f9c77117792ee23c6031e8acc08d04e900909943327e64e40669936⟩,
⟨458,0xdebe9bb3a20f303c81c408804101d00dc052005,14,0x47b81fe1d38234c74381960f943afcca1993f32723d48bf38188⟩,
⟨237,0x34dc24b079830013208703c8180082010,43,0x62a8c3d89f921de42f49bd8a0b039401b440782f60f84062042c80ed08d03d40c9b000c2f2456909d20ebf1ea45f9c33009b101d25fe4cac849217ce3b88bbc9771328664fcc9c80cd1e30048431e8acc⟩,
⟨237,0x34dc24b079830014009904381e40c0041,67,0x291c5380a101ef812f8bac8e4c2dae5a6466401ef1eec607c33686760ce816902d1855b324263cc9aa0c981ea04ed03198db21b245ce8bc897922f265e5c9d217951d7e3d48c2d98611b142164071800c2fce64ec57507be09ea03b433009b101d25fe4cac849217ce3b88bbc9771328664fcc9c80cd1e30048431e8acc⟩,
⟨233,0x1a6e12583cc18009904381e40c0041,27,0x1a6035306c10d8a2c389b0135c0f7e03b44d880e92ff22f9ccac8ee227481248bbc97711e3064d80908acc328664fcc9c80cd⟩,
⟨237,0x1a6dcdd092c1e40f007083601740b0054828013208703c81c0082010,12,0x8ca5cf06248bf519303d4078d9943327e6510ca48efa⟩,
⟨495,0xd3767444960f207803841600a004c821c0f20700300104062010,40,0xaae282c877987d1af015fc7dc05a325aa058033286610cc82c2043c818812e621640768994193064d831e93b40c6636c86c9000c20303d405660f1b1df45fc4cac8ef9328c650cc9f9939⟩,
⟨237,0xd36e6e84960f207803841b00b0054828013208703c81c0082010,6,0x33e80ed1dd43d4031e93b4⟩,
⟨1170,0x36fba6ece888c03300f207083681b00d0062828013c09904381e40ee060,16,0x2dcc38e87258a712cfa282cb8110ef21e63d487a81943327e64e4c7698f3⟩,
⟨1371,0x6df769da6ece8892c2f00f207082c0140099048821c1000790340180070027,41,0xca72dbe33889e79084230619dc7dc187430d26204c3e987e30f861ec249080e15883a70748167f1c684754c7998c82090414041c905525aa18f49da0db21b2440607a81946328664fcc9c880f⟩,
⟨1827,0x1b4ed7a6b1c46017807e838413208003c81c80d006002d01640a8038,11,0x3a409c40e9c2e202a4c6ad05a319303d403199946⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1371,0x34dc24b07083001600a004c821c1000790380180082010,66,0xa9188e7249c1b28130986d2dc61b04c3d9338225643cc85f11751e4c5c0c5470d6b0e4664ec3b3811f1b762ba838d0dd232621ef823281ac0ab6198031e863320303d400078ef61df05fe4c28880f0f845f9ccac8ef9328c2b300c4085900183b040768db21b2464d87a90f1b1df4650cc9f993903de03a40668121⟩,
⟨1827,0x3645ac708003f41c20d806482c014009b04c824410e060,5,0xe3631e6383082812d5⟩,
⟨1106,0x37afb22d37674449610007f83f41e40f007483841b40c90580280132087030016408203a01c00a404e010,20,0x21e235689bd87c32b583950b390452031000306dd8dd208ca1c8cca1993f327236c89da1936⟩,
⟨2094,0xdebe9bb3a226703a0104074038014809c048014,6,0x47808d30a341fc84020a10⟩,
⟨237,0x1a6e12583841800b0050026410e0790380180082010,47,0x38a0c7810f326d6393872a082e08a406b039185031eec2fc46d58bee1efe156c03287c20616062042c8ec101da07bcbf399591e363be477b0efa1ea43d40c9b063d276836c86c9000c02422b30ca31943327e64e406680e9⟩,
⟨495,0xd37092c1e40e106002c013208703c81c4082031,8,0x16102fd44d48970132864d809080cd⟩,
⟨1106,0x92c1e40f007083601600a9050026410e0790388180082010,10,0x96a84531c6850a0a0318f317e64d8c7a813b4⟩,
⟨412,0x1bd6da76b234dd9d111806601e40e106d03601a00c5050026410e08003c81d00e206803000e0060029,21,0xa701ef62b10ba4819c1c98392cb3f167d14165c0887790f31ea00030ca71946328664fcc9c98f3⟩,
⟨1371,0x24b0cc83d81b40d006483141600a60500264122087,23,0x56b066590fc2dbe33889e793cb279a42108c186771f7061d0c349881315461f4c3f187c30f618f49da1018⟩,
⟨1827,0x6eab4dd9d111806601e40e407083681b00d0062828013208704001e40e206803000e0060029,18,0x664022003383a7074819553292651cca8800c328c650cc9f99392cde5c088798f50⟩,
⟨1827,0x34dd9d112583c81e00e106d02c01500a004c824410e0790388180082030,49,0xb2c14e028b47be186119f05d246f599591c74393072596be0e4659f4b37903314165c088d590ef21e6156c824177429425dd8a54167f23aa63e4c7998ed31b26334c6410501072415496a8db21b2440607a80acc17ce231c42c8f52⟩,
⟨412,0x37ada6ece888c03300f207083681b00d0050026410e08003c81d00e206803000e0060029,15,0x4754861819c235640607a8194932a26554ca39959328664fcc9c98c8⟩,
⟨410,0xdeb69bb3a22300df06d82f20f207083681b00d006283001740a605001e40e807103401940c003a01c00c0052005,28,0x140a282c7259702032c2478b6b966f11a63dd466408f71d32337cbf2019a309c3d487a8194e328c650cc9f993932926544cac98f3⟩,
⟨410,0x37adaf4d3767444600f207803841b40d806803181800ba054028013209004381e40e80710300104074030,47,0x282c4ef0a7024c03dec927171c04c2445c8959338217c35cc5620bb103345dd874814a82cfe47208ea9018001e0030ca7194632aa651ccac9943327e64e4c6418f922343d40c55186d316061ec0ce08c71ea421645f38acc⟩,
⟨410,0x1bd6d7a69bb3a223007903c01c20da06c03401800ba054028013209004381e40e80710300104074030,34,0xc208947309c33205d89305262c5db86b997021a025d7c8ba917422ec0668c3e019c159865185f388c710b23d48ca4995132aa651ccac9943327e64e488d0f50⟩,
⟨2214,0xdeb6bd358e23007082640f2075,14,0xb8813881eea3a406ad0f221d3835a47a8194e328c6554ca39959⟩,
⟨410,0xdeb69b849623007083681800ba054028013209004381e40e206002d0104074030,56,0x14e009646f50ae4101a3d5c5620bb10f8419b03e6184d2fc66158c2917fc30245f6cc20183f307c332068096df12ca5a64b4d8d350334229864c0f500c7a36c86c9000f159865180748be7118e04847a9018810b20030ca48dbb32a26554ca39959328664fcc9c80cd⟩,
⟨1644,0xd37674446217906c03401920c0058028013208704001d808203e01d00e0052010,12,0x8741554bfc17ec30a0612c50593680b0646acc401018⟩,
⟨1996,0x30016c08003b01d408203e01c00dc060016,6,0xbf717f50aae24b44e40b26⟩,
⟨1644,0x37ada6e12583841b40c0058028013208703c8180082010,50,0x4b298410cd861385d887cc0dac35e02c186c11ae6282c8d590cb21e64da0c40019a32aa36ecca4994732a2656480c0f5015986518ca1993f32722f9c46388591ea464c4b0e0dd21612119439184521b6436480f780ed01d203340909936⟩,
⟨1996,0x19fece8e6e84962300bc05001e40e106d03401800a004c824010e07903a01c40d006002c8104052010,35,0x4bc447396750d944c4cc44167f0d82114cc3e11d5225643cc8ba97021ad63c982d18ac4176232603198db220302b0c5f38f52159864c46e904653180632088d0f50⟩,
⟨2506,0xdebe9bb3a39a311803c81c20da060026410e07903a81c80e206002d016408203a018009c04201b,28,0x260a3320c3e13160388432cb8108d30d82362c3ff064f1a9e168c4968d691e482c9864c0f50326c18cc0060acc327e64e45f397f9⟩,
⟨495,0x1a6e12583841b40c0058028013208703c8180082010,53,0x6ca0d82234c89591750ffe5c084ac8d6b1a6a3c982d187cc15882ec44e507670e341f08c2898442ff25f9c336193b15d42c246e9161c326211943918c981ea064d831e863303de06200060ac3118e216422900e91b6436480908be701da3d480668acc⟩,
⟨237,0xd37092c1c20c0058028013208703c8180082010,13,0x18f31c68414096a8453285050180f780ed1ea04ed06d90d92⟩,
⟨495,0x1bd7da76c8b4dd9d112583c81c20da06483001620a9050026410e0700300164082010,70,0x89596432a7c1b0491a041425e80fe8a93891812205a84a4a081b206c44e4407959a141656b08e10e8b2d023fcca370e9f217c40346b98d6b1b76168c57518b0310262346808b091ba45870c9891d730f861ecb4d846522be439cc6410f21c2046c88740c4a26f4233464c1936276818cc6d91018328c26c46c519491e36650cc9f9939⟩,
⟨1106,0x3757b22d37674449619c0cd03c81c20da05d02c414009e04c824410e079036819408203a,23,0x23d04738cc8244e4a188fd0f76262619b4c9d93b50b982ba831e93b41b24650cc9f99391b146524c2d9959⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1170,0x34dc24b11803841b40c005882a0140099048821c10007903a01c00c0041,54,0xa52152e2a9c1148c539888310261f8c3e187b0924475482401fe22ec3a2c751880d158836c86c9101801d23be0c28880f0f840620036830b1d823d4878d8efa2fce216477b000c25aa3d40c64066013625fe4cac8ef9328c650cc9f9939019a048431e8acc⟩,
⟨1170,0xd37092c4600e106d0300140099048821c1000790380180082010,35,0x5f6821398220d60193c2d205a30e0824b46b48b260924326031e8633159826c46c50f1b2ff207bccac8ef9328c3bd8ca1993f32723be809080ed01d203346c90f50⟩,
⟨1170,0x69b849623007083681800a004c824410e0790380180082010,18,0x7140e0e1eec2fc45f70f7f092463cc77d0ef9328c650cc9f9939019a048496a8f50⟩,
⟨1106,0x34dc24b07083681800a004c824410e0790380180082010,52,0x8a407f874e06652a9c3a2c6dd93760f8e35cc9138a0b219643cc80f936831526230c43188009244b5431e93b41b6436280c4006d06163b047a90f1b13625f9c42c81ef32b23be4ca30efa01da03a46c90f501dec0484ca1993f32720334566000c⟩,
⟨495,0x1a6e12583841b40c0050026410e0790380180082010,26,0x8798d7330fa36ecc530dd224ec119422901ef1ea064d86c900e91b1403b477d0ef632b23be4ca31943327e64e40668121⟩,
⟨495,0xd37092c1c20c0050026410e0790380180082010,57,0xed62c5007f87bb191d26d44db8745818231de63c0c7987c70f84062071a0ec110b24b5495b8c231ad211942d189d62e784f749f08dd103de5f9ccac86701e363be477b0efa1ea432607a819360c7a4ed03198db21b2400300908acc328c650cc9f9939019a26c46c500ed⟩,
⟨1106,0xf206d03601a00c90548280132087,11,0x5c0098b10f32eba4ba8c3f94e529cc53a4879137a⟩,
⟨1170,0x3600f006002ec1620a8,3,0x5290a97154e⟩,
⟨412,0xdeb69b849623007083681800a004c824410e07903a0180082010,54,0x12c07fe101a1bf838f0ac4084e1f08c2797da2ff05f78bf21821304460802d206550d60358c2e60492314e61f80ce0c980c7a4ed0319800f1598650cc9f9939136236280768be703de231c0908f520310216422912d501d236c86c90f50019a0030ca89959⟩,
⟨1644,0x24b06001e40ea07203881800b205602080c0030010,15,0x109c38e17da2ff0608832a86b00b48168c6b48b2619303d4031e93b4⟩,
⟨1827,0x69bb3a20f0070835c1920c005882a014c0a004d8264122087,15,0x5438249124f24be629c130987d30fc61ec87990be22ea4060007800c⟩,
⟨412,0x34dc24b11803841b40c0050026412208703c8180082010,52,0xffc1c784698427077c5f6873f18223040195435805a40b4635acb810723101a01804078ac40cc00bd83e118512ff25f9c0ce0c980c7a4ed00c4000c0cd82b0c463885908a44b540748db21ea004845f38f52019a2b300f78d8a136203b46c90633⟩,
⟨1827,0x3645af5d3767444960da06601c40c005902b0120082030017009003000c,15,0xed047a88f03040234c2d206651ac633206dd99490c7a4ed0c9f9939⟩,
⟨412,0x1a6e12583841b40c0050026412208703c8180082010,55,0x234c28183be00ca656450b029132a21c8c48f12182a1c4ed46b9922707ce282c24910cb21e6407c9b418a9310c62000ce066c15860620463885908a44b547a90c981ea00e3831e93b40c6636c86c9000c02422b30ca1993f3272033407489b11b1403b45f381ef⟩,
⟨1827,0x3755a6e12587203881a807403841b40d106002a413208703c81c40c005a02b0104060010,31,0x29a45058e8b309a3fcc74f9840201625946b9866c32aa36ecca48f1c328e3b44ca88f520c6636c86c910181ea00484ca31943327e64e40668be7⟩,
⟨1895,0x34dc24b07083681800a9050026410e0790340180082010,57,0xa6f23f44c4c505971c08a63fcc88e912b23b25c087930d6b1588168c3360ac31ea432603198acc019a2f9c8af92142d3261ac8da9018311061f0c2899590e4653a0c3d80f126f46320c6013542c384ed02290f5021d036c86c900e91ba411940ce193603de36284d880ed⟩,
⟨241,0x1a6e12583841b40c0054828013208703c8180082010,60,0x125a2d08592913a1eec47084a4146c1232239c46981c41a023320769076730885fe4cac8723311053a0c3e187b2d325a6cc6418c001e211489aa10e826f43d48c9993b41b64364800610181ea00484566193f3272033407489b11b1403b45f381ef1ba464ec5750b09326c5870232819c⟩,
⟨241,0xd37092c1c20da060028013208703c8180082010,29,0x17021ad643cc2d1987d158662a4c5308c724ec21640788dd208ca06707a90c981ea064d83198d9202422b3006680e91b1403b45f381ef⟩,
⟨237,0x69b84960e1060028013208703c8180082010,41,0x16df194e4924671154a23aa488ca8710c3244e483cad611ab318a635080f936830d86200c7818ee31e638d096a84530cfa4f649ef13e12850501807881ef01da18f49da0db21b2440607a800cd⟩,
⟨241,0x36a1b2307903681920b00548280132087,2,0x86d14ea⟩,
⟨412,0x1bd7d6469bb3a22300cc03c81b40d8068032414009904381c40d004101d00e0060029,15,0x3320b37819723aa282c861970221da46ac879800c203064fcc9c98c8⟩,
⟨495,0x37afb50d91eb234dd9d112583c81b40d806483001600a004c824410e08003881a0082038,34,0x2ad977623aa5d7c81c9080232419dcc3a1869310261f4c3f187c30f6067088d18c820a0203c49b86600f8406204d4885901e218f49da000c20305f9cbfc9844⟩,
⟨495,0xd37092c1b40c0050026412208703c8180082010,64,0x924629c3a0187e215c43c887690bd26f6282c0cb08d322ec0ef87520e8100da018040682f919901f080c401d210b22b10229066c126e19806c509b103de3d4831e93b40c6636c86c9000c159839805e90be71df42f647a817e72ff26110c289959274a651809099561e2037e80769943327e64e406680e9⟩,
⟨1371,0x36a1b230e403a41b00d0064822010e07203200a404e009,5,0x11d5068259fc7488e81⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨412,0x6f5f647af4d6469bb3a223007903681b00d006002e814009b04c824010e07903901c40d004101d00c0052009,45,0x10bb249c502c92d89fb04c2282c88e90be032c24786b9977622ec234c5d8975f077c3a7074f855b316061b4c55187b033840207a910181ea0003cca1993f32726144cab0f10101e1f08bf38acc0310018000618c8⟩,
⟨1827,0x6f5f647a6ece881c80e206f02080e804e00c,5,0x3be1d02234c40607ff⟩,
⟨412,0x1bd7d91ebd3591a6ece883c81e00da06c03001740b0050026c13209004381e40e406802080e8060010,22,0xce043a1a6a2564391806005f21f080c4085901e23d487a8000c15982f9c77d17e72ff26110cab0f10⟩,
⟨412,0x69b84960da060028013208703c8180082010,49,0x14ea24ec3ff4c538cc8310061f80e910f322ea2b106b9866c1b1406706da8b091ba41ef84c2846503de64d89da06331b6436480061018159803a47300bd21bf42f9c77d0bd91ea05fe4c289959274a03b4ca30121328664fcc9c80cd⟩,
⟨495,0x1b50d91892c1f40f206c03241600a90500264122087,6,0xad6109721a24544a75137a⟩,
⟨1082,0x6f5f647ac8d3767fb3a224b07d03c81e00dc06502c0140099048821c0f20720340104074030,35,0xef84738e91243459c065d8cc319903b584a689620e46018017c87c2031021640f798d320a03d486d90d9200182b30c9f99392fce655878809371ea02f9c77d1844⟩,
⟨237,0x34dc24b060028013208703c8180082010,68,0x31a632ec80f922711ce3b581df01fe00c03a0466402f9101a07483e1018818462b1042c8d360cd84ae46c5043a327624dc575098608a62c209ee867d27b24f84a1414061ba20670c2898442fce2f9c5e90f1032b23be86fd13a517b239800768f521ea064d831e93b40c6636c86c9000c02422b30ca31943327e64e406680e9⟩,
⟨237,0x1a6e125830013208703c8180082010,20,0x88a5fe44b80be732b23be89d28bd9089211a00768f50326c04845661946328664fcc9c80cd⟩,
⟨412,0xd3767441e00a803c81c0082011,15,0xd4476088591ea40e3877b0f1b1df45f9ccac8ef9328c650cc9f9939⟩,
⟨849,0x1a6ece8892c1e40f007083681920c005482801320870380164082011,61,0x4a611a619a85a108fc1eae525040795ac23843a2c7f9946e1d3e40346b58d420cdc0f1093c0c2c314e02248eb987e30f6332068096df22be439c33816992d3634d46c509b108a443a0775063d001813d477b19493022656477c994626f463208d90c4a19303c6c77d1943327e64e480c0db2⟩,
⟨849,0x69b84960e1060028013208703c81c00c0041,33,0x93309843dfc5841428280c38d81a898f3236431280ce17f932b23c6c77c8efa193064d89da0db21b2440607a8012115986518ca1993f3272033407480ed⟩,
⟨1082,0xdd569bb3a21a807903c01c20d1054828013208704001e40e206002c8158070030,36,0x14d4282c7458ff31d3e59d45470d6b23ae16908af98c83180607cc2691b2308053b44b299553292651c76899511ea432603198db220306518ca1993f32724de8b4c8f50⟩,
⟨1895,0x6c8b4dd9d10b805302200ce06601e40e205902b014008804101d006c022005,24,0x2f8c18fc75c8480090a256404b8919081419b846983c1011207186640d010ce03c6cca49943327e64e45f384cb⟩,
⟨1996,0x6c8c33217807903a01b008804382000f207203781a00aa038,7,0x3a0474f8eaa201a2a386b58f50⟩,
⟨1996,0x1babd91e7444fc24b11806a03320f2074033018c08804382000f207103401800b205602800e8070030014006002200a,32,0x2ebe45ac41a8f7c2b580df807a0f57303a19b833986760b48168c3e60eda12b22b0c7a90c980c7a0030c08984430a26564c3f0c2c23ae36c87a818c8⟩,
⟨1082,0xd37092c1c20da06002a414009904381e40c0041,62,0x8e1113a28d856b04738f5703883c506640eba1da41f303b38c2c23ae53a0c3d993b22be439cc640aea26a819803df184430225fe4bdb195908745b7cb4c969b1a6a362822910e817e64de84668f52071c18f49da06331b64364800610181ea00484566193f3272033407484f517ce132c1a880ed⟩,
⟨1895,0x2b006002d8164090018,3,0x16906bc8d63⟩,
⟨410,0x69b84960e106d030014009904381e40c0041,42,0x31f84850d661bf89da8a0b21964da0c43188003341d9c33007be2fea6084be217e32fca5f84bf380d4118e216421d0f5219303d4031e93b40c6636c86c9000c02422b3006684f517ce132c1a880ed⟩,
⟨232,0x34dc24b070830014009904381e40c0041,41,0x18f026d638d0a76896532aa07a8ca38ed130825f8ccac97f62fea5fe437f078b01d02758a1414060334132c5f383511ea43d40c9b13b41b643648006012115986518ca1993f3272033427a80ed⟩,
⟨410,0x4960ff07d03c81d00e106d03601920be05802a4132087,6,0xb5095ac223443f89bc137a⟩,
⟨410,0xd916b1c4960ff07e83c81e00e807083681b00c906002a4142099048021c0c005a,18,0xb5095ac22344450c5498a51ae649e06c5019a279a4edc9ab0e171b764ed09b0135c⟩,
⟨410,0x34dc24b070830013208703c81c00c0041,55,0x42acad6147e20185a8499013e02dd6125cc9098f33276444457513dd0cfa4f789f0970f03342fc47bf84942ff21c98cac94ed03383be477b0efa0c7a4ed06d90d9220303d400908acc328c650cc9f993901d213d43df8dcc326c1308582135c26c003a007680cd⟩,
⟨490,0xd37092c1c20da06002c015209904381e40c0041,39,0x4010c5214ed12ca4540caa99471da26104cac97f62ff21ef85fa8f521b6440607a80121328c650cc9f993901d213d40738be703341308582135c26c003a0566000c1b240334076937a⟩,
⟨849,0xdd56b234dd9d111803c81e00e106d03601800a9050826410e08003c81c4070030,17,0x184112ca5fd888d0ac932aa317cca38ed132a23d4864c0f50328c650cc9f9939⟩,
⟨849,0xd37092c4600e106d030015209904381e40c0041,24,0x17aa53a824a17f932b20d447a80db2024203a43df80e717ce06682610b0426b84d800740acc0018364806680ed⟩,
⟨490,0x69b84960e106d030015209904381e40c0041,11,0x49e09ab18a9310c0d440f513b4024213d407680e8⟩,
⟨849,0x69bb3a397612583c018008003c816808203a0148080022005,19,0x18fc36280432fea5ed0be217aa2fc65f94bf0832d01a8231c7a9038e0c7a2b3027a84c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1082,0x6eab591a6ece888c01e00e106c03001520a104c821c10007903880e0060011,26,0x75191761a1c476c4ac896509c8610468097f622302b24caa8c5f328e3b44ca88f52193040607a81946328664fcc9c98c8⟩,
⟨231,0x34dc24b118038418009904381e40c0041,29,0xbd529d41250bfc995908743d406d900e901ce13085660d9210b20d445f3819a16084f949ae13601b9864d83df80e801da048400600cd⟩,
⟨231,0x3755a6e125838418009904381e40c0041,59,0x23dc4698e8b018c256053484ee2f666104c268d69141656b0bfb17f50b46443c5648d8a29da4540caa8f1c328e3b447a90c981ea018cc6d90d9215986518ca1993f327213089bd13e103d421641a88be703342c109f2935c26c03730c9b07bf01d003b4090800c019a4ed0c5200e7⟩,
⟨231,0x1a6e125838418009904381e40c0041,28,0xc821a983628b0e2ff2656407381ea10b20d445f3819a09842c109f2935c1b984d803df80e8326c18f49da000c02422b3006680ed⟩,
⟨232,0x6eaf647ac8d3767444960f206d028013208703c81c40d006002080e8050011,33,0x8d3038824646820cc812b21f307fe8d8a1a6a457c87390d808a443a01c7063300182b30c9f993917ce132cc22195926f446c8a75085920303d406d90d92⟩,
⟨410,0x69bb3a224b0a0036c18009003c81c4082030,12,0xc821a98362871c0f1650a0a0319360c7a4ed05660be7⟩,
⟨231,0xd37092c18009904381e40c0041,35,0x12503df80e8033453a842c866001ac5fe42658be717a4656477d0dfa274a2f6473000e709ea03b40748f521ea018f46d90d92001804845661946328664fcc9c80cd⟩,
⟨232,0xd2067441e40f006d03241520a004c824410e070,2,0x77512b9⟩,
⟨233,0x69b84962300cc0300140099048821c0f2041,61,0x3c40f364a70b8a06871b9c5c088768fd021e636c880c0bde0ce619b8ca48efa2ff260447bb066d30b60180036830b10b225cc76080e815d41a1432a86b0326c199431e93b41ba24e907a80f521b8c35046bb8d5f1b245f9ccac93a51cea651877b0e6801ce0484ca1993f32720334566000c⟩,
⟨237,0x37afb4ed37674446021d074836013e099048821c10007901800a404e009,12,0x10da3a8c5059176068641207a81946328664fcc9c880f⟩,
⟨490,0x6b23537a6e0cc85302800f2066030013209104381e40c205c02d816409404402080c003800c,12,0x217a1a1c81e879b07900f107a90f501b642b305ef0e68⟩,
⟨233,0x34dc24b1180300140099048821c0f2041,63,0x3b46e71004250c4b4c0f5188830f861ec0748db220302f78339866e32923be8bfc98111eec19b4c2d87c203100180036830b10b225cc76080e815d41a1432a86b0326c199431e93b41ba24e907a80f521b8c35046bb8d5f1b245f9ccac93a51cea651877b0e6801ce0484ca1993f32720334566000c⟩,
⟨232,0x1a6e1258300140099048821c0f2041,56,0xf360f10343904126d003a40368060061625cc760885901d03d487a80db200182b305ef13a41dec37186e886730cdc652477d0e682fce5fe4c088aea0d0a195435819360cca4ed07bb066d30b665646a08d771abe364831e93a51cea039cca30121328664fcc9c80cd⟩,
⟨232,0xd37092c1800a004c821c0f2041,30,0x2290d3503381d44232877f01d03d406d90bde1cd04e906e88dd21a8235dc6af8d92326c60c4cac93a51cea039cca30121328664fcc9c80cd⟩,
⟨205,0x69b84960c004c821c0f2041,29,0x4941894067022707bf01d05fe46e319591a824e947340d771abe2f7873a80e7328c650cc9f9939019a2b3064c0f50326c36c86c90121⟩,
⟨231,0x19d012583c81c20d806483001600a004c824410e060,2,0x41c89d8⟩,
⟨232,0xd916b1f3a024b060028013209104381e40c0059,11,0x17306c500e72f2a397c7a813b41b64374cb0e973e⟩,
⟨233,0x24b11803cc1e00e106d03601500a004c824410e079,21,0xce222fe59d4c399039131c45c89b591de107252a0c7c98c831803d4880c12d51ea05c48bb89779⟩,
⟨237,0x6f5f537a3e12583cc1e00e106d03601740a8050026412208704001e40e2030,22,0x1100cc81d0e486043693b5141c432c80f9368310c620007497972768003045d885a3274650c96a8f50⟩,
⟨231,0x1a9bd1f67404960f007083001500a004c821c1000790300164060010,50,0x50707f221de23683a008f722ec07f87520e81101a2a386b48d6b0b46655825d0d8a1e20039c0768ac219304ed03198db21ba65874b9f0efa30a21f0803682f603102228bf3995932a203a045d885a3274650c00612d51ea01194c989932⟩,
⟨233,0xdebeb23537a3e12583f41e60f007083681b00ba054028013209104381e40e2030,17,0xe8704401f1c6640a0e20824da00748f5027685f9c45d994303102168c9d000c⟩,
⟨231,0xd4de8fb3a024b07803841800a8050026410e0790300164060010,63,0x58a4a8e167f323a63ec98016fd31de63c0c7712181c9845eca0406982a461a7848390330d86581898e16000fe446ac86591b7141c3938709911c01d25c5c7070f761ef83c007808f7f01ce4b546d910181ea064b8b0e973e1df41f0844517e732b265440740465326264c80c4000c1176650c42d193a⟩,
⟨233,0x6c8f58e1c807903801b40d806802e814009b04c824410e08003c81c40d006002d00a404e009,24,0xe8043cc6b58d731a6c45d854997611d383a7c2ad900820303d40c28995932a22228036800c1b6a65587880dfa⟩,
⟨237,0xd91eb235360d104882000f207203881a0060005,13,0xe81044034386808cc812b24b509698d351ea06110cac9951⟩,
⟨233,0x3647a9bce8092c1e40e006c028013209104382000f20710340180060029,26,0x6b98d8a21e63f08c4018c801d203b49da10181ea058743e102f60310003044517e732b265447300dfa328636d4b9f0dd3⟩,
⟨490,0x6c8f591a9bd1f08c01e40da06c03401740a004d826412208703c81d00e407103400a404e009,25,0x74021da59bc50711d50fe445d846d0cc82ec223dc0ff02201d3e156c80210181ea06564ca8806d0018655878818c8⟩,
⟨849,0x6c8f591a9b12583fc1fa0d104881e40e407103400c0052005,12,0x1d021f1c1100a1019904b609698f502fce6564ca88188⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨231,0x1a6e125830014009904381e40c0010,51,0x35cc6c510f31f8462000f503511eec3df07800f011b5603a46da8dfa2748398007382f60f84062045d888a10b426a4bf38b5232b23be8ca880e808ca4ed06d90d92001840607a801211ba65874b9f193a1738650cc9f8b9f326264c85cd80cd⟩,
⟨232,0x33a024b07803001520a004c821c0f20700300164080011,58,0x65097a22b580f181e215aa1fe65dac044911d2016308c66416df2de635cc3380d4230f6643cc6418c02d325a6c69a8b4e1b1446dc9aa045221d03ba8625137a1ea4326031e93b41b64003080c0f502c3a652472f97951e3636ec77d173e1ba66044cac8ef9328c650cc9f8b9f⟩,
⟨232,0x1a6e125830014009904381e40e0060,20,0x35e22ec42d00e82fce656477c8d92001804845cd993a17386518ca1993f173e033427a80e7⟩,
⟨233,0x6c8b5e9ac8d4de7f334421510483841920a004c821c0b405902b00a4022008,19,0x4bc498988e831101a60044187c199000b400990f3006c308c29f8d731a84650c0c4000c⟩,
⟨431,0x37adaf4d63e8f826c0e106c028013207903b01d4052016,14,0x3fb0553141c4da074588a61d3827207a8194611146554ca39959⟩,
⟨231,0xd37092c1800a004c821c0f2060,47,0x21c07808f7f152606bc5488d780afe03a46dd93a532a26138bf6195906185f90bf297e22fc25f9c19680e31176222842d04d016a403a00738f50071c36c86c9000c024264c86e9973e173664e85ce1946328664fc5cf80cd⟩,
⟨231,0x69b84960c004c821c0f2060,20,0x1aa21682680b521df437e86ff846926e4039c00601212c3a2e6cc9d0b9c328664fc5cf80cd⟩,
⟨205,0x34dc24b060026410e079,13,0xd411aee357c73a80e73286374cc9f8b9b173e03340908d92⟩,
⟨231,0x8743200f106d03241740b0050026c122088,2,0x8cc92d6⟩,
⟨232,0x19907883241740b805802a4110087,2,0x7f114e7⟩,
⟨233,0x3755b21d3603f81f80f207002a010007903000dc022005,7,0x3504438e5b1be43d4842d84d3⟩,
⟨289,0xd90eb1849623007f03f01f40f207883801b40a804c821c10007903000e8022008,23,0x102846a029c03865ed87bb195901d22840b6380891a065b7c665169c2d3434d488d8f500018134cc9f9943⟩,
⟨289,0x6c8758c24b11803f81f80fa07883801b40a804c821c10007903000e802200a,10,0x808e5d1e300484196885b327e650c7a9000c⟩,
⟨431,0x69033fa1de0e0067833417e07f03801b40ce06082e81700b7058028013609604382000fe05902b813c080037,9,0x13f7276a2df8858954b12085b744890d8b⟩,
⟨490,0xd3767f843a1c00bf035c1920c105b82c01500a004c821c0fe07d03b01b80da04001d00dc062028,11,0x44745428deb16fc2cd8a97890a10342048476937e⟩,
⟨289,0xd3767404960f104c821c0f2060,93,0x4a71222204847b01ea1016343c7408e9f078c402c6af0c231ae634d80d7885a114a42f45388a6e2b5828400448e0330c2604468096df199064fc7be0f7632b25a70b4d0d35020265403da911b1c2437e86cd0e5c024236d47300f52071c00309c10dd3161464ecc9698c0319063b4c46988131723dfcb05191b1f925980b308b7030fa304893e846501ce61ec2db973e0b9618cc9da1931326403a0ac4987f1fb436c86c9161d26fc033480c0f50⟩,
⟨431,0x6ea758d9d012583f81f80f107003441920a80400184040011,20,0xea4343066d182e1ef63dd4bd997b61a063328247969c2d3434d4574961d1614134cc9f9943⟩,
⟨431,0x3753ac6ce8092c4600fe07e03c41c00a804c821c1000790308164040011,13,0xdbb0202369078c111b035e64fcca18f521ea000306e9973e⟩,
⟨289,0x69bb3a024b078826410e079,76,0x11a864fc48d0ca4199023f059b0cda2a2e29c43a915ac14201b94b638686168e5b7c05c8b7e30c260c4be8169c2d3434d47be0f761ce0656488d995132a036546cd01af0f5c366009080e808ca49f807396612cc058287bf8b702b123d480060c122704374c58505b7326264c8c3d987d32363f242e586332e7c4ed0b0e937e317261fc7ed0db21b24033480c0f50⟩,
⟨431,0x34d80fe07983c01c00a803c81800a004f,6,0x4d5094f1df4654472e8df1⟩,
⟨490,0xdeb6c8b4d997611208741fc0f006f03681820ba05802a014009b04c821c0f206002d01640a004f02000f807400a,30,0x793111d151c35d02d18b2f30b860f84ac836e1354344077c8f7b32b232607a806331efe2dc0ca7088a1b6822f07880dfb035e216c7319382⟩,
⟨878,0x1b4ed9085f82f008003f81e40d005902b813c07c038,5,0xe8b1a1e3a705978a93⟩,
⟨1082,0x6bc843a17806f026410e08003c81c80d006002d01640ac038,8,0x1e4c44745470d740b4632607a80633⟩,
⟨1106,0xdd569b02e00f20780380150080034018009e04d,5,0x9471354396c77c8e63⟩,
⟨431,0xd9169b32ec22410e83f81e00de06d03041740b0054028013609904381e40c005a02c814009e04d02000f807400a,23,0x3bf0596036e1ef811486bb0d7808746184c28984403d422f07880db41bf63dfc5b80e631114216c0d79382⟩,
⟨431,0x6b1b2ec22410e83f81e00de06d03381980c105d02c01500a004d826410e07903001680b205002000f807400a,11,0x26a84a788bd1df465440d7885b327e340c6651943⟩,
⟨431,0x67404960f0060826410e079030016402000a,69,0x15aa283444743618d730db63abc5978e8f1d0234401100d01199064fc4d501d31d74618477d0f7c32b237e86cd13a5035e36d47318e601c2c3d480060dd31614643c8410f7f16e034d48cc8b4727a82df8c5c987f27042dbc82c187b30fa3f68609108408ca64c421899320b6e63b47e485cb0c6640607a8173e1b644ed0b0e937e⟩,
⟨490,0x10885f82f008003f81e40ec068030813c07c038,5,0xe9c1cfc2b105968ac2⟩,
⟨878,0x92c46021d0ce04041fa0f207803781b40d106082fc1780a004c824410e07f03c81a00c205a02b015009e038,37,0x11fe24205d189db8fae283442f496b97021d46283c508111d1d5c29c079301ea1df834f47880ac2276840607a818811efe2d1cc9f99431a824e08c28986132b23be47340d43⟩,
⟨431,0x33a024b078030413208703c816402000a,60,0x167836a01b7088a10b64a48c308da4327e3df0cac8dbb1a06650c77c8efa1a82350c7340d771abe06bc9ea0b472ea22df85b78f7f2108466482c0b7008ca10c47a90c122704374c2db9931326461ecc3e98ed32563f242e586332e7c4ed0b0e937e311061f0c5c987f1fb436c880c0f50⟩,
⟨850,0xdeb6b18496224102880038019c0cd05e02e010107f03c01820b0050026410007903901c40b403a01800a402200a,27,0x47e491213132e8c4edca0d151709dc33285078a1006a422181bf14352c603decba88f5227684df89c1127e09ea64fcca188b0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨850,0xd63092c44822110e87001e00da06082e81600a004c821c10007903001680b203a01800a402200a,43,0x508c6b593b50874168c9fb8a9216de59901a90b70193018cc609192b1f9240607a80db227684df8c40988824fc13d444508b02fc26100bf1984e2fc839746fd8db432a26564bf380e301a413d80061382⟩,
⟨878,0x1a6c12587e81fc0fc07002a01000790388180022005,16,0x9dc28409f180e912bc4ed027b04d31160396c72e995132b25f9c071885b⟩,
⟨850,0x6b1b34424b112088443a1c007803681820ba054028013208704001e40c005a02c80e802200a,56,0x12b225442720d032dc80db87ba93fe01141a606650016016600d8611853f087435d02d18d8a06a43260319991b1f9240607a80db227684df893f04f51114062019688b02fc45f94c2017e3309c5f906fd8db432a26564bf380e301a4134c27b000c10b664fcca19382⟩,
⟨850,0x358d9a2125889044221d0e003c01b40c105d02a014009904381e40c005a02c80e802200a,46,0x9ff008a276a332800b141c006c308c29f8b860b4658c06c50f751ef62e047800f011efe0d486fd995132b25f94bf380e301a40cb40c4085b09a664fcca18c981ea04ed03198db2001830489bf1382310213d893f04f5⟩,
⟨878,0x3757b50d91e9bb3a024b079036019e0cd06483181820b1054026412c08703881a0088028,36,0x23f24ff898992272a5e3dd89da88550fb2063881a925f1d220990b3811c823aa5a60007800c30fc63207e485cb0c665cf89da161d26fc6204c3d988830f83f6880c1959⟩,
⟨1082,0xdd583f80f2071034013c060011,2,0x4a784e4⟩,
⟨878,0x34dd9d012583f816209904382000f2060,60,0x1d0225584a504e219900db8680843a1ef8398075d1844099e64b4c9f81011ea465587880dfa2748038cbf39959274a13d80060efa1b34308c69b1175217c35cc6c50db527040d4870b01af024262e4c3f987d30f861ec7ed0db220303d40b9f05cb0c662c28b0e8dd3326403346c9038e⟩,
⟨1106,0x1b23d2005c01820b104001c80e206802780c0050011,8,0x11ee205c74089191a1c25604ac84e4⟩,
⟨878,0x1a6ece8092c16209904382000f2060,57,0xa191588208879310ba21763404229036e217c35a46b98d361b1439806da8eba30886144267992d327e04046fd0f5201c65f9ccac93a509ec003077d0d9a06a438580d798b930fe61f4c3e187b1fb436c880c0f502e7c172c3198b0a2c3a64c81c71382019a36486e98121⟩,
⟨1172,0x34dd9d012583f819a0b004c821c0f2060,64,0x1044247c53417761d5e5d84b3811d52d303ff4c640fc926fc62a8cab0f102748038cbf3995916e04ed06090f7c22e8340421d04cf325a3ae877d13a509ec64fc0808dfa1b340d4870b01af024262e4c3f987d30f861ec7ed0db220305cf82e5863316145874c99038e1b24374c0060f521cc04e080668f50⟩,
⟨1172,0x1a6ece8092c1fc09904382000f2060,47,0x3a044ab094a09c4332024a0f7c1cc03ae8c221959274a13d82678efa325a64fc0808dfa1b340d4870b01af024262e4c3f987d30f861ec7ed0db220303d40b9f05cb0c662c28b0e9932071c4e080668d921ba600307a9036e⟩,
⟨878,0xd37674049609904382000f2060,48,0x77202200c4881a1eec54bca1b8b6f09280db89da0c1226fc64ec267992d01c65f9ccac93a509ec003077d0d9a06a438580d798b930fe61f4c3e187b1fb436c880c0f502e7c172c3198b0a2c3a64c81c71382019a36486e98121⟩,
⟨850,0x69bb3a024b04c821c0f2060,68,0x4403a44664177327fc4bd08fc931328de489cacd13b5279456f0a0e0b862c603dd87be0b811e003c047bf836e32ac64fc75d0f1002023be8cac8dfa1b344e949d203521cc038587a913b4001830489bf13823264374cb0e8b0a0b9618ccb9f187d310261ecc44187c317261fc7ed0db220303d4027b01af024203346c9038e⟩,
⟨289,0x34dd9d0125826410e079,51,0x40047680d2c19940344445048f018a216c2698eea0ec82ba4bf397b61b4864fccac8dbb32863be477f0efa1a821eb87340d771abe0d4827b04f5035e0484c640fc92e7c172c585161d1ba60e389da06331b64364800610181ea04df89c100cd⟩,
⟨431,0xd37092c1620a804c821c0f2060,81,0x13fe2cb0114cad2958f24b627e44fd911d1eec3320ae387d904403a907408a0b0f8a0658a9609042a2262a892f987b04c843cc85f11751ae6648477d0db51f922ba8ac611b516123748b0e080f00da11940d607c205ec03589498d8a13623d48c9b13b41b64364880c0f50001e4df8c9c0e6032ac3c406fd0e5c031007ac452800c2fce6564ca88e5f328664fcc9c93821114216409080cd⟩,
⟨850,0xd37092c15009904381e40c0011,40,0x15e635d86bc0f7f1a964d947ea0160160019900d600e401b413d47a919360c7a36c86c910181ea04df872e018803d6229400617e732b2654472f9943327e64e49c1088a10b2048406681af⟩,
⟨878,0x6bd34dd9fe125872036c0fd067833417e0a804c824010e07f03c81c40c0030,56,0x27e4114ca3a141a30f827e450590f3217c5dd84738a682e0c5d8447b81fe1d383a50b3796700ab647548ed169822e836c86c910181ea04df8cab0f101bf439700f581af06a401b417b080f0f8422940c4000c2fce6564ca88e5f328664fcc9c9382019a222842c8121⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨878,0x6bd34dc24b10e83f81fa0da06682a013208703c81c40c0030,55,0x3c9888e8a8e1ae6352c5978d1027a834041b718aa1cc06144c308f7f26ca6320c768fc91ef82d1ca1a993b15d42c24232906027683f4c1a9193628603f5072e10181ea036c86c901af03d6229400617e732b2654472f9943327e64e49c1088a10b204849bf00cd⟩,
⟨878,0x35e9a6e12583f81fa0da06682a013208703c81c40c0030,34,0x989845321503f40c3d836e20c04ed01a90fd328603f5072e10181ea036c86c901af03d6229400617e732b2654472f9943327e64e49c1088a10b204849bf00cd⟩,
⟨1172,0x364608003f81e40e40710340134060005,7,0x3aa4740894d04406110cac9951⟩,
⟨850,0x69b84960fe078036815009904381e40c0030,45,0xdd21b6a11941b7106019901250ba88f7c1ea464d87300dfa06a43be87e98f7f26ca64ac7e494301fa839700d790181ea007ac452800c2fce6564ca88e5f328664fcc9c9382111421640908db21b244ed09bf00cd⟩,
⟨850,0x34dc24b078036815009904381e40c0030,40,0x11c0140c1dc8f2216fc3dd8b1e143706a4018003282f60c7a30480c40efa26ca06bc7ea0e5c03d6229400617e732b2654472f9943327e64e49c1088a10b2048480c0f5026fc03346d90d92⟩,
⟨850,0x1a6e12583c01b40a804c821c0f2060,47,0x3df0b320b2c158a35d86bc0d011a8242100b006650cc8269043a83521efe4d947ea0fd30c7a4ed06d90d9220303d409bf0e601cb861840c401eb114a0030bf3995932a2222842c81af1df4397cca1993f327204849c100cd⟩,
⟨878,0x1b50d91eb233fd9d106f03701b00ca05c02c0140099048821c0fe07903901c40d0030,24,0x11ee239c748921a2ce032ec6618ed612c43440c698cf12512332007684941e023d40006193f32726110cac9951⟩,
⟨1175,0x12584001b00d006082e81600a004c8244110087,10,0x8c9103330ea46acc5c8b66286830489bf1051⟩,
⟨1210,0x1a9b12583fc1b00c105d02c0140099048821c10007903881a00c004401c00c004e024,18,0x740880d0fb22b147bb1664092e03b400610181ea039806fd195932a2397cca19382⟩,
⟨850,0xd37092c1e00a804c821c0f2060,52,0x6a23dd824b8f001efe12e87be036e00da64ec3e102f615d421d40d60b0827ba19f49ec93de06a43be8c9b063d276836c86c910181ea04df873019561e2037e872e018803d6229400617e732b2654472f9943327e64e49c1088a10b2048406681af⟩,
⟨431,0x69b84960a804c821c0f2060,41,0xe032dbe28407be0f762d385a6853716612cc043c89b28fd4035841507708f0906a406bc0f588a5111421646d90d92001840607a8137e1cb837e8bf3995932a2397cca1993f327204849c100cd⟩,
⟨850,0xd91892c1e40d806b83501820bb054828013208703c81d00d0037,15,0x285874f8f7f201a50f487990e920304df8a750f500cfa18f49da0a19⟩,
⟨878,0x36a1b23d646a6c1e40da06c031815209904b021c10007903a01c40d0037,16,0x1ffa46b8664113b04403a9050b0a6900184060c28995932a253a87a80a19⟩,
⟨1210,0xd9183f41e40da06c035c19a0c905c02a4132087,12,0x2db64580bb0913b223e46b8c400ffd203053a88ba90be⟩,
⟨850,0x69b84960b104c821c0f2060,88,0x138c26cc88781670fde648434287fd2c563b5820c0417080e234c7488e81078c025c0e302200112138866404ba1eec3c006d6036e28841efc1a910be22ea35786118d691ad635cc69b0db514323ae86e7045313d23be89e7867b0cfa19e49e69616160e2e30949885d1b1426c4c9b063d276836c86c9000c18244df873019561e2037e8bdb17d02fe26044cac9951119a53a80d78e5c1cbe650cc9f993902424e080668f50⟩,
⟨878,0x36a1b2308083040f2072038814006e030,11,0x25585340f7c2cc8248475d184432b265447bf8a19⟩,
⟨241,0x69b84960da04c821c0f2060,51,0x29dc87e113a2b585984b0c0efa06dc108c04b93cb132a27a49aa944408ce1efc69a80f1220a38547a90c98326c4ed06d90d9200185ed8cac995129d462a8c40989f22a20d4872f99561e2037e872e1943327e64e4090938226fc03347a801af⟩,
⟨495,0xd37092c14009904381e40e2060,38,0x1b704ee0990282cad6045315b443440f78db21b243048ca899561e2053a8a5a835226fc06bc7a80e5c280c50a09f093b4161003c4c9b0eba1bf4397cca1993f327204849c100cd⟩,
⟨1210,0x1a6ece8892c1f40e806c030415209904382000e206803000d8060011,11,0x56f025f09e91416284072f8dfa2704650cc9f9939⟩,
⟨495,0xd37092c13208704001e40e2060,51,0x332027116db06dc58985ad1630158a29a850c84ba18243980ca8992126f061fcc5193e127ba4ed07408e9f22ca5c3ca75115106a46558788137e035e36c86c90f501cb83ae86fd0e5f328664fcc9c93820990119c0f780cd161003c4c9b0121⟩,
⟨495,0x69b849609904381e40e2060,34,0x7bb0b5a1e003dfc0f78c1232a264849bc14ea1b643648c3f98a322a20d4872f99561e2037e872e1943327e64e4090938226fc03347a801af27c24f7407893b4⟩,
⟨1210,0xdd5e9bb3a21c007883941b80c105d02c01520a004d826410e079034016408003a,7,0x59845378a0b15b42e146d7937e⟩,
⟨1270,0x1a6e125840013208704001e40d0060,47,0x28403bc96c71eec5b7c6640b5a22d0556c0060c121cc06544c4f98c8321264849bc14ea1b643648c3f98a322a20d48cab0f101bf439709bf0f50035e4f8433e863d27ba03c49da0efa03de397cca1993f327204849c100cd⟩,
⟨1484,0x3757a6ece884041e20e806c03041520a104c821c0f2068,3,0x27a45371444⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1210,0x69b849609904381e40d0060,56,0x17203df0ad60f482d8e3dd8b6f84f616b445a0aad85cc09743048ca894b5313e6320c849921324e4de0c3f98a327c24f7833e863d27ba4ed0584193622ca5c3c07894ea22a20d48cab0f101bf44df80d78db21b243d4072e0efa03de397cca1993f327204849c100cd⟩,
⟨1270,0x1a6ece888b438013607883041600a9050026411008703b0164080026,12,0x168e2df82aa931d0b06282c97511ab1b5e36c89bf187f⟩,
⟨1484,0xd37674449622110e84001f40f207883a01ca0d806483041740b00548270132087,19,0x4c745c590ab2a9656b0a8716c724145b7c90911682ab63048c64190926f061a4a371054⟩,
⟨1856,0xe403c41d00e506c0334192087,3,0x45c8b38169a⟩,
⟨241,0x34dc24b04c821c0f2060,80,0xdae2cbc3208d360d582c4458b88f211ec239c905121219901d007be0f7613d25984b3014440b9813d84058ea71b4e36a06d484ba20a83be80f78e8132763a7c5751165161019f49f094061ba25c3c07898693190628cc50189f26f04544a5a835229d406bcc30985b2fe26558cac8f1032a237e872f8e5c1cc064d831e93b41b64364880c0f5018244df89c100cd328664fcc9c8121⟩,
⟨431,0xd9169b84960b104c821c0f2029,31,0x5f9c068995911784e94ac6068508ca3c4032a86b01ba43c6c6cb9795326c18f49da0d9200184e08ca31943327e64e409080f1111426c494980cd⟩,
⟨431,0x69b84960b104c821c0f2029,72,0x2b923df09968b39215e630c403132b217a62bc8ed11742b58284088d8d0109d63480b4d080f055e00d078a0f1319900d2c19680d51b3003142328dce17e41eacb0e13cf0cf619f433c93cb279a368858398612fce5ed8ac619591df465440d79293136264d81c7063d276836c880c0f5026fc0334c9f9939024236846c90e6801e222280c4000c⟩,
⟨495,0x34dd9d112584a012006802d80e0052005,5,0xd108ca21e86e91936⟩,
⟨850,0xd9169b84960f004c821c0f2029,57,0xb3914e23df05a38b6f16fc4160c3e987b21da56b05080f572dbe421083001ef30c25f9ccac8ef811784e947a913b4001830489c119461b4239a044506740cec18f47880f1b1fa650c00d78fd41b9664d8bca8dd11b2e650cc9f9939024203c480c0f501b6436489bf00cd⟩,
⟨1210,0x3755a6ece8892c2020f106082a0120079038016c06e005,11,0x22200f799551d70651cca31943327e64e44450859⟩,
⟨850,0x6c8b4dc24b054026410e079,56,0xffc234c1a58a2a03865f9c7be0f7632b212e85080f572dbe3320b4e169a08ca21e888d96612cc042841a90fc926ca50c07ea06650cec372c6e90dd11b2e5e54ca49936071c18f49da0db21b2440607a8137e019a650cc9f99391cd003c44450188001806bc42c8121⟩,
⟨491,0x1a6e12583c81b40a804c821c0f2068,38,0x747822219903df05628f762d345984b300d9821e44d947ea01ef03d6003080c137e327e64e4bf3995932a241505f90da111143d406d90d921df40d4873400f1035e216409080cd⟩,
⟨1210,0x1a6e12583c81b40a8050026410e079,46,0x48d08d31bcc23c85768d0c1ef22c4068096df19903df07bb169c2d345984b3010f226ca3f506d910181ea04df8066993f327206bc77d185b30c26564ca88bf21b4236484450e6801e2230078a08b603d621640908352⟩,
⟨491,0xd37092c1e40da054026410e079,57,0x29a0110108c4698261217a1fc8c6195ac142040048ba0cad1a023410664080f055e03141a5832d16081668233935b26be1efc25d0f14118022d80f59936071c18cc6d910181ea0003c066993f3272062000617b62fce6564ca88bf21b423648445085902420d4873400f1⟩,
⟨491,0x69b84960f2054026410e079,64,0x206e241013090bd0fe4630cad60a10200245d06568d011a08332040782af1e2803141a5832d095e22d82328aea1ab206b03d60b082e7819f4b8d970f03d641505f91936071c18f49da0db220303d4000780cd327064fcc9c8da11abe36484450188001806bc42c81211df439a007897b62fce6564ca88352⟩,
⟨431,0x34dc24b054026410e079,39,0x3df887696612cc061f424b8fb825ac07bc6e58ec81b443654b9d01eb2fce656477d195106a406bc44508591ea464d89da0db2001840607a800cd328664fcc9c81211b42364873400f1⟩,
⟨491,0x1a6ece8892c1820b105482640ac054,15,0x37386a0867b0cf22e3042e99360c7a4ed06091382328664fcc9c88cd⟩,
⟨850,0x1ac7cdd092c1e00c906082c015209904381c00ac054,10,0x86c0dcb1ba253b46a08ef327484df89c11946⟩,
⟨1175,0x69b84960f206d026410e079,45,0x10fc227429dcad6124e13d24f2caa716182d385984a22135526be446c88210d81ea44ed082a18aa30da6204c4f8fe720304df89bc0db229ce0d480f58e681aee357c0788d92328664fcc9c8121019a64d87a801af⟩,
⟨1175,0x34dc24b079026410e079,60,0xdca1d483608cda306213847be02391eec656466416612cc065443a005cc08ca36688b28d590f585cf033e93e128505018b8d8dd12e1e125cc50189f1fce18f49da000c20304df89c10da120a863209bc14e706a439a0ca1993f327264d87a801eb1aee357c0788121019a06bc6d90d92⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨205,0x1a6e125826410e079,30,0x8d590c31fc4372c8ef0da21b2a125cc6418c026f0539c1a901eb035e39a06bb8d5f01e2650cc9f993902424df806690181ea064d86d90d92⟩,
⟨241,0x69b84960c104c81e40c0029,36,0x1d021f7418482f6095e11208f28346236822946fc0e041ea03e947d38b09326464c4445137e0b9418ccbf3995932a236689c10dd232603ea0c9b0d92328664fc7d500cd⟩,
⟨241,0x34dc24b06082640f2029,69,0x34b100c1f8859c8b191e2822d85378a712b5828407be0f7609d6347c690160a2cc2598015804af1f280d1822c158c236835046ca8d771abe36843cf80f130c2616cbf397b632b26544ca80d9a0b944e089bf0f521ea00e38c9986331b6436487d28fa71f4264687d3161c1ba42c24c9b1943327e3ea8c99193132603ea0066888a⟩,
⟨289,0x6c8b37424b06c032414009904882180c0056,30,0x9fe96752cfe4f948ea91a01c964cf49a213461ad635cc96a8d421b7638147d098bb318663b86e919301f50650cc9f8faa23564794c3d8fa2⟩,
⟨431,0x1a6e12583c81e00b105402640f2060,59,0x23c049688d3100a2a3843507e60b463a04561886d30a25fe4bf38be732b23be8ca8812114164dec98e11b42516479493b08c71ea432607a806331b6436487d38fa131503e98c3d8fa231083e946e90aea2c382c24c9b1938326464c4c980fa8111426345ce00f1107e3ea40668d8a⟩,
⟨491,0x1a6e12583f018009004301e4060029,25,0x71a2fea300cbf197e7069a655446119470e4c3d481c71930328c650cc9f8faa11141190c99878e17383ea47d41936⟩,
⟨845,0x337424b07e83c81e20e106482e8132086,2,0xbaa8f93⟩,
⟨431,0xd37092c1e40b105402640f2060,21,0x34d03d612403c70464259406bc7a81933326c5870c99193132603ea04c68b9c01e220fc7d480cd⟩,
⟨458,0x6f5f647a6ece883cc16c07903a01c40d004402080e8060029,11,0x9d43f30000142c07281868a0b071c2228bf38be7⟩,
⟨431,0x69b84960b105402640f2060,54,0x3c7937b03941c685f38ee22594119025597f92fce65646118d6926ac5d906a50ec82f2a3970bbc97711e3006bc6c50f5032664ed06d90d9230f63e88c420fa52c382c24ca1993f1f5464c8c988dbc1ba464c07d40fa1326c22284c68b9c01e220fc7d480cd⟩,
⟨412,0x69bb29224b078030015009003c8104060029,18,0xbfb17e40e340d305f3819c0f1c11901c71933161264d844508c71ea464c8c989930⟩,
⟨289,0xd9166e84960d806482d81600a004c824410c060,15,0x49607c811921b164b540908e05276861c4c3c0fa323564794c3d8fa2⟩,
⟨289,0xd37092c1e00b905402640f2060,51,0x23c049688d3100a2b1043507e61d383a04561886d30a25fe4bf38be732b23be8ca8812114164dec98e0f501b643648c3d8fa215d42c24c9c088a035e231c7a9193232624a2c0ce098d17383ea4078883f1f4264d8c420fa52c3864c07d400cd⟩,
⟨289,0x69b84960f005402640f2060,38,0x99e045127ca4b5477d13131cb846e08d291b5024246ac94591e509ea06707a80db21b243e84c9b187b1f4462107d2961c32603ea0ca1993f1f5426345ce00f1107e3ea406681af⟩,
⟨412,0xd37092c1e40f10540264120079,17,0x34d092007ac3c704641ea064ccc9b161c32603ea04c68b9c01e220fc7d480cd⟩,
⟨458,0xcdd092c1e40d8068032418e0b00500264122086,18,0x7c8125826f64d108c911b423564ed07d28fa732603ea0c38987b1f4461e07d191e5⟩,
⟨412,0x69b84960f205402640f2060,23,0x4a2c0e511a125ac47940ce16b41ea036c86c90fa71f4264d8c618fa231083e94b0e19301f5003340d78121⟩,
⟨289,0x34dc24b05402640f2060,53,0x11a526264dec9f28f9024b046488d591e508c812acbf399592d404d58bb20e5c2ef25dc4b90819c024206bc7a81933276836c86c90fa130e261ec7d118781f4662107d2961c161264d8ca1993f1f5464c8c9899301f5022284c68b9c01e220fc7d480cd⟩,
⟨241,0x1a6e12582a0132079,19,0x5fe4cac871a17ca2f783cf8121131a2e70078888a107e3d487d49932326264c07d400cd⟩,
⟨289,0x34dc24b0780284132079,30,0xbfc99590e344e945e48acc09844d585b884570b941efc9da06331f4262107d2961c1ba42c24c9b1932326264c07d41946328664fc7d500cd⟩,
⟨289,0x34dc24b07802640f2060,51,0x4ae4228878e09725a8438d0a0b2b585fe499e097017ce65645b693e527043be8ca89313263a2b2872e1793237046ac8d28f92024236c86c90fa531723e98c3d8fa2328664fc7d5193232622ba8b0e0b0932603ea0066993626f447b00788f50⟩,
⟨289,0x1a6e12582640f2060,31,0x39709ab0f81235e539ca628121276836c86c90fa1326c628c7d3187b1f4462107d2961c328664fc7d51932326264c07d400cd26f447b00788f50⟩,
⟨205,0xd37092c132079,25,0x14c51f0435046cb8d951aee357c73a812123d84de8078993232863748b0e1931327e64c07d50fa8019a36487a81936⟩,
⟨210,0xd3667404960f007002a013009003c8180060005,15,0x18680a6822611600528069085b1ba65cf830085c81cc61194c989932⟩,
⟨210,0x67404960f007002a013009003c8180060005,17,0x19592f8665440260e5f0c44650cc9f80d200c211943de8dd3326218042e41932⟩,
⟨241,0x69bb3a024b07803801820b105401e40c0005,11,0x397cca1814a327e213896780d213621720c9900cd⟩,
⟨289,0xd3667404960b104801e40e20540148080032005,27,0x218508001309da306417284781e285ed0be097fa1a745f94bf117e101c632607a809b11b14374c087806108ca64c4c990188⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨412,0x1ac6d3767404960f207803841b00b805882a0140090044021c0f2059,64,0x27fa33288fc808907ce4c6c14d09d5276a15a8207835401821b9c0178b280a4c3c50c461886315e3c40802080f0b0634d445e0da91da0064008c82e506b85f9cbe197b632b23be4090861a1ea00e38c9999360c7a4ed04d8961d2e7c1804087927d0f7a018423299310b9064c8066818810b664fcca1800c⟩,
⟨412,0xd6369bb3a024b07903c01c20d805c02c41500a0048022010e079,19,0x656476697c3029a01300ce085b327e650c7a906010f7a0184232993100181720c9900cd⟩,
⟨431,0x6b1f3a024b07802600f206001800a4022005,9,0x17e42f80035007788bb029418042e41932⟩,
⟨458,0x6c8b58f9d012583c01c20d8054028013009004381e40c0030,57,0xbc1a0813b465695ac0d8643088600e232dae5c705720f751ef63c007928f2619902ab4556004908f03be4768984f2f666148cac97c12f805ef4be191751ad203bc9a60d4d0c4665247a90f501ba62c28b9f060124fc49f43de80610b9064fc42d81af08ca64c4c99000c⟩,
⟨491,0x6eaf4819d013f092c3340f207083601a00cf06683041700b705882a014009e04c02400e206803000a002e005,41,0x15bc09e264585c3120131dc62e8a960e2f1c6220687af008807ce32b4173029a27fa4fdc508040f276a07a0361863d27683048b0e973e32761ef403097c308f05ed8cac846532621720c9909b1⟩,
⟨845,0x36fdb2308b03841b00d0067830416e09f04381800ac017,7,0x2a201290e180dce003c0061956⟩,
⟨491,0x6dfb647a40ce809f849611607903841b00d006783341820b805b82c41500a004c024010e0710340180050017,28,0x1c983d789fe98ee195a0b9834c188114201a780f581e80d860d346c507bd00c20030be184782f6c6564ca8846532621720c9909b1⟩,
⟨491,0x1b23d63e9bb3a024b07903841b00c105c02c41500a0048021c10007903881a00c0028,60,0x166e29c47be0418082e387c14d0241206a1ae404301e8018229b441101eb1a023410bde182a2f58114869f8d3c1e202b080078d8a1ba664b4ca8184430a2618466404780c3403b82c181190c02012408117c31ea41ef4030846500181720066993f10b63d40bdb195932a264c4c9909b1⟩,
⟨845,0xdd5e9bb3a00e106c034019a0c105c02a014009804802040f20710300100050005,17,0x82203d056f0a0e0b86317463cc72616d72c603dd87be0f001e023dfcbe19959⟩,
⟨850,0xce8092c23011004f026012007a03880c002e005,12,0x9da0fa0508040f03d01b0c31e99300f7a1194c989932⟩,
⟨1096,0x6eac1f808003d01d00d801d,3,0x2c783538f76⟩,
⟨412,0xd3767404960f207803601820b805882a0140090044021c0f2060,58,0xb2e8e2f0890340469702a0054a021c34306e706a463c4c6318861e28351c8020eba1b4e3b400f5834d009218686640102023203b823c17c32f6c656477d1951039464fc42d81af0338018423287bd1ea43d409da09b11b143048c97161d2e7c64c430085c832640334078800c⟩,
⟨412,0x69bb3a024b07903c01b00c105c02c41500a0044021c0f2060,36,0x7be004cbe08c2c2fca5f888ea82f622ea3b409a6062332864010c64014a03100cbcc9f92d5259a2138967819c1ea00e384d88dd32e7c180408785c832640334078800c⟩,
⟨289,0x6eab4d99d012583c01620a804c02400f2005,12,0xc3405340908ecd1df23d4830085c8326449f43de885b⟩,
⟨1105,0x6b1b4dd9d012583c81e00d806082c41500a605002581200790300044010005,57,0x18f313e238dc9fe965e19943df004483e716720a6834c056a081e0d50060869e005e2ca02910f141e200ad845e0da81b52064006980e302322af81ae18612fce5f0cbdb19590242062042d993f32863d401c71933326c18f44d88d8a0c02043c2e4193201e249f43de80cd⟩,
⟨412,0x34dd9d012583c81e00d806082e01620a8050021c0f2060,52,0x2cba386022415ac1a0234b827682a0054a021c34306e706a43c5075d0da703d60d34664011901dc11e002497c32f6c6564c9f8efa32a2216c8fa01ca035e11443de8462202c405480d034603383d487a809b1182464c430085c832640334078800c⟩,
⟨491,0x6b1b4dd9d012583c81e00d806082c41500a004801e40c0005,23,0x1144407858303200464bf397c332b2048442d993f328664ccc9b09b10c021ef4030846532621720c9900cd⟩,
⟨412,0x34dd9d012583c81e00d806082c41500a0048021c0f2060,46,0xc49123d1c7850847af04231a0213b414d02a0054a160c664008603d0040808c847805cc5f0cbdb1959327e3be8ca8882210b607280d781eb00c211943de8f52136264c430085c832640334078800c2b1056b0ad7819c⟩,
⟨241,0x1a6ece8092c1e40f006c03041620a8050021c0f2060,37,0x3df00265f0461617e52fc4475417b11751da04d303119943200863200a50188065e64fc96a92cd202a2138967819c01e2043c30085c82e7c374cc990f50071c033400609b1⟩,
⟨412,0x3591a6ecff674441211007903841b40d806b83241620a004d826012008804381c40c004c02200e805202000d8060028011,42,0x8198e2319f65dd8bba175a2cfe400465c18cf318a6350c6498ef31e063b872596e31a021390a9613fd0060239c2c5058601100f9c0598013031001242e3806b326664d800609b122ea3320c9f9939⟩,
⟨412,0x69bb3a224b07903601620a0048022010e07903881a00c00550148080030011,54,0x71798f1310c34047bf98c631900a8055691d50126308c616019c0c7a4ed0bf1184e2fc8171802485c72f68397c8ba85ab328616c0ca899592fce5f047a80d69022664ec57505c20b3e332001a97e505ec0620c9f9939061801acc9999360018033444509b1⟩,
⟨491,0x1ac8d3767fb3a220908803841b40d806b83241620a004d826012008904381c40c004c02200e805202000d8060028011,37,0x176a2ce033c065c18cf31a86324c7798ee1c46392cb718d0109c854b09fe803011ce16282c3008807ce02cc00981880092171c0359933326c00304d89175199064fcc9c9016⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨412,0x1a6ece8892c1e40d805882a014009004381e40e20680300080030011,59,0x33305080f751ef634105350f001e4a0a807458aad1558024c1030c2303d60670c9d8035022635a45750d4d0b5617182e105b00b3e3d4031e93b4329c651818617e22f825ed0bf2984e2fc8397cca89955328e6564bf382f600d664ccc9b00cd136222280c4000c10b2650cc9f9939⟩,
⟨491,0x12582000f407903901c40d003001780a40400190088034010005,22,0x74e0e7b15880aa02c1012e09da0f3406317e12f686100bf1984e2fc80accbe097e505ec0620087888a⟩,
⟨845,0x4001fa0ec070836019a0c90500274118060,3,0x480471b93fd⟩,
⟨1105,0x1a6ece8892c1b00d006683041700b105001e40e206803000a40400190088034010005,50,0xc5d0b8631e650707260dce2dae0d347ba8f7b1e003c047bf81eb2a58239c46988e001100f9c7a80c12329c651878e0e5f0cec64ec57506850caa1ac0c9b06650c4602a0be097e5328664fcc9c995132b25f9c17b09b11114062031e93b4⟩,
⟨1168,0xda76b23537976125886041214608804381b00d006482c412008804381e80e2068012008003c01700a0044018008,28,0x1f5c630c75191d50fdc45d02c115ac1858105420c042304b83404276824100260a6815002a51930003c00609b11b146518ca18583⟩,
⟨1105,0xd3767444960d806803041700b105001e40e206803000a40400190088034010005,8,0x19901144044993f32720c3044509b1⟩,
⟨1105,0x34dd9d112583c81b00c105c02c41500a0048021c0f20710340180040011,66,0x34605151e0015e04b10e9c2b5823a86148c18083013b4271024100260a68152845104a4012432a86760d60374830d062301500acc087819c19303d4031e93b4001e3628609030c2fc85ea8bdb97e12ff45f88be097b42fca6100bf18e5f32a26564bf382f600d664ccc9b00cd136222280c4000c10b2650cc9f9939⟩,
⟨1175,0x1a6ecff67441b00cd06483041620a004d82600e8071034018007403801480840360180088034010005,35,0xd34b2e8f751d321f4c73d82a82a58193c47388d30b1416181e50088010e024c1f39933326c6538ca317e12fc43c7072f995132b25f9c17b09b10310650cc9f9939⟩,
⟨1175,0x69bb3a224b06d03601820ba05882a014008703c81c40d00600108060022008,58,0x71190c22dae5c705058f751ef629a87800f251e4c3a2c5568aac040c308c00984972d32332001a81131ad264ec8ba8d4d15d416ac2d8059f1ea064d831e93b4019a6538ca3030c2fc45f04bf2984e2fc8397cca89955328e6564bf382f6136222280c4000c10b2650cc9f9939⟩,
⟨1210,0x1ac712584a41b40a804c01e40b40380120078038014,13,0x5150cc22bb46b4863f1a9a18f4bf117c42fc26544cac97e7⟩,
⟨1265,0x92c42020910285c010007a03c81c80e2068028013008003001780b00520240108070032014,13,0x68c09f83a646568e7b1a08246c48a891912b02564445184e⟩,
⟨1270,0x37adac8d3767fb3a224b108082440a17006c03041700b105001e40e2068030016c05202100c804401a005,44,0x170c62e8a0e18f31b9c39301a696d71eea3dec7800f011efe13c4a9608e711a62380b4c8cc807a4022004483e71ea064d84d88c1203106538ca30f1c1cbe6544cac9943327e64e408784700cec199431e93b4⟩,
⟨1276,0x34dc24b106082440a17804001e80f207403881b00d005c02000c00520240108064028011,13,0x6b50d1613f05a284ed1bac2b104ac088a30ac61002388470⟩,
⟨1276,0x6f5b591a9bd37092c41820910285e01b00c105c02c414007903881a00c005b02601140520240108064028011,41,0x34d244e54b06e713ca28382e18c5d18ee31e63930b6b96301eea3dec7800f011efe13f06148e9c2d3230606640c981ea064d89da09b118246538ca317fa1cbe6544cac99431ac619d8339863d⟩,
⟨1105,0x1a6ece8892c1e40d806082e01620a8050024010e07903881a00c0011,68,0x14d428403f70f5704b8341020a840a11a623d4611095704963a2c14e020509c413f000984f632762ba83328676097411c0238810f092e1ee83dd845119303d4031e93b4001e3628ca3030c2fc45f98bd517fc2fc25ed0bf298402fc66138bf21955328e6564bf382f600d664ccc9b00cd136222280c4000c10b2650cc9f9939⟩,
⟨412,0x1a6ece889984960f206c02c41500a0048021c0f20710340180040011,33,0x8d3011000ac15284ed0cca19d83580dd20c4602a00ce063d2768650cc9f99392f825ed0bf2995132b25f9c17b006b326664d806689b1111406200060859⟩,
⟨970,0xd3767444cc24b108082440a17005881e80f207203881a00bc04a02000e805202100c804401a005,26,0x74a025e11c60ff84ab8f00123213c468208d3195a0f28044008919303d4000789b11b140620c0917fc3070043c23804ed⟩,
⟨1022,0x4cc24b0b805100f407103401500a004c024011406000f,7,0x255c2108c292dbe341060c0cad⟩,
⟨970,0xd3767444960f206c03041620a8050024010e07903881a00c0011,70,0x20508d304b823d43f709570fec29a81258e8b040a0ff814e0013079413b4332866e0cec19d06b184ba08e011c408784970f741eec0ce0a0b2b5856bc2288c981ea018f49da000f1b143048ca317e42fcc5ea8bfe17e12ff45f88bda17e530805f8c78e1955328e6564bf382f600d664ccc9b00cd136222280c4000c10b2650cc9f9939⟩,
⟨970,0x1a6e12583c81e00d806082c41500a0048021c0f2060,50,0x2305710aee29a832382520c36009c08a8132007a353431185c72e78374823283ca1e383be4ca8984e2f825edccac97e42fca5f84bf382f600d664ccc9b063d019a003c4d88d8a182422280c4000c118e21647a91946328664fcc9c80f1⟩,
⟨70,0xd37092c1e40f006c03041620a8050021c0f2060,49,0x460ae215dc535064704a4186c0138115026400f46a68623309c5f04bdb8dce2fc85f94bf08f1b0cf619e40a4014a065e4b2c96305bb09ea0f28ca188c7111464fc42c993901e230487a91936071c18f49da00cd001e00304d88d8a⟩,
⟨241,0x1a6ece8092c1e00d806002a014009004381e40c0030,13,0x1ca17a603482f40b63326c0030ca1993f0c681720c9900cd⟩,
⟨970,0x6b1f3a024b07802c415009803c80a4014005,31,0x15dc28a8252035c045401e8aac309c5f04bdb8d692fc85f94bf117e10c46353417b08bb02940cbc0c4000f136236286e9973e0c02043c2e41932⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1105,0xd3767404960c005402000f204101800a0010005,17,0x623007e6544bdf99592fea0b643748dd30c02650cc9f86340b9064c83cc00cd⟩,
⟨1136,0xd3767404960f006002a00f204101800a0010005,19,0xb04be1862332b23be86008be708a23d486e98601021e650cc9f86340b9064c83cc00cd⟩,
⟨1137,0xd3767404960f006002a010007902080c0050014,23,0x13dc2be06231b763b44ca8984d2f7e6564bfa97f90dd23d486e9973e0c02650cc9f86340b9064c83cc00cd⟩,
⟨241,0xd3767404960f006c03001620a8050021c0f2060,51,0x3b4030d91a01e4c631471198f00b0639346f104f72e3845d429898512f86188c6a6934c32b23be85f88c0117ce3dfc238806d08e04b54305079810560f2880a80f1328c650cc9f810f0c6818042e4173e1ba664c87a90f50071c033400609b1⟩,
⟨412,0xd37092c1e40f006c02c41500a0048021c0f2060,31,0x67009704440b201c786008ef92fea6564bf197e705ec01ac3c51933326c03344d88b9b1114062000608c710b23d48ca31943327e64e40788046⟩,
⟨1175,0x1a6ece884a41e00c004c01e4040018,10,0x2c80ef92fea6564bf197e7328c650cc9f9939⟩,
⟨1270,0x1a6ece8892c2500d806002a014009104381e40e20680300158088027010006002800c,68,0x1bd6388c1f690c204a0282c20a81962dae3dd41bd0cc804a63a6447b8cdf0b0c1f4c1cf8e7e0ce045d44068f26155a4b542d59949151c35a46041951309a5efcbe597b72fa25f6c69e19592fec5fd4bfa17f315861d982c80be71ea43d401c7063d2768003c5cd888a03102164006194e328c650cc9f99390b3e16c0c9b00cd⟩,
⟨1270,0x1a6e12583c81e00d805882a014008703c8180040018,68,0x2812552086110c02c6e388cbba17202dae3bc8b3a967f23aa4680c6298bd324462d0c7818ee31e63934b8e0bf11efe45d43b30d731ad61c98cac8dbb1a9a4b5477b8efa174213d8036806000ca1f0817b0497193026c46c50b9b1114062000608c710b23d48ca31943327e64e40788046202a06707a805b00b8417180669936⟩,
⟨680,0xd63e9b84960f006002a00f206802080c005202100c0040010005,40,0x1d160aa001308d80d94104432786e70b0c0f580098c23022635a454e19551a9a3004ca38ef932a26138bfa99592fc85f8cbf117e705ec3d4831e93b411140620ca305c80b6017180669936⟩,
⟨1276,0x6f5b69dac8d3767442fc17a0b8054029c14a0a303b01c20d8050027411807c03c81dc0e206803001780b40560260104074030017804001c006,24,0x1a3610007b38ae504bc112c48e89161d5c24d87bd9759069a32686640c981ea02f9c7ba994e328c650cc9f9939⟩,
⟨1276,0x6f5b69dac8d37674449617e0bd05c02a014e0a505182800e106c035c1800b1050024410e07903b81c40d0060014808403e018,43,0x45fcc3b103231b234044a7094709f8489ca9608e7125e23602e006ca0ca0104432786e70c7a003c00609b11b142228ca31943327e64e427a90150b9016c0c9d8aea0b3e1708c9b00cd17ce2e6c96a8f50⟩,
⟨1276,0xdeb6d3b591a6ece8892c2520e106c035c1800b1050024410e07903881a00c00550148084030014,33,0x9c10a04145449686a60b0c13f0547184e30805fd4c0e185230105ff0c09185c2fc85f8cbf297e22fc264d831e93b4019a26c4445018800182f9c5cd8d69⟩,
⟨1484,0x1bd6da76b234dd9d110604a01f00e106d03601ae0d006303001740b1050027410e08003881a00c003e01d00e005201f,39,0x2814c5998ae19785b8c71195c719904308751894d14165020913952c0fe81ffc0cb091e1eea239c469892f0d946100bfa8b9b329c6518ca1993f327264ec575080f0f8426c40c4000c⟩,
⟨1484,0x1bd6da76b234dd9d112584a01c20d806b83001620a0048821c0f207103401800aa044014808403e018,53,0xa05316662b865e16e31c4643085058196123c4860b6b8f7511a6332074c88f719be3b583ea0e8b101a3c98547184d0b98170032786e71ea418f4ca71946328664fcc9c859f0b841718066993617ce2e6c96a8d6922ea3d4040787c213620620006088a⟩,
⟨1276,0x1bd6da76b234dd9d112583c81c20d806b83001620a0048821c0f207103401800aa0440148084030014,35,0x48b0b3a967f22fe392c8ea9871200863ccc6418c004c209988601424205e1b042e6080f0f8413f000789b11114062000610150b901718066993625aa35ac8ba8f50⟩,
⟨1276,0x1baad3767444960f206c03001620a8050024410e07903881a00c0044010806002800c,67,0x2814c5998ae19785b8c71193fd0b141a98861092d1416489c3ff0196123c3b5866408e711a61f5c11003be1d162034793080f151c1f08c2897f92fce13f08ba8d731ad2655496a8dbb1a9a6524ca38c0832a23d487a8193313623628445018810b20030ca31943327e64e42d805c632762ba82cf85c2326c03345f38b9b⟩,
⟨1484,0xd6469bb3a224b0b805002500fd07c03d81c20d806b834018c0c0058828013008704001c40d006001c00a403e018,35,0x2814c5998ae19785b8c7118cc82184253450592272a581ffc0cb091e2810239c46985c00d941b9c5cd993f32721718c9d8aea0b3e1708c9b080f0f8426c40c4000c⟩,
⟨1675,0x1babd9169bb3a224b06c03001620a8050024410e07903881a00c0018,46,0x133112b218040bc36085cc023e3c985569175151c35a449b85ab1a9a397cca4800f328664fcc9c90151ea017202cf85b00b8c0334c9b0ac317ce2e6c7a917c32ff26110c28880f0f845f9ccac89b1031000304450859⟩,
⟨1676,0x6eac4cc24b07b03701b00d706302f016e0a6050027412c08c03f01f0098036,6,0xb7213382dbe27c46578f7c⟩,
⟨1892,0x19e0cd063029814009d04b0244110087,6,0xc38918c04c240c8007800c⟩,
⟨1676,0x6eaf53626612583f41ec0ec07003681b00d006303001780ba05b82b814c0a004f027412208c044021c0f806002d0158098036,15,0x502c4fd98b3315c32f03b20f7d0d1843089ff0d73199036d47301943⟩,
⟨1484,0x1ac8d3767444961700a004a01fa0f607903b01c20d806a034018c0c005882b814009d048823010e07903881a00c004c01b00a403e018,25,0x9de281645fcc5a18af30ec5d64b81034d0b9833207a9193f3272222880a8f500b841718066993617ce2e6c50586e7⟩,
⟨1935,0x4580e106f835c1800ba05b82b814c036,3,0x2814c5998ae⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨386,0x1a6e12583c81e00d805882a014008703c81c40c0018,96,0x2cea475465e18c7317e1e3cb718e2321845c5c2e614080d181b9c2c505860d4c24b491395270ffc247847388d322ec0ef874f8ea41d0220347930ed61a6a06085470d6b141625884a68961023e1f0c6af05a3034e1c8c446868b101e1f08c2898442ff25f9ccac84fc32ac3c405618be7193064cc31e93b41b1422280c410151ea036f02d805c632762ba82cf85c2326c0334032806000da0aa027b04f50338650cc9f9939118e3d485cd885901e201184d8800c⟩,
⟨1276,0xdd5e9bb3a224b07e83d81d80e407083601ae0d406803241800b105002601100870400180070029013808403e018,53,0x191d2c5062ac7ae89fa2cea4c8498e131b2d8247548fc8e4c16706348c6618c7317e622cc790f7c0f1e5b8cb8e0e232184282c91387ff0fe42478a0413f611ce234c2e006ca0ca0193c373863d17361718c9d8aea0b3e1708c9b17f930c265648ba880f⟩,
⟨1276,0xd3767444960f006c03501800b1050024410e08003c81d00e006002200a4042018,50,0x133112b218040bc36084fc1dac1f5c74f8e8b101a3c9808f8ac4113a003cca310150b903bd896a8ba119302e6c78d985122ea35cc6dd8efa0b60171806699361b143d4040787c22fce656477b9943327e64e44d881880018231c7a9088a⟩,
⟨386,0xd37092c1e40f006c02c41500a004381e40c0018,65,0x14092a90430886016371c465dd0bbb16d71de459d4b3f91d523406314c5e9922316863c0c7718f31c9a5c707bb0bf117dc3dfc27e11751ae635a46b58dbb1a9a4b5477b8efa1742060803682a809ec17182e105b0193064d8066800c136236285cd88c710b23d48ca31943327e64e4078804609ea40540ce0f50⟩,
⟨1270,0x69bb3a214008c045818008002b00e006002000c8050010006,4,0x4a41bf836282b3⟩,
⟨1276,0x1bd6d646a6c49617007083701b00d7068031814009604001e80f207703881a00c0030,17,0xcad1420251c5380d012dbe3decb71971c1c463c98ca7194632aa651ccac9943⟩,
⟨1484,0x1bd6da76c842fc17807e83841b00cd050027411808003d01e40ec07103401800bc038,11,0x5d641a68f7b2db6378c7480e8b1d382b107a8194e⟩,
⟨1276,0x1bd6d646a6c49617e0bc05c01fa0e106c035c19a0a004e824410e08003d01e40e20680300178070030,19,0x63c4c3a0e4b22fe4d1881984fc0b984860ca3101525aa6554ca39959328645d47a81408⟩,
⟨1276,0xdeb6b2353624b0bf05e02e00fd07083601ae0a004e824410e08003d01e40e20680300178070030,17,0xe4b31dc5b8cc6a0d01129c251c66404fc2810651896a8f5032aa651ccac9943⟩,
⟨1484,0x1a6ece883f41c20de06c034019a0ba058828013e0960488238110060,8,0x244e45fca871876232e63cc72596d7⟩,
⟨1276,0x37adac8d37674449617e0bc05c01fa0e106c035c1620a0048821c10007a03c81c40d006002f0104070021,36,0x293e48f4ad6133504cc62487ab98d631b234104a70947199017308601424205e1e4427e1175001e00304d89946202a4b547a81955328e6564ca1993f32721e54c9b00cd⟩,
⟨1675,0x369dac8cff674441217007e83701b00d506803241620a004e824410e08003881a0082024,21,0x8f5076423c0473922707ce45ec8190d01128e332098c93f8253826c4ca31943327e64e480a9714⟩,
⟨1973,0x1bd6d646a6c4962050bc05c01c20df058827c10007a03c81c40d0041,17,0xcad1420251c5190d012dbe3deca10942913623628ca7194632aa651ccac9943⟩,
⟨1484,0xd3767441fa0e106f03601aa0cd06482e81620a004f824410e060,11,0x475486185cc2cde405481798c531e0392cb8812d5⟩,
⟨70,0x69b84960f207803601620a8050021c0f2060,77,0x1223244e45fc2e6186c30ec63cc72587b5205e1e4434597102e0613f07ba866d0cec19d0c9d84ba15d417603ca879709ec65542ea86601802651c77c984e30805fd4c2b17b730b86564bf217e32fc45f84bf392d506000520305014a0bde0cbc0878182202a0670ca719463286231c0c4088a327e2e6c42c993901e201187a90f50326c0e3831e80cd001e00304d88d8a⟩,
⟨241,0x69bb3a024b07802c41500a104801e40c0005,16,0x794650c238193f16c618d0030944708ca03481c709b132621720c9900cd⟩,
⟨241,0x69bb3a024b07803601620a8050821c0f2060,13,0x82b029418286ff92b0255a03c42e4161d3264033400609b1⟩,
⟨386,0xd3767444960f005081e40c00300148060022005,10,0x24b85c901a803683df88c71ea4167cc9b00cd⟩,
⟨386,0x69bb3a224b07802a014207903000c0030005,18,0xcac876618102f245cd8430085e06082e305b01ea464d806687bf10b2650cc9f9939⟩,
⟨70,0x34dc24b07903c01b00b1054021c0f2060,38,0x60084f616c637286e78623007e5fd4be097b72fc65f94bf099591cbe05201ae014a065e043c0c11943118e2228c9f8859327203c43df80461ea464d81c700cd001e00304d88d8a⟩,
⟨241,0x34d99d012583c01620a804c01e40b0005,9,0x17c332b22af809092cf0c6818042e41932⟩,
⟨241,0x34dd9d012583c01b20b105401e40c0005,24,0x17ce11c421f844201dc5f0ccac8efa32a239541e51943327e03c408786010b905cf8c990f50071c03344d88db2⟩,
⟨289,0x34dd9d112583c01b20b103c8180052018,26,0x232834c258c5f9c5cd99591df42234ca88e550b8c17082cf85c71ea00e38c999936019a26c46d908c71ea4650cc9f9939⟩,
⟨70,0x1a6e12583c81e00b1054021c0f2060,29,0x797173604c896317c1029c19f4bf28e55029005280909943118e2228c9f8859327203c46d9004613623d487a819360c7a4ed0066800c⟩,
⟨241,0x6eab3a024b07803601820a804c024010e07903000c0052008,41,0xe182b58340c7bf835209da139069a8ac21e280b9408c8d3a309c5ed0be0861d0c345f90bf297e1029a038c7668ef91ea4374c300927d0f7a1194c98993f328607280a505c83264511c069000c⟩,
⟨241,0x34dd9d012583c81e00d806082a012008703c8180060029,65,0x4f222f42738b2f0cca1ef8022459c829a0ad4103c1aa00c1005e2ca02910f141e200ad840785831b5234d445e0da81da00d2c06980e302321cdc55f02e506b86184bf397c32f6c6564078993f32860728a23846501a41ef493e8f500c7a0118b0e973e326218040878c1203100cbc1c7014a00181720c9900cd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨289,0x37adbaad9167404962050bc04601e40f006c02c0140098048821c0f206803000a4040008,33,0x170930e45c407ba8f7b1c9a383c7260f001e023dfc7e10fb71584653896a82281a74350c113061a0264012c9da000c1ba65874b9f06010b9064c880a8f50⟩,
⟨412,0x67404962090bc04601300790340154052005,14,0x2bb85150a3a06b808a861b0c3435a45850601021e1720c990188⟩,
⟨289,0x3755a6cce8092c1e40f006c03041600a804c024410e07903000c0052008,43,0x155c5078b4716f62d307bf856615842aac4e38f131a7408bc7dc129725aa08980ce0121309c5f04bf617e42fca5f88bf097e702903b347a913b41ba65874b9f06011824052800605c8326440547a812ad⟩,
⟨970,0x1b2207803801b407903481800b4029,4,0x329422f06da0e63⟩,
⟨1276,0x36459d012583c81e00d8058028012208703c81a40c0029,9,0x10041f844b541e50ed01ba65cf880a8f50⟩,
⟨241,0x1a6ece8092c1e40f006c030415008703c8180060029,28,0x32860564c9f819c02426138be099592fc85f94bf117e7029013f095680f11b760528197838e001801186e9973e0b9064c80668c12⟩,
⟨289,0xdd5e9bb3a024b07083601a00cd06082c015009e04c02400e206001800a002e005,29,0x18f2317239305c00f5e27fa4fdcad782e60d302088508069e06a407a03618c12327421683de944700c21194c9885c832645ed8be19959⟩,
⟨1484,0x6c8f58e0f807903841b00d0060828013e07203881800b405602a00c00400170088030010006,24,0x1ef828ac70f86b9082e10601208a8804a460a4bdc17ab32ac34ec78818610b061b9c150042305345ed8cac9951⟩,
⟨289,0x34dd9d012583c81e00d806082a012008703c81a00c0030,49,0xe182b583dfc2768ac21e28173068082a0054a021c34306e7024218680248cc8023203b8081073708f06144be197b632b23be8ca880610394511c23280d20f7a3d487a8000f001801186e999310c021720c9900cd328664fc42d80f1⟩,
⟨1484,0x1b23ce8092c1fe0d806b830416009104381e40e206802c0154040019,38,0xb15163e2c0c648499a8b8416fe3f087dc0fb51bc42aa429885820b0601b427b82c127685874b9f010f0018304880a92ad156858c055506012f8645d47a80f260c366144cac9951⟩,
⟨1675,0x33a024b08c04001fe0d706082c012208703c8160032008,7,0x509436182dc007a003030092ad⟩,
⟨1973,0xd37674049610007f83f41e40dc06c03501a00c906303041600a804e824410e028,24,0x243459d442a901e2c4a4754aa8131c20086484c6298bd17082dfc7e10fb81f6a4ed0b0e973e182440549569630⟩,
⟨1484,0x69bb3a024b07903c01c00d806082a012208703c81a00c0028,49,0xe81044029a86640a1025a62aa43da86980c903788298806d0d16173030d91751ef86144be197061e0265646b58a9515682aa877d1951044a37e83110e5f1b6a39807a8063d008c374cb9f0601021e1720c9900cd0018650cc9f885b⟩,
⟨1996,0x1baad63e7404960f207803841b00c105802a013009104381e40d0060,47,0x3a643e98f753098614454e165d1efe38c4c40987121040638b3a8e902cfe30b08ea8d6922ea5c2ccaa8d4d0c464d3077b994732a200306e986010b9064c8ca71946317a63147dc161d276840107e112ad2e7c405496a8f50⟩,
⟨2004,0xdd5ec8b58f9d012587801c20d806803041500a004c01e40d0060,18,0x7be171c1e4a2ab4726861b1ad22acc6a686232698374cb9f06010b9064c8c289959⟩,
⟨2053,0x6eaf646150080838418208003c81c40d006001c00c0020005,18,0x4b10e991a0e112c747895b03a43df05628f762cbc597464c0f5030882b08c289959⟩,
⟨2105,0x2f008003c81a00aa019,4,0x155a18686b48601⟩,
⟨2053,0x6eaf647a9bd2067f44600f207083681b00c105d02c014009b048821c10007903881a00c005a02b0100060019,32,0x1eec1de4506140819902de49da8e31310261c49e40e0f1c9a39305a60805303034e841c862d15840030300994309ea4a5c7db92d5202a3d40c289959⟩,
⟨289,0x1a6ece8092c1e40f006c030415008703c81a00c0030,38,0x72218721eec3df07078f001e023dfc4028efa0fa81f301178fc21f6e3ee096a85cc255a40540908f50276800300230dd32c3a5cf8c9685c832640334609085a328664fc42d80f1⟩,
⟨210,0x35379d012583c01b00c1054026012008703c81a40c0030,47,0x3de87b60e1808902cf42be95ac1a0234b869784ed05400a9404386860dce0d4878a0eba1b4e36a40248efa01dc01840e514470232119406907bd1ea00030c9886010b9064c8ca719461da45ed8be1986132b23b447a91943⟩,
⟨458,0x358e0f007001e40d2060,4,0x1d743be86fd0e5f⟩,
⟨210,0xd3767404960f207803601820a804381e40c0030,17,0x10041f844b540e512ad202a03487680121328664fc42d80f11ea00334023173e⟩,
⟨241,0x1a6ecbb092c1e00e005402400c0031,7,0x650c72f993f1df4134c4d20465⟩,
⟨289,0xce8092c1e00e004c01e40e006803000a4010005,28,0x13a661182b8880d1e4a067017602b5155a2ab0c2897e72f8618686b48d5d32b2089877c8efa1ba65cf8300810f0b9064c87318188⟩,
⟨241,0x1a6ece8092c1e40f007003601820a804381e40d0060,35,0x9602b8880d05d8045430d82250c445f88bdf184c2fb8650c1bc193f10cc21a443f8121065e06202e600f1071c003c0060dd316145cf8c9886010b9064c806680d2⟩,
⟨1484,0x34dd9d012583c015009003c8180062005,16,0x1de5f0cca19959327e3be477d04d31348119493e99310c021720c9900cd⟩,
⟨2053,0x1baace8092c1e40f007083601600a004c024410e07903801a00c0008,40,0x1072613c7bf97c11c6200f4c4086c330e244ac84117762cea5d70b3f91d522ea35d030d0d6b1b7408a077c8dd30c021720c9918bd318a08bc7dc161d276800308020fc22e7c405496a8f50⟩,
⟨2053,0x34d99d012583c81e00e106c03041600a804c024410e079034018006200a,51,0x145079109bf1eec34f869d02d71c8635ac74f97022ebe45d48bb052623aa23ac61608da0106051004697e72f866564402832f031064e842d89aa15d2374c5850601021e1720c990fb71f8463141178fb825aa40547a8161d288e4ed0006173e⟩,
⟨2154,0x10685e010007903401680ac019,4,0x1a7820e45610601⟩,
⟨2160,0x6eac4601e007903841b00c1058028012208704081e40e2060,10,0x72218721eec3df07078f001e023dfc96a8f50⟩,
⟨2182,0x41807101d00c405200a,3,0xde44330869⟩,
⟨2214,0xdd5ec8f591a9bd2067f446010007903841b40d806082e81600a004d824410e08003c81a00c0040,21,0xf760ef250205060cc8276a2de4718988130e24f207078e4d1c982d3000612971f6e4b5480a8f50⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨241,0xd3767404960f207803601820a804381e40d0060,56,0x23aa30b08bb07d9031c3a907478eae1ef82b147bb165e2cba229842d088632ac3c40435062d158421c0c288efa32b21f503e61943327e201411798c51f843edc7dc12d5288e03c41c713b4008c374cb0e8b0a2e7c64b430085c83264033460910150b9803480060f50⟩,
⟨1276,0x69b33a024b07903c01b00b0054028012208703c81a40c0031,4,0x9f83be842d89aa⟩,
⟨210,0x69bb3a024b07903c01b00c1054021c0f2060,17,0x10041f844b540e51943327e13f076812ad01e240542e600d21ea00030023173e⟩,
⟨241,0x69bb3a024b078030015009003c8180060005,12,0x8e006bc0308b6308ca64c4ca1993f0c681720c9900cd⟩,
⟨431,0x6b1f3a024b07802a013007903400c0052005,13,0x19c309c5f04bf217e52fc435340a4014a1ba65cf82e41932⟩,
⟨241,0x1a6ece8092c1e00d806002c015008703c8180060028,32,0x26985c7077d0e4d1f6e2fc45f38f7f25aa11a823885ee173864e842d13b42c3a2c28b9f010f328c650cc9f86340b9064c806684f5202a03c40060f50⟩,
⟨241,0xd3767404960f006c03001600a804381e40c0030,10,0xd788bb01e20030ca1993f0c681720c9900cd⟩,
⟨210,0x34dd9d012583c81e00d8054021c0f2060,46,0x7260de21efe14c454c8c2c1da0475480218c51f843edc7dc117525aa11a8cac8d4d0c464d3072f84621dee3be82e604d2135203c4ca1993f0c6803487a813b4008c374cb0e973e325a64c4300810f0b9064c8066800c⟩,
⟨241,0x33a024b04c01e40d005802b00c0052005,14,0x69d0aab03386138be097e42fca5f88bf081481ba618042e41932⟩,
⟨1136,0x36a1b23d37674049610007f83f41b80d006082c0150091044021c0e80720340110050024,20,0xfae3a3876b08552cb05540b031921170850dc7e10fb527685874b9f0c1232b265447bd12ad⟩,
⟨1136,0x6d434dd9d012583801b20c105802a010e07903881a00c0028,50,0x740822014d4332050812d3155211c06f1053100da01a416e0f7c2e303c0430d8d691ae62a541128db51ba6043c6c18e5615682aa8555985108c44ab423280ee2f866564ca88e55328664fc42d8f502e7c003030085c81b640334c989932⟩,
⟨1276,0xd3767404960f2078030415008703c81a00c0030,35,0x5c087e116a62d3a5a902381956255a3c402310465155603b8c2897c332b23be8ca88e55328664fc42d80f11ea00030023173e326218042e419321b64360c06900cd⟩,
⟨1518,0x1bd7d3667404960a804c01e40d205802b00c0014005,27,0x15bc4df0e7e0a341498613808305d606b808a88aa11580cbc0c4193a10b62ba46e9961d1614043cbf383df2f8618042e41932⟩,
⟨1996,0xce8092c1e00d905402600f206903000c0014005,17,0xebd156e3be872a9943327e17b8cac8ecd1ea43d40b9f06010b9064c86d90d83⟩,
⟨1276,0x34dd9d012583c81e00a804381e40c0030,24,0x17ce3be82388e551738650cc9d193f10b4216c27e00f10f983d401c7173e021e1720c99000c1b64360c06900cd⟩,
⟨1996,0x33a024b07903841b20c90580280122087,7,0x5c087e116a62d3a5a90b9f1015⟩,
⟨289,0x1a6cce8092c1e00e005402600f206803000c4014005,6,0x197812110b626a82e41932⟩,
⟨289,0x69bb3a024b07903c01820a804381e40d0060,38,0x19782dc08e05f0c7be195632b25c607808f1015683be8ca88d73152a37e872a9943327e04846da87cc255a3d401c700461ba65cf830085c8326436c86c180d2019a173027e000c⟩,
⟨732,0x34dc0f006d03641920c00540180062019,6,0x72a99431df464fc4d48634⟩,
⟨210,0x1a6ece8092c1e40f0054021c0f2060,22,0x1e50efa10b626a8c9f994303941f3009092ad05b8173027e00d20b905cf86e999321ea003340060046⟩,
⟨289,0x6f5b69db2111808241e40e106e03681b00d006483181820a0044021c0e80710340180088024,12,0x1d321f4c7ba8e902cba59fc72611d5200863ccc64194e⟩,
⟨732,0x369db2110483b419a0ad03a01a0088024,4,0x1d201f4ca998ed6⟩,
⟨970,0x23107603701780b0056828013a08c,4,0x263447e4904188c⟩,
⟨1136,0xda769bb3fd9d110a88241c20da06c035c1a00cd06082c014009803a01a00c004c02200e805201800a0044010005,24,0x2dc65b047258cbb31e6634cc6683ca05b84ff447388e00b1402201f380b3002c64ccc9b0188328c650cc9f9939⟩,
⟨1276,0x1a6ece8892c1e40d806082c01500a004801e40e206803000c0030005,55,0x39047ba8f7b14163c007bf8eae14d42ab054e0e8b184608182381699199000d40898d6932aa35342d5994732a26138be099592fc85f94bf117e701a80ac806d006b08ca3d40445018810b26538ca31943327e64e42e399330b601718c9d8aea0b84167cc9b00cd⟩,
⟨2004,0x3647af4d3767472ec0f206d03601a80d006082e81600a004d824410e07903a01c80e206801d00a404e009,46,0x4fc90c228ec51d0505845f032c239c46996302eec23dc76b0f762ec21f5c3ec96752cfe156c8ea9008318a62f4c560fb81ea40620c9d8aea09ea4054cab0f102fce6564ca8806d001845d4b831943327e64e47a8080f⟩,
⟨467,0x34dd9d1cbb092c1e40f007003681b00c105d02c014009104381e40e206002d00e8060029,33,0x3511eec074c78012d425a603b469a87d40fce5f9c17c99591ad235ac7881951044a37e872f8db51cc03d409da00cd1114062000608c71ea4650cc9f9939⟩,
⟨761,0x3645a6ece8892c1e40e106c03041600a8050024410e07903881a00c0018,67,0x221ccaa8196328e2410536954b1f6227e85bf134626384c6c725901e24304ff49fb965e2cba3dfc2e00e3122566204c3b187120c05284bbb16752eb859fc8ea91db22ea35ac6b98d4d1b763d48c9c0859328c650cc9f9939182416c0575059f252e3edcc5618bd318a08bc7dc12d5202a3d402e113b4001817180669936⟩,
⟨2004,0xd91e7441e40e106d03601820ba058028013609104382000f207103401800b405602200a404e018,33,0xe072dae59747bb16750fb23a7c8ea8e8c22ea2034b7f8a8e1ad665582d18f100ff22b0c7a90c981114062000618bd318a3ee096a90151ea06144cac9951⟩,
⟨467,0x1a6e12583c81e00d806082a010e0790388180060018,42,0xa0e0fb31ef82d304380f011efe1f5003687e705ec5f9ccac995105f208bc7db8fb825aa074c80a84fc030417182e105b00b3e171c7a81933326c4ed006680461114062000608c710b23d480690c12⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨761,0x3645ac712584a41b40a804c01e40d005a0148064010005,25,0x5150aee191c12904ba0c3635a46ae803d058204546a686230c7a003c4450188021e5f88bdb97e12f825f94c2717e4⟩,
⟨289,0x1bd6d916b1f37424b11808241e40f006d03601ae0d006082a0140098044021c0f207103401800b6024,27,0x4ff46e7012122563a70bbb0e902cea52a0b3f8c2c23aa3514c7c98c831803d48ca30e5f32aa651ccac8d631af25c2c8ba8f50⟩,
⟨491,0xd37674449608003c81c80e206802d810006002900c804401a005,21,0x3d209e207ac469808801120620087832f071c5f84bf117e430805f8c0a406b00cec199431e93b4⟩,
⟨1210,0x3645ac7cdd092c3c010006c03501a00cd06482800c005b,4,0x1b9c38dc71f0e5f⟩,
⟨1265,0x1b4ed90892c2521010708304100071034016c060011,19,0x379869884ed1bac3dec4af0f752cbc5974ca717e730b85f84c2b17e20ce819d8339863d⟩,
⟨1276,0xd3767442000e106e03601aa0d006203041600a0030010003c01c,9,0x13002c0c4c7033f98ba31e063cc7261936⟩,
⟨1276,0x6f5b591a6ece885c02000e106c03541a00c406082c014008003881a00c00400180078038011,11,0x12f46640f752da45c4027e194e328c650cc9f9939⟩,
⟨1022,0x6c8b58f9ba12585c028811008003681b00d406803341920c1058028010007103401800b60450180044018008,14,0x61103fe12b00a7027695ac16f463cc25d0c981824358c33b063d⟩,
⟨491,0x1b22d3767444960da06c03401820b005002000f207103401800b60300148064022005,46,0x20c024a053825344a384e219900ff827e04f1185800580f58f50326c003c0c419461824043c197838e0bde222872f8f1b2f545f84bfd17e22f685f94c2017e332aa651ccac97e70290650cc9f99390d6019549da063d⟩,
⟨1022,0x69bb3a224b08003fc1fa0e106c034019a0c105802800c005b,23,0x4fc8a8713b728ec5070aa8143c0cfe2e10c8e98ba310c63bcc798e4c2dae30483428655276818f43581936⟩,
⟨491,0x1b22d3767444960f206d03601a00c105802800f207103401800b60300148064022005,41,0x8d3081423d414e0d0407920224b640cc807fc13b4ad60e411eea3dec7800f011efe07acca71946065e0e382f7888a1cbe650cc9f99392fce6034bf117b42fca052033b06730cdc199431e93b4⟩,
⟨491,0xd9169bb3a224b07903681b00c105802800f207103401800b60300148064022005,31,0x234c20508f505380f240448cc81a025a64b4d8d3503d63d40197838e0bde222872f9943327e64e4c0697e22f685f940a406730cdc199431e93b4⟩,
⟨289,0x34dc24b07903c01b40d806082a014008703c81c40c0030,65,0xe7b1d3229a46eb0f001e443dd4721970304a404841598fb71b924b54219046208ca07ac7a8000f008c22280c4194e328c30480878e5f1e365f9cbdb97e130ac5f88be097d92fca6138bf20d791ba419d833986850caa4ed031e86b005f205200a5032f071c074cca1993f3272231c7a9085901a400300669936⟩,
⟨289,0x1a6e12583c81e00da06c030415008703c81c40c0030,19,0x373c09082f9326c0334197838e0290231c7a90e5f0294074c0060859328664fcc9c80d2⟩,
⟨289,0xd37092c1e40f006c030415008703c81c40c0030,51,0x58a8b03191d2c603ef4c778f751c684b5480a8f001efe1efc0a70a9c0582188c9ee93e11ba20484caa9947309c5f04cac97e42fca5f9c72f814802940cbc08781d31ea00e389da00cd0018011844508c710b23d48ca71946328664fcc9c80d2⟩,
⟨289,0x69b84960f207803601820a804381e40c0030,75,0x5b04b718cbb1c96064c90c13fd2cba3dfc2e00e312256633cc6498811dac61d8c3918710fae4180bbb0e902cea3bc8b3f91db23aa6314c5e8d691f6e3ee096a91752e163534036846208ca16ac0c105c60b8416c02e387e705ec03440a417e72f86656472f8ef71dec3be80908f50326664d89da00cd008c22280c4000c118e21647a91946328664fcc9c80d2⟩,
⟨403,0x69bb3a224b07803001500790180060010005,16,0x9ea0aa03c5049705ec64d8066888a0310231c42c8f52328664fcc9c8b9b⟩,
⟨467,0xd9169b84960f207803681b00c0054028012208804381e40c0018,54,0x9f9150e263440c08fd02632c924d187180e4b24304ff42e00e31225664a8c44188130ec61d0c39187129425dd8830175c2cea59fc8ed91d5318a62f47db8fb825aa45d4b818d6b1a9a397c7a90f502768003c0060046328664fcc9c80d20b601708c9b00cd⟩,
⟨403,0xd37092c1e40f006d036015008703c8180060018,85,0x78f0d1861d42e0121a2a644180817903011ce59d499a826323aa0ef874f90c222ea3a30b7f880d1e4c35ac5f305a30cd808bcc6298bd1f7034d476b0f7a12c225884a68a0b1420655808f8723101e069c78807e715866110bf38be732b23be8446995103a601ac030032d068c064cc9d8aea030417082d8059f19303d401c71933326c4ed0066800f008c64fcc9c888a0310003046388591ea42e6c09080d2⟩,
⟨467,0xd3767444122050bc02000fe07a03c81c80e206802f015808203a01c0090036014,9,0x50211e03a704698e7b122c3790519185c⟩,
⟨403,0x69b84960f207803681b00a804381e40c0030,70,0xb81971c2e20393472617591ef6074c7db901512ca1e283df99551eea1a1427b0c011dee651c33686550cca19d833a06b01af26138c2017f530ac5edccac82f92fc85f8cbf117e12fce3c6c180060a029005282f7832f021e064c7a81936071c18f49da00cd001e011844501880018231c42c8f52329c6518ca1993f32722e6c09080d2⟩,
⟨289,0x34dc24b07903c01b00a804381e40c0030,21,0x1320c460c000a5032f0f2e17186e8819317360484c9b038e019a062042c800c328664fcc9c80d2⟩,
⟨386,0x1a6ece8892c1e00d906082c015008703c8180060018,47,0x24100cb155014162e1056e0fb506a23df078087f908c4119455587e701c86144bf38aaa32b22ad077d19511caa395857501820b8c17082cf85c71ea064ccc9b13b4019a0030c9c088a118e21647a91943327e64e46d90c12⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨386,0xd3767444960f006c83041600a804381e40c0030,45,0x5150aee191c1290027007a0454099061b1ad213d4c2717c12f6e35600a717e42fca5f88bf08e5f1caa65300a4014a065e043c0c10c121ea00e3831e800f1114062000608c710b23d48ca1993f327236c86c180cd⟩,
⟨289,0x1a6e12583c81e00a804381e40c0030,27,0xc00160832f0a721e5c2e314061caa22345cd81821b6404847a8038e326664d806680461114062042c800c328664fcc9c80d2⟩,
⟨403,0x69b84960f207803601820a804381e40c0018,67,0x4c68810121824fe239c47005c0311023b476b112b30ec61c83eb977620c03a40bae16752cfe30b08ed91d522ea6314c5e97031f7035a46b592d532b2353472f993b08c4119477b8ef61df42ba825788750b3617182d8059f0b8e64ccc9b13b4019a01180c4000c118e21647a91946328664fcc9c80d2132a048464c0f50⟩,
⟨467,0x1a6ece8892c0e8071030016008003801880a4032005,14,0x1385180ca419283308aed096221d431e93b40310043c197838e⟩,
⟨467,0x3645a6ece8892c1e00da05401e40c005a02000c4032005,31,0x1f5c10308ed1d16234c3fc016030a2656477b8ef603a635a417601441a9a188c17c863d019a22280c408c71ea46518ca1993f32720cbc1c70859⟩,
⟨467,0x6c8b4dd9d112583c01b40d806082c015008703c8180062019,59,0x307c6568f57185a284040602fc1a025b7c751917422ec30f88ea8c2c00300f7046982ec0288605cbf398c532b23ee077b8ef625aa405443a8dcf10f4199433706760ce8074c72f9949326c18f49da088a0310231c7a91946328664fcc9c899519303d40609010f00180cbc1c70859⟩,
⟨467,0x34dd9d112583c01b40d806082c015008703c8180062019,45,0x15af286c282c7bb02d7252e3c8874e02250a4c10d428181600ca4192857697e72f860704258887c10ea656477d195103a664d831e93b4019a22280c408c71ea4650cc9f9939132a32607a8010f00180cbc1c70859⟩,
⟨403,0x34dc24b07903c01b00c1054021c0f2060,40,0x1f782410c3b014431e65f9c72592d52556656472f846508c43bdc77d0aea095e21d4584173c27ba4f780e98193326c4ed000600463270231c42c8f52328664fcc9c80d2132a048464c0f50⟩,
⟨491,0x1a6ece8892c1e00c005401e4062005,20,0x2c03534cac866516103be84c8897313522e6cc9b063d27680334445018810b2650cc9f9939⟩,
⟨680,0x69bb3a224b07803681b207903000c4052005,18,0x1128d581b7805800e0887532b23be8ca88e551ea018f4066888a0310650cc9f9939⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<100 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7c00f401e003b007400e401c0037006c00d401a0033006400c4018002f005c00b4016002b005400a40140470004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xf801ec03d007900f001dc2f7007600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e08a20134026004b009401240240047008a0110021804200820be4020003f else 0x17802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108020c0410081010001fc03f007d)) else (if page<4 then 0x202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e003bc07700e901d803ac07500e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d101a0033c06700cc0196032806480c8018e031806280c4018603085b700c1018002fc05f00bd else (if page<5 then 0x282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220240047c08f011d06a4047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106020a04100818102 else 0x30206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a18142))) else (if page<9 then (if page<7 then 0x38207000df81be037a06700de01bb037406e40dc01b7036c06d40da01b3036406c40d801ae035a06b00f781ab035406a40d401a7055006bc0d300f1034a06900d181a2034206800cf819e033a066c0cc8198032e06580ca8194032406440c8018f031c06340c6018b031406240c40187030c06140c20183 else (if page<8 then 0x40208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f203e207c00f701ed03d807a40f401e703cc07940f201e30ef207880f081e003be07780ee81dc03b607680ec81d803d617300eb81d601da07540ea049403a407440e801cf039c07340e601cb039207200e381c6038a07100e181c2 else 0x482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202)) else (if page<10 then 0x50009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c27b0242 else (if page<11 then 0x5800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac15502a9054e0a9815282a405460a8815082a0053e0a7814e849005380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281 else 0x6040c0417f82fe05fa0bf017d82fa05f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd0d160b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c1)))) else (if page<18 then (if page<15 then (if page<13 then 0x682156c1a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c141820303 else (if page<14 then 0x7080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e022181b7836d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a8034f069c0d301a5834a06920d201a38346068a0d101a18342 else 0x7860f081e083c0077e0ef81de872307780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c30385)) else (if page<16 then 0x80a10102018402080210001ff83fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e483c8078e0f181e283c4 else (if page<17 then 0x88c1114222044308841104220043f087c10f421e043b087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406 else 0x91412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d17f0117022d845a08b2116022b845608aa11502298450089e1138226844c089611282248447))) else (if page<21 then (if page<19 then 0x99a133026584ca0992132026384c6098a131026184c20982130025f84be087412f425e04bb097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a022904a7094c129425204a309441284250049f093c127424e049b0934126424c0496092a124c248848f091c1234246048b else (if page<20 then 0x105c143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f613e827c84f809ee13d427a04f309e413c027784ee09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce else 0xa9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a4294052708e2149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a2614482888510)) else (if page<23 then (if page<22 then 0xb1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab415642ac05570aac15542aa05530aa415442a8054f else 0xb9e17382e685cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c1d9c2d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c88590) else (if page<24 then 0xc1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee074c2fb05f50be817cc2f905f10be017bc2f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d0 else 0xc9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187043508390c36186830c86180c2e185830a86140c2618483088610))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xd201a3c347068d0d141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e else (if page<27 then 0xd9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d66112035906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c3490691 else 0xe1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d0)) else (if page<29 then 0xea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e481c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c483888710 else (if page<30 then 0xf2a1e503c987920f221e403c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ecc1d943b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a98752 else 0xfb21f603eb87d60faa1f4c3e907d10fa01f3c3e707cd0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef43de07bb0f741ee43dc07b70f6c1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb8796))) else (if page<34 then (if page<32 then 0x1032206040b8816102a2050409881210222040407880e101a2030405880a1012202040388061008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c16e07da else (if page<33 then 0x10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c21144220843108421043da8840107e20f841e883c107620e841c0837106c20d441a0833106420c4418082f105a20b0415882a105220a04138826104a209041188221042208040f881e103a207040d881a else 0x113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b1114222444408851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110de21b8436886c10d621a4434086710cc2194432086310c42184430085f10bc217442e085b)) else (if page<35 then 0x11c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229445208a311442284450089f else (if page<36 then 0x12442484490091e123a247048d891a1232246048b89151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e1 else 0x12c404840c1096112c0257c4af095d12b8256c4ad095912b0255c4aa895412a625484a8094f129a25304a5894a129225204a38946128a25104a189421282250049f893e127a066849e093b127424e449c0937126c24d449a09320f7c24c4498092e125a24b0495836e125424a44940927124c24944920923)))) else (if page<43 then (if page<40 then (if page<38 then 0x134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b20963 else (if page<39 then 0x13ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d713ac27504e989d213a227404e789ce139a27304e589c91390271c4e309c51388270c4e109c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4 else 0x144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28183c78a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f013de27b84f689ec13d627a84f489e8)) else (if page<41 then 0x14d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5168a2c145628a85148a28 else (if page<42 then 0x15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215202a3c5470a8d15182a2c5450a8903d42a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a69 else 0x15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15902b1c5f90ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa))) else (if page<46 then (if page<44 then 0x16562ca85948b28164e2c985920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea else (if page<45 then 0x16e22dc05b78b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d645ab8b5616aa2d505a98b5216a22d405a78b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c else 0x17642ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b72)) else (if page<48 then (if page<47 then 0x17fc2ff45fd8bfa17f22fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bde17ba2f705ed8bda17b22f605eb8bd617a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb3 else 0x187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff) else (if page<49 then 0x18fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40 else 0x197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c80)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x1a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0 else (if page<52 then 0x1a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206830d051a08340c6810d01 else 0x1b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d42)) else (if page<54 then 0x1b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d82 else (if page<55 then 0x1bfe37f80690193008c37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be407286f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc4 else 0x1c90391c7230e451c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47178e2e1c5a38b07158e2a1c52389c7130e251c48388c7110e211c40387c70f034d1c3a387070d8e1a1c32386070a0e131c2238407078e0e1c1a382c7050e091c10381c7030e051c08380c7010e01))) else (if page<59 then (if page<57 then 0x1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e49 else (if page<58 then 0x1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a else 0x1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca)) else (if page<60 then 0x1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a else (if page<61 then 0x1f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e047c00f7f1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3dac7b50f691ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f50019a3d307a58f4a else 0x1fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb10ec83ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c88f90)))) else (if page<68 then (if page<65 then (if page<63 then 0x2020403c807100d2018402c80510092010401c80310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c0740fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd2 else (if page<64 then 0x20a44140827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c8091011 else 0x21224240847908e211a4230845908a211242203e61087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a1053)) else (if page<66 then 0x21a6434886810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a42508499092 else (if page<67 then 0x2230445888a9114222644488889110221e4438886910c221444248841107220a440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d4 else 0x22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a446c88d1119))) else (if page<71 then (if page<69 then 0x2330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec3a0117a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a else (if page<70 then 0x23b447608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d711ad235846ac8d511a92350469c8d311a52348468c8d111a1234046788ce919c233646688cc80e7 else 0x2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc0f288fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023bc47748ee11db)) else (if page<73 then (if page<72 then 0x24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b else 0x25384a6c94d129925304a5c94b129525284a4c9489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c) else (if page<74 then 0x25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d else 0x263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f12dd))))) else (if page<87 then (if page<81 then (if page<78 then (if page<76 then 0x26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94991932226424c8098f931e else (if page<77 then 0x273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f else 0x27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f)) else (if page<79 then 0x283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df else (if page<80 then 0x28be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f else 0x293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a309460))) else (if page<84 then (if page<82 then 0x29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c529424914a429465288a5094a0 else (if page<83 then 0x2a3e5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df else 0x2abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a909520)) else (if page<85 then 0x2b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab09560 else (if page<86 then 0x2bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a1 else 0x2c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e1)))) else (if page<93 then (if page<90 then (if page<88 then 0x2cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396252c48588cb111621 else (if page<89 then 0x2d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b319662 else 0x2dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a3)) else (if page<91 then 0x2e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e3 else (if page<92 then 0x2ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b921723 else 0x2f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb21763))) else (if page<96 then (if page<94 then 0x2fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a3 else (if page<95 then 0x30466088c109820303e6078c0e981c30366068c0c9817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e3 else 0x30cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c159828304e6098c129824)) else (if page<98 then (if page<97 then 0x314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c341867 else 0x31ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7) else (if page<99 then 0x3250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f431e663c8c7898f031de63b8c7698ec31d663a8c7498e8 else 0x195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc951929))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 49, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6385) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6490, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank71239) j)) : ∀ i<6385, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
