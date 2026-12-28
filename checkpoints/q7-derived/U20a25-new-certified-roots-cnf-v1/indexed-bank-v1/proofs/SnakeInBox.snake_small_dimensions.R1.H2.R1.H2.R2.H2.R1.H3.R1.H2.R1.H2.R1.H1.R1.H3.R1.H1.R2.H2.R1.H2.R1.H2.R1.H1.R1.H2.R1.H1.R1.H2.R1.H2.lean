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
    let pair : Nat × Nat := if page<100 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c0602019d3291281807050c101e290a032f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040432de0266670205030708080a0401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0302019c2f8502bb01d30d0907020d0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb18240309050401e0702d2fbc0c02a807020107030c111008240c0814080a11110403091a0203b50818081a020309080301b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c0309050137a401020402040300,582) else (if page<2 then (0x1b433fb01b629120e150808021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010102eb019c2f8503a3101f10110226260b0233d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e070331b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a02019e2f85038b182807381108200a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702028d432eac02eb064238080f111f0b035b30fc02a24f32101f110e31100b03019c31e128561107020f08210a0401c02018071103050700,570) else (0x1c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b0403019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c044557290708022d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b03030402ae0201e01a020109030c09012c5b34ce09080e1a090e0907090b0d0102e9019d2eea03e80b2401020f020408041b0e0301c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482120e150807050800,521))) else (if page<4 then (0x1b732f45036610502319368184057050202e9019d3291281807214708022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050334e24f01190f083007025b01f72f8502b301801f192808032f8502b301804020270602018901b532ee020a1238280719290b0301b532eb0f01111f192f190821260c023192743b1819050303db31ff0c0401ac111f070236e605300f040336eb2b11031c050233fb300801c7040301af0848030333d60820018804045a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f040401b5019d32d807380504019d31f167192611060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b041805022d02a5318601830434200704018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106190504019c2f8503a340180f111008036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c01602080709090301b45b5a019e2f855b01f001020b01091f190878100531fe6068280f091b130a08080f0c02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af112001100e0c050800,601) else (if page<5 then (0x1c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080336de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f1801060602028f31a257202818091723050a0204872f8503ea0c38050336f60c14240403028e34e80722180304070231a2572028213a0203080237820c2c0202140601319e5b200907300643080202a5328804082f202907022f9002f8041f14240f1a080235af3c4007070a080601181109030c0e0231865b2011353b060331884f350704311b2108130a012f8502b308720608160941190a0201b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090233a01c0464210341070201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b3206001870c050900,616) else (0x290028d432eac02d8132040280b0c210c022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a0231e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f0503328a260e0c17110709080230b724740c1c251a0a0708081b0c0133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200803038c044106090c060234d43209140403038c0441060e07060236da250335040303ad0403082d0503601f0908030c21070301c708111c04033191247428251a0a070808030b0201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f07022d32980401dd01ab090c0709031b020f0e0e0236de241a03140916070101c0201c0304039538040612030315080101e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030330a302f043030830a103a310082810200f080301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317041014050700,579)))) else (if page<9 then (if page<7 then (0x1b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f07022f854201916001801f11132c0902019d2f8602d3370709212027090331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b728081804022f8502b301801f211b140702029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f050201c11e020401ef010701bd2001b61a080712070301b5019d32b926013007030e0902019d2f8602db160160192f08090201f72f8502db48101f1138080330a402f101793005032f8503b31f11100226070301da071f0304030702021b050401d6030710080719070332c7600187030432fd2858030601e430e002e64048090827080433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050403860d0102190607110804048631d97b0507370208080302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d018702d231a01426350a17300f09180f092310012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa08190406050336d7030413020a02170a050e1f050d00,608) else (if page<8 then (0xc010304044003012d32b301f00f031e203711240a0236e3080403040333d9770d060121060203a4180403113f060133d23037030331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a01019d31a90180401f05042f853f02fc2f1808070702025b2c01b4019d309101c03f0908100522180702180635130130a102b31818271107114020330b0131b87a060859050201f92f8503b337040303db31d45b09082f2a07020230fc01d3780e010908130c09081020071f100401892c5b32cf01f8030418070904339f1c144c0719060221090235a30304111b16060233ce06084f0403019e3190245b190708193f090333ce010631b87a0640170a060231b86f0b0e1f3109070235aa110c04031d013208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d0901019d2f8602db30182f480702019e2f8502db481817192f2c09012e019d31a93030081878080230b71b02ff4c06010807045b2d33ca401107070109380a0201f730cf0180103137060230a402cd01840108091820080235a3010607040635a307020501091b1d08022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f320700804024331d9021c1f061a0a080301b401b733b50f2f070a270505072b0c0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050103ad30ce3017100801a024050900,657) else (0x201de020e020d050402060a0031c204052801c305012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c67050332d470103709050231d901ef02070601090810031d5602530e0102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050202ba33bd145324050234a21030480216060436da180409035006012e2d30fc02db583e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336da0421030436e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060236da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c0440050400,549))) else (if page<10 then (0x180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c070201e102060205051c0702019d3191280256402a1e081007050c0d0230b630024e304f0504081002120402060f00,514) else (if page<11 then (0x1c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06015b019d2f8603a32f3f29070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f0101c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a050301862d02a52eab330f01c33602360807182108010d0909440402070303051a0201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201e330fd02ea6711103f070331a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c0211707040301c01722030401c0201801060f0208080002a301c11e19072206013e01030e0103060220030101c0032c03041001e1070709071207013001021010070300,588) else (0x32934030080c0502019d172eef01cf5401981003150d320b0333ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c001300e0403634f29070509060301a70e231104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df586805032f8502b318012816111f0a0e213f0c0230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060210019f070a040a061d0e050b0b0201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e0011701020411070101b22c040e050e060201c0201807040301e0180304030e060131bc03ee11030701ee0280070a2c040f070432f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c0201807050c080700,609))))) else (if page<18 then (if page<15 then (if page<13 then (0x41c0240203e06032d32db01df1108074101150e3b021e0d0101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060201b5338e301008120d111018170b02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e080700,480) else (if page<14 then (0x20b020032dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e78040201f90109019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133fe3a020401c0270a030401b70930010e0503019d31a901af08092e0a0718090201f00807030213060235901d04387f070218080302eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408474006012d31f11302b4110f121806080a5e0c0340021e090400,511) else (0x18060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0136e60c2414210501048632a93702200e07121c090101b401b5019d32df01022e07131b0a0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d01060398300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a0710060404182504060e0403080301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040b0200,508))) else (if page<16 then (0x33a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180700e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c0109070201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c0606380c0900,439) else (if page<17 then (0x4872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd0968180402107040102f060310080201c0300f030301c0350a09040201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f0e0800,431) else (0x36ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a180608060101bd12111f040332ac22019e251a0a07100109050b0101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d901091f05052f8502d90a18071917070330a302cb0e0130181007032f8502d901210719100712090230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040202ea202011040303ad020c1f610501019d2f8602da405605022eef02ea404604022eef03aa083e4b050101b50130a202cc020b011005082b180a151218100201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b05011b0f0869062a100700,565)))) else (if page<21 then (if page<19 then (0x19d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235ad01850809191f060201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b0303040418030101e331d001af10310e0109191f08170c0136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e090b0332bd61020c09085a061f0504380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f09025931f63850304007110e0217210c0202ff2d2eac02cf0c10601f07201a0b0230a1028b01c03f070218070202e932ee3f03020401071713063f0a170e026e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe210f18090f110700,511) else (if page<20 then (0x2e9019d2eea03f33307020f0203100b0132ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f08020711070903110c1b080202a4601f06031c1c070301bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060301ef382801980721171110070a024028170505180605080101be1d021c010207070201c02018070302140700018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f301b820081949060231f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418374020110500,561) else (0x32e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136ee042a0301230601019e2f8502db30182807381108140b0136e4010534d4010503a10105039637020432fc7d0334040407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206022d2e32b141028d0a79030e360a030390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a09060301b401b5019d32d8111017070307070510140e00,448))) else (if page<23 then (if page<22 then (0x30fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e040814015b32ef0d010908220e0711080907071806132912025b5b2d2d30a402ca010d12220e071108090707110d2a110107170131e120018503023288010431db047c030231df40037a02040601329f035d200402329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030102e94330fb3c47100c050314210b0201ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a201060397010603920106038f180601113006012d328901e201803607180a1f01210b014331c7018040380606070201804d022f0404018040380601051c07014201b60711012906010e130a010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a3201d1e0109160700,484) else (0x180601f060b35060201b90720190602060131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef039023030230a3018b01c03f0908100808022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a10190705022f8501b301c0170922057908012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e0301019d2eeb02f40109071808111f0a042eeb02f510180811120d0a0e610b0101b52eef02f21069050202d12f8602da21070811100206070a27480e0102ea20204604022eef03b30203039023020303ad02043d04022ef002ae1c460307100404070901260d03028f31c80109080817181012111506430e015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e01807030301f8050211040201e01f020501f807020512060103020c30070133cd1051030202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d23040130a302cb0e310a0e0908070a510b0201b5019d2f8602ca400a0707090802050a0e02030c240e1e1401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0130a303a3170861100601019d31910180281f085108180900,600)) else (if page<24 then (0x32f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e2018040234b377221628050132be0e0377392706012ef003a33737210501329118020333ae0612030333b80e6f030240010208200201348818103060050334ab08701f2a050201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e0201019d2f8602db1602171108210e192f180d0102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d241080710060132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200202022f31970298271711380a0e421701060d0108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a180204190700,525) else (0x403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805010232cf01f807110e06025a33d77908100741070134af13018703022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e7671f030335bf010434e8010433cf0197020433a567070140050120010308023e0301019501f807110e043d070101f80711030301ff030e13040220010308043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d828190400,409)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x1f731b7018024040130a403a9085f09150601039d010503980105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050230a35b01f001020b01091820100f096a0e022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03012e349a650a7207110d033d0a015b34ea04033b05010180601f0603083507011030020101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001041b0900,485) else (if page<27 then (0x1b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f030320200203010180601f0909062907022d5b31bd7601ff21101030071011170a170f02019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f0301039023084f20031e07000180010135af7c0606084f060134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c71820111306011010020101cf102003150c06012020040301018061021c03063807022d2d01cb309372026c100f09012c1a0a1703100104ac01020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d0601308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc03030608301c0700,495) else (0x338a02b0042c02085620080402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c57382006042e01b633c90c7207110f180a0a0335aa08380180040534a30608783705060434a30e77111215030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e07022c5c2d31d7018a483840201f050c102007202907091301019e2f85028b018018283f090808080b01308501f601f1182711070504200a000180010135d81e384704031e0240030102043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b20050408111f0a00,554))) else (if page<29 then (0x1eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d090101b543319742021c300708020180601f0a0806290701019d2f8602db30053b072117210a010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f050202eb308502e73f1107101101073f090c02432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f07021808012d35ab021c600718090803160b0234eb3f080801b0050334881b023c7f0503018041023c04035b5a5b32ef0c0109081f1137180702170a1002018040013e050517070135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050235af3c473804032d31bc03a7470805042d34e347030530060301b534a53c47040601ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060333ae3a0607111020070335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b3f070435af3c4f30090810200800,641) else (if page<30 then (0x2eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180021e0301018001034004020202021c0301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070130a402ca1f204859060132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f4011072008025a025930a402ca201f190f120707110f0e025b5c30fd1a02b0020c121f053c0b065b5c30fd02ca0e121f03020c0710120d075c30fd02ca0e121f28080a0707110d0d035c2d01b530a201d2780f111f190f120707110706023913015a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f090137090102bd30a202ca200817190f080a0707180605023411010180601f03020c30200800,547) else (0x36da0c09030434e04d0190030536e3010603a40106039d0106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060202cd3e050330050401b70a260a0e050231c2027701051c1d11080334ec3707073b050401af12020501b70a300707050235aa1237030434c90f053408010605080102e9019d2eea048e041407020f02030b0101c0300807030224070001c03f0307040302ca430607018f05010180010132b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c018271805042704141809670601270414180a66060132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b10104102802022f8602ca204712050331f0054a0a040340031518030726070203c40103254002010404380301020e0202040c0202080830030131d702f21e7a040230a302da40086805022f8503b302032eef01052eac02f0435720210600,456)))) else (if page<34 then (if page<32 then (0x2f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780810030104b4010240010308040c0301041ad00202041acf020240010210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f050230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106039e0106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c01023808020204042503002d3298029c2020390c240802028e31d901f00f21203c0c022220240c00,379) else (if page<33 then (0x32d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa073119210502019e2f8502cb01020b1604040407030511080b0c0a12023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a105633050101b55b5b30a102e3081f2911070721300d015a33a026182f1029070101cb30a901c0032e303f07022d5901f731e9070702212f010a0c04250e0201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa107613040133b20971030337092051040302b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d160a080b0132cf30100183040233977902026f32aa205906050132d2047c04280500,543) else (0x2f32cf01857307110709080233d770070916022f07012d35b8020301e334de020334860103358c010433d70187020335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee08300402308803ee081020050234b377211718050135a301020c082b02130801319c435f0302400102081002015c2d33f8281030484208022d33a901f80721050301f807120f21050235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e707084105022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e07070701400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c40180280300,440))) else (if page<35 then (0x19d3290040183040232857502050e0501019d3390020432fa02080b0401019d31e530020a070c0c0a4d040a0c0131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235b2721d030235d3010334d0010333f6010334dd7a020334b3010433d70104037710030231d908780f040234b3010401e333d5027e040335aa070903022d35b0020334d8010333fe010331d9018702030134a93057040308010335b1010434a901860108040201e334ce090740050110010308023e030110010308043c030132ee103060040202eb30a202ca20430412071f380a0133e76710093705012ef003bb0a0d1e050202eb32ec204712071f0632090133ef0711030433cf08701008070731080134af020c6407070218080235a307070c0e2f290700,439) else (if page<36 then (0x319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe01091820050131d76b3f030232c2132c0c0401338a01044532c70878082e060031bc3e02019204010180010131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02132c0600,374) else (0x1f00f03020438060130a302d902480405019d2f8602db17181108210e19300b015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f0402019d2f86028b651b301708300902019d2f86028b651b40071820090234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e090201e0019d30e101f00106080918160a0231fc01f00f09180102130a09012f86028a019f08191f29070232f37c07080918180702019d2f86028b0180052b103f09090235ad023c7f040430e201a404183f050434a50c6f2020030607020180403f03020408070131f32071030232840f28074205022d34a2404807012119080235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a07300900,615))))) else (if page<43 then (if page<40 then (if page<38 then (0x18181f0302019d018831b01018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c6373007090501400808030134a220204838050301b532eb0f31192f110d1a0a06310c0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e1040115007012d592d32ab018f100849080401862d32ab018f0407339f1d1040110f0938300900,453) else (if page<39 then (0x31b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a0801018771329b0e2807051c22090101f807020401fe011110200501338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a02071127030205070722470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50802014040020201c1370721210502780802020404020103da010303d6010303d3010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3181f40310600,496) else (0x1fe01110d0a19060201fe0111170811060231d901ff211a0630071008091703070d0135aa1030481e1d0205080135901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c01370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e101251360800,533))) else (if page<41 then (0x2d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b0721060235a30711030301fb04080910050208105a0620050334ce10111f48190807022f33d473030418040508025b33cf0f2020292607035b32cf01f807110e06035b5b33c90c720718020502210b01080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d090132f95506570402338c42061f3805025b01870233c90185080927080232f3018308102005020233c9067806050401b632c9018006067201051c090301fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d06022d35a4060816050301ff0e0a0c040333ef01021f02011a07022d33a901ff080404348821780e011906035c2d33a901807818060435a3010633ab01072d33a901f807110504019907070a040433ab01ff080910050334a57e07130e050333cd0183180904035c33c90c7904075c328701c00e121f0504081027100806030f0301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c140a0801400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a07370a00,548) else (if page<42 then (0x18831bd1b02ce2c08381808090a0377060308040333ab01f8070a0710060234ae106519040301885a2d32cf780f092c040807220707120f0301f807050d0f050201ff030e030d0502038d0713020c05025c32fc01857304062d5b32b301ff0918203007090535a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07060534ca0611030433d7700709080e06030188018731cb018478030c092c040807220707150a110335aa404811070706035c33c6211f4811060533e76007070a08060220090131b801800839040201f807050c040335802d0183080911060234a24048030401f9020421011f060101f807030e13050201f80711070c1d060132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a080201930601f80106030e07121106380c00018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b3171030040332ac245b2008194907012f33c60e02304842070101b633c906067b0502060240030135ad020183030335aa1030030435aa202048040333c9020c6f08113107010801030210020201f807050c0130370700,555) else (0x2d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132c208022015050132ca02022013050103f02ed51b03cd0203080223120a0131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060202bd019d309101c03f09081005221128060d0102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f0331057040238080201040101019d31de7a3f0139060031bf0450280a05022f32cf01970810311807033e0a0134b10969070938060132c401800f10021f060235af7c07030e050201f80703020c050231d9780d030301f807060b30050133ef07031504035a34c90206018732cf01f80711070722080130a102b301800838050234a50a010869072107022d31f101b80187091926220707050b0301f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030434a240020535aa202048040435af7c020501e343328b01212007130f07070b045b2d2f2d319702bf093f28020a0535a30106110403339e3111710e050301f80705030401ff03020c040301ff060b030335af018308091020380700,535)))) else (if page<46 then (if page<44 then (0x28101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a3291041040050138010103ad2d3284241008500702404002023c040201018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc0311130419060101fc0303012c1106012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338701803a0400,504) else (if page<45 then (0x19d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30911801c02e1109070331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091801470b011f071909082a060232ee0e01291f1112460801019d2fd502023801c003041f021e020711263a100132a7102831040134a3013e0504010e2217090201ff030204083006012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601019d31d00e02304821180801056502144005000180010102043c030103f001020404380301040c300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f113e0800,583) else (0x1fb041111160501318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201e32d01cb2f857d01dd111007380a071f090b0f0201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204080602019d2fd33e01c0010509131d090107700d010503042d3034018c0c0309030b11080908026e12013302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e10030233cb01032f6f32af0859400600,536))) else (if page<48 then (if page<47 then (0x3060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f030335b9011110202a0508080202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa03020330060103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db275019060210670709091f060101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f060233e967110e040234d00105018732cf01ff11070719070134cc0c0c0c040235af7d0c120818060133d40104318a0180083804023384500828122e060202bc019d2f861b03101d10243c019e010908050b030d1007130e010e21190234a7040182030301fb04031e040233ab01ff080217050235af010501b533a97c030534881d018303042f32cf01851367050435a406020435ab027e051110060234a77c07070e0c060201e32ed302cf190e09081f18110a0701e32ed302cf2709081f180809110e1806030f0233d7106719060217410800,525) else (0x1e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a4632080220010208010204100201700103101002027c0408030110100202100c020218080202080103040404030101d127020301e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030101e301f631d9183867060140200202021e0202041c0202101060030101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f40410600,373)) else (if page<49 then (0x5b34e60204348e010433cf0197020434da3037070110060108020e03010804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07013384403703032f338c092807090f0a1509034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c04480d00,453) else (0x31107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d1030218038666030230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040232f50878030335b250300f040233cf06027e0905022d35b0020333fe010333cf010432f50187020334bd02730303368237020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e8070110490500,506))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x1e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a4e0c0003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c04200301100103040818030135af7c0609101406011010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f41011620080210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c454c0900,465) else (if page<52 then (0x33d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030102040c03012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd01804e0400,355) else (0x2eef02b33d43081722070106022003011c01010801030210100301180741370a05011801021e020803010401011e0102180802020602020101f80106111001570700349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f806011110050133c62068041b020256080001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c025b319702c80711073110010e230b02329401e01f0908032d013f0a0a0235c601035b34ed0402540500,401))) else (if page<54 then (0x31b41c2047080a260608015b028d2eef02da210719100f0a27050c011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a040233c701020b011108080719280127065a0f0001800101028f2eef02d33d23050201f82eac02d35a02043f0701300a0e03050a070709071206020a0e10080a2e060108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c91078040232ad3302ca10250b480702019d2f8602cb0e0111050b0f09081018010e21100134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f22570400,436) else (if page<55 then (0x31d702db10200641060201e131bd01e1020d0f090830270a02019e2f8502d90248050430a302d902181719060430a302d9023f09210e19080130fc02d3186804023395016118040134c2010333e76d020234f0066703025a13130301319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135b20612383f050233d71067030313382f10040235ca6707010809060101e130ed5046019a100f0702080a0731995046019a1f0702010304161a052211081001045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e080001800101040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c0901020220030132c443280201fa0f30180907120e1e0d011801012eac03a3102716050135af7c0f0c0a5b0600,513) else (0x1e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c09080f210902030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005030199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040201e0031c0c053006030c10090b2d07390701338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a0103110b090b042903112c0a011f0302043807030e2809015b33c7180a0202030a04200a033818020301020b0a07090807120707220c020711070c050711181909021f0908010e0a181808025b33ca2304120c180704020b1111071217071209025b319702bf1704055b319702c80e1138060301a001901f090f19100f0803011e0a073705045b01f731de01102127080a090201b430bf02bf170a0741070302b00e010907090f070502b00e0a07090807291809030b3d4801980e11070a161a0502110d031f05020307160608011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a600b00,650)))) else (if page<59 then (if page<57 then (0x3489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030101b534a5047720050102021c030101cd2ed803b21f040235ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a073040600a00,386) else (if page<58 then (0x33d702770302019d31de4b2f040201892d34821801310f2010090135b2082850040235b23020300f050108020e03010804020202020c030131d908483609050101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa01040394070108040102bc019d32a92f090706011004020202020469040002e979020102e92059030131e01018080b06110e0a0e0a0201b730a202ca201f190f120707110b0130a201d17920380f120707070a680c0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd0180030135a406021304012d34b640310a0e060135e601022d35bd02022d35bb020234e302640300,418) else (0x180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060132ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f080135b1010433ce104003025d34b8202004025c31d701f00e061c200739090135ba602003010216111907090712080201e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d80810030507410804019d2fb42134043404018c0303080203110804070f0a070d06050901151a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd0203019c31d908285f050135b208480302019d31d93003032e01e033ac03040328203f690500,448))) else (if page<60 then (0x32e102ca0e0109180f0908101f080c0102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b00018001010206027704000180010104020603010404020108020275040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a00,436) else (if page<61 then (0x2d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0702013a07071005032eef02d91a2f0907080b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072107020e012120071a07020186090001800181020001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b080202d32f8502cb030b0121031d100f090109027c10000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a06000180010101e133ad0f04085c06014f010130a303b22003011d040c28043404019208010908040804040c060a140b09010e18011c03c9020232e1038b3e08790500,522) else (0x1c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050704019d2fa002d70a0f070a1002030a0b0310018d01c00102040f0a07130a04029f3807050418080704020720060307050908020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c09182007022eef02cb0e01210304192a09012eef039d0226040130a302ce1c2018050202bc32ee01020c21161108022eef02da40080402338627040607070602010202350b0423070101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c02018071101860600,535))))) else (if page<68 then (if page<65 then (if page<63 then (0x1b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f030801e10e0109100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f020807060301f10703042105020804030d090204251c090203da2f8502d901082019101809020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401b70a020501c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b707231707110101870a00,506) else (if page<64 then (0x2ac2237030402d9082003050708090729050609100f110810060402e12002060c011d040708070a0709070b0302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050332fb11060a16110e070402b423020b131a060501830201be140c030e0905020a031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f060332fa29080a0e100807032f8502d9220315080a060806200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f410101870800,450) else (0x1c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060231d802cb0e010907061208052f8502d911081005055538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f190405019d30a901ab0c09072707060a072003040a07090f090201c31a020501bd0a160a18050301af1120070a050331df1018080b0608090803019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f0304180217030409100f08110504281703070717080a01870900,506))) else (if page<66 then (0x1ff030e0b2a05063012020601d80a02063801073f0307030606070709040301c0330507040201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504041b1b680401d317020c08040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e180a01870700,495) else (if page<67 then (0x1e00712060403110c0708043006022f852602b32908280602029e1e0a0e121e06022f8502d90a18071b021308022f8502d90109073806031a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c03804042f8502d9011031050402c9070829040432a101df19030431d802cb0e1811081107042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804052d34b10a0e111906051001db0d03050a0e111108050502fa010602ee010602e501063e070709071201870700,447) else (0x2b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c1103045401a803180407030c0c0920040604019d2fa1018801a80e01211602080a03070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f070502ab1802080a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807301201870900,486)))) else (if page<71 then (if page<69 then (0x31d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001d709030d0b050301e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d080707032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831090e2201870800,522) else (if page<70 then (0x1e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b4102807090711070102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f0335060230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e0702018d0401bc04120a04100b0902308d02d70a200405018d01b60a160406018d019f17110f0a10050a0901880b00,561) else (0x201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040302c510200c030d03070201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e0100807033e01880700,421))) else (if page<73 then (if page<72 then (0x20010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c0202202004018d0400,408) else (0x1c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c017180907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b37040201ab01c0051b1f11060101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b0c018f0600,494)) else (if page<74 then (0x2001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd40020220200202018731fa020330a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d32970908040233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e0301030c091b2010060202c03c030907050240010320040c01910400,382) else (0x2801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e01910400,392)))))) else (if page<87 then (if page<81 then (if page<78 then (if page<76 then (0x34a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e0180711040202bf020407030e060201e01f020501f80703020c30060101d7101811072906015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b5180803012001030204040301201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d060201b70c1d1807050202cb2817032104030196080060010101fc03031e470501080102044001950300,470) else (if page<77 then (0x5b33ce1f030302b7010502ac0718030333ce0916030334bf01045b33e6020402ab11070140050120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b53393020402be010502af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a070907090140010320020601990400,419) else (0x401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d01f014001990500,417))) else (if page<79 then (0x1ff0504152022060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a40019b0700,433) else (if page<80 then (0x2b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c030120080202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128019f0700,468) else (0x380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc080403212001a40700,370)))) else (if page<84 then (if page<82 then (0x1af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e040030230100202019d31e0020402bb010402ac370203019d3290020402e3070908040131f302b1020b01212007022e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f04190802028918070514050201e130be02e8030401cf290204030c1804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a8070010010208010202400201202001a70300,434) else (if page<83 then (0x1f00c0321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b1010402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e060134e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b01a90700,397) else (0x5b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f01ac0700,426))) else (if page<85 then (0x404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb3007090401020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b3020730ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f09031605035b32b101f00f091801021d09017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c09030414110c01b00900,469) else (if page<86 then (0x2b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b050301fe010e0a0905030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010138080401b30400,488) else (0x1fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c111f01b80700,484))))) else (if page<93 then (if page<90 then (if page<88 then (0x20e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff030608102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc031804141101bc0700,440) else (if page<89 then (0x81802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e010080704012002060301100c020208080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c03010206020204043801c10400,334) else (0x21e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200801c90700,361))) else (if page<91 then (0x6022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e0210030120040c030120010302080801cf0400,327) else (if page<92 then (0x2d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c02020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d80800,369) else (0x20404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e1020233890201e40300,301)))) else (if page<96 then (if page<94 then (0x1df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400,283) else (if page<95 then (0x1a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b702d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c402c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101e2010101d9010101d6010101d1010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e402a90200,284) else (0x1a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101af010101ac02dd0200,284))) else (if page<98 then (if page<97 then (0x7301016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a803890200,270) else (0x4b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017803b10200,219)) else (if page<99 then (0x1b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005303dd0200,218) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012304810200,224)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6385 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6385, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2366,0xd37092c1e40f0054021c0f2060,46,0x2b089e305d6044c5410b4a2fd65e10bb00d27249c58e854498f01a0038587568eb010b00cb00a60ade0b6e36340d18d411adc36f05e981d7127c6368453018510d6635841f18d01b7a36ec7830f04319a0e24781800c⟩,
⟨3515,0x34d80f807802a013006102c00c0032005,8,0x28c3a0cbc098f02eba5d804200231⟩,
⟨418,0x358f9d012583c015009803c80c0052005,2,0xd1089b⟩,
⟨3516,0x3645a9bd3767404960da06082a010e08003c81a00c2028,58,0xa5b939327ac602c95e12be101040bc7e691bd2730154c7938c881ec81a1c33b8d22192836783a4125009f6147022e043b00de0d1027380ed062a5d78be497e92fcc13ac3060f0426aa38acade079d319017c430d010d0b72632400618e531ba63806bb8d271a163c0cc6d0d8f⟩,
⟨2085,0x6c8b537a6ece8092c1e40f006c030415008704081e40aa028,38,0x412939f24f6117021d8c880d0e27a0076821a024c04ecbb018f01e503cb87568e211c443870798000c1c561e74c6405f10c3416e4c64893e31c05aa088d92ed31b43c0c7820d27⟩,
⟨2085,0x3645a9bd3767404960f207803681b00c1054021c0f2028,34,0xc078fb324ec40bc22e043b0688322021900ed062a0868093176031e03a0c7430dbc104a349c68598e01e0c3c100060d8f319017c430d05b931923c0c49f18da⟩,
⟨2703,0xd3767404960f207803681b00c1054021c0f2030,31,0x330c6628c6f1276073c4f40620151e29f45470a98151a17b8bf58e1c31e03ac0c74082503446368c6b0dbb0c3417c42dc98c91e0c3c0c006093e⟩,
⟨3517,0x3591a6ece8892c1b40d8063030410e07903881a00c205802a80c0052018,64,0x11ac23183dd93931c8c4af0b0e0fcd301645ec8c011bd1ed43220c2f15ce0af432506cf0f671e4e13ec28e09140b58057c037845c084a10a4c7602f501a86378bed978131e05fa0bf317e52fd6299070e0f040c5e4d54435818531ca6374c6d18d631a016e0c6518d21580163c2d998cd1e06349c088800c⟩,
⟨491,0x3645a6ece8892c1e00da06c030415008703c8184060018,64,0x2bec62d0ad28e8c301607ac3de8d9e201a3d9072085220b5849d83ef806f08b810942148c880f9c0bd406a0f2804345facbc20e2114da63c043f0ead1d5836f488d96a30222349c6948d0b1aee35502d985a10b1e16e078218ca319a4d547818bd310d6061400608a6107c3c18c7298dd31b46358c6818e0⟩,
⟨491,0x1b22d3767444960f006d03601820a804381e40c2030,35,0x21a070e18ec04a2044c75698de0c8e34dcbf4175e2ea863c002117812f045df8bc20146065818680f583890c5e4d54781800f0018229841f0f0631ba6368c6b18d0⟩,
⟨3517,0x6d43647af6d6469bb3fd9d10e406d81b00c1058028012208804382000f207403881a00ac05401d00c0052027,45,0x9d020de5058a0a09e31a0c3f3c8df81922c1a231845915ce22f623587460f2822381ef43df8e5a1c8432203f981cf1db82a68c6d18d631a05fac54c8f0600de0bd4bc2086b030a00303fa89141e085f78c7818e8⟩,
⟨491,0x69b84960f207803681b00c1054021c0f2030,57,0xf6b301e238c7d987ad067c38dc7290dbd30bc61147b38d35122816b0c7687e008b810942148ec631a429903e702f501cc2a5854c8d7815805facbef17841c3816cc2d0858f0b7063c0758014831d007ac453018510d620f8c678a8f1e0c3c10c6518cd26aa3c0c006093e⟩,
⟨1965,0x1a6e12583c01b60a803c8184060005,16,0x2f020bd4bae88a6030a0cb0098883e155416dc3cd96db1e0c63341c48f03⟩,
⟨1303,0x34dd9d012583c01800a803c8184060005,13,0x51717502da8c68883f03446368c6b0626021a16e4c648f03⟩,
⟨1303,0x1a6e12583c01800a803c8184060005,9,0x18f00ea62eb85d40b690a2e1e687830f03⟩,
⟨2703,0x6c8b537a6ece8092c1e00da06c830415008703c81a00c2028,40,0x29f23d90aad954e24f6117022c843b086420204f400ed024c04ecbb015ce31e03ca07970ead1c42388870e0f301a1636f07821355001838ac6b70d8f2b781e74c6405f10b72632478198da⟩,
⟨2685,0x69bb3a024b078036415008703c81a00c2030,35,0x2ae867317ed127627a03068a7d151c17b879617eb1c382a00c780a751d6063a05478e2b0f5a145c6a08d8f15c017c40d118da31ac36ec2dc98c91adc3c180060f03⟩,
⟨2710,0x6eaf645ac8d4de9bb3a024b06d030415008703c81840b0028,48,0x296e4e4c9eb12bc1ec8602c7e69276205e46f4aa70d9e1e50322034388080a44149010d01261a4e04ec68593551c56363cade18da08761164782006f05900e8c1ed010d0f3a494022e00ed2ec063c000605f10b723c0cc6418c9⟩,
⟨2685,0x34dd9d012583c01b20a804381e40c2030,20,0x1c382a347580a961d063a2053e81a231b463586dd85f10b7263247830f030f5a145c0060d6e⟩,
⟨3515,0x3591a6ece8892c18c0c104b021c0f207103401840b005602a80c0052018,52,0x4b01b4066287db032433004718fe11fbe15d812f84fb122816b03fa806f08b8109421487ce05ea0350bed97812f325ebcbbc17e82fca2a0c70e0f0618b03c103179355001e633cc6b18d010d606142dc18ca1580163c2d998cd1e06349c088800c⟩,
⟨3515,0x6c8b4dc24b078036415008703c8184060018,51,0x59f07f08c6f04be16b093b07f40fea1170212842919102a083e700d404345facbc20e211c4463c043f0ead1b764b9888d8d271a62342c6bb98e01e08003c3d68517001835b86a0886b114c20f878318da31ac634053e85b831941684c668f03⟩,
⟨3517,0x3647a6ece883c01300790308160060029,11,0x1f383f00a992f083870c780eb031d021ac4530f06⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨491,0xd37092c1e40f0054021c0f2030,41,0x8681c3863b012881131d5a637832397e82ebc5d50c7800422f025e08bbf1784028c0cb06dd8dbd31ba636845318d6107c634053e8d411adc07ac28b87ad1e0c0e2431793551e06003c006093e⟩,
⟨1303,0x67404960f005402600f206101880a4014005,32,0x308143446608ca14c8182c6938372044c0508741836a2fd25e04c78175c2ebc5d74bad975a2ec006f40c28f061b1e2b80b6d85f10c3404342dc98c9⟩,
⟨1965,0x3647a6ece8092c1e40f006082a010e079,35,0x2d347b2154e14fe5738545080813d02a2054685ee24a03f1070e09801d6063a07831355131a25c462c0f042db617c430d05b93192145c0f5893e00183c0c1c48bd3⟩,
⟨1965,0x1a6ece8092c1e40f006082a010e079,19,0x3a0c54b0a8f104a63803d68f062db618682dc98c931ac210028b81eb127c00307818389⟩,
⟨2085,0x8c41ec0ec05e02dc1600ad0530258118036,5,0x9d0282c50508d69848⟩,
⟨1965,0xd3767404960f207802a010e079,91,0x60301311134240e597863d943230d6619441294d5100036784678afc1e501d10391822821c83b702b991bd0ab415647208e5910102a443a404e719101a1c33b8a7a02765facbe597962ec008680b88d2722363a18c780d0b25da29d053784591d583ab47580ba8129c12f04c28b6a0f5a6374c6d18d131ac20fc4200517021a18682f898d20b7263203ce98c42db62b806c798c9071218bc781800f001838ac49f098d12e207ac62c0f04⟩,
⟨2685,0x1a6e12583c81e00da054021c0f2018,56,0x272652bc2d8941629e04ef45580b5230163d90806927619103ca0797021a1a4e38847110a6d31e0342c6aa18e008b810944410ead1d60128442c058b0b42163c2dc18ca319a4d54781893e131a25c462c0f0410d6229841f0f0617a6075c0f5800c31b46358c6807ad⟩,
⟨2703,0xdd56c8b4dd9d112583c01b40a803c8184062005,23,0x608bf50d0b152a195c3298ac31c382160c760ead31bc18bc9aa8f0310d60614453083e1e0c6368c6b18d0⟩,
⟨1388,0x3645a6ece8892c2f00da03c81c40d006102c00c4052017,11,0x35dc2b606571c382160317935510d66368c6b18d0⟩,
⟨2177,0x1b4ed9085e01e40f004001e40e40700340160052027,5,0xe410fe639546a68881⟩,
⟨471,0x1b22d37092c1e40f006d02a010e079,55,0x29e4720856105f2278c3b10f6424f63cb87110f3011023ab02b60fc41e5015943c987a70c400bac08981302fd65e10bb018f0151e3b44c6693551e0626344b88c581e0821ac0c288a61e0c2f4c0eb81eb00186374c6d18d631a0186849f032c14fa0e2441f07ad⟩,
⟨471,0xd37092c1e40f006d02a010e079,21,0x2eb0fc02a64bc20e1c31e03ac0c7401d70658186853e8389127c21ac0c2800c114c20f878307ad⟩,
⟨471,0x69b84960f207802a010e079,19,0x63c0756976010b004c456f05b70f36075cc6d18d6107c63403d681eb127c6334781800c⟩,
⟨418,0xce8092c1e60f005402600f206001800a4010005,41,0xb492bf648e84f38a6814d4352016b8d0703743abc9f78ba00c4c5fa0baf18f031ac5e04bc1177f2f0835dc70a18da028c05200d10f0426aa5abcb6b96be2e6c5ce86c795bc0be216e4c64889a⟩,
⟨491,0xd9167401e60f005d02a013609104381e40c003a01880a4032008,54,0x12b05610fbe142854101131db035b8794111829782fb0c0588ca00303daca6188b30120055817581422fd65e10bb018f01d5e51244c30abf0c4c6234c2f18d61ece636893c12532e643850783000f2dae5c38b8b17360be204340c2800c113426347e20f04⟩,
⟨418,0x1a6ece8092c1e00a804381e40c0029,46,0x34686870d663c8c9de98b816a43dc47b38f2e247449e075b0eb71c261888c6d18d60bec494043088621296261475818e803d63f100eb098d03440cb0782038926aa0030b5796d72d7c075cc6295bc15c016e4c648f03⟩,
⟨470,0x35edac707981e40b2019,3,0x3420307860a⟩,
⟨418,0xd3767404960f0054021c0f2060,52,0xd0e1a3479186b331704ef47b88f6716a449e091d045c08b210ec07681d627ce2da8bb00f2e176063c075b0eb71e60384c74c17010c446368c6898d6107e21000d10f0426aa0030b578ece2dae5af8b87171603ae6314ade18c80be216e4c648f03⟩,
⟨491,0x67404960f307802a013007903080a4014005,9,0x1460264226828b8f062e6c16e4c64879d⟩,
⟨418,0x69bb3a024b07802a010e079,18,0x70e0e980c446368c6b084003d606882dc98c531920e24781800c1d9c5c38b8b01d7⟩,
⟨491,0x6b1c1e608003e81e40e206802200e004e024,9,0x7f31c7a2a6c3df8f2c31e05c04b8b170e⟩,
⟨1303,0x34dc24b07803841820a804382000f2018,59,0x4f74b3a18b430163f64b090fe822fc4600a24988d30bc61587b3923a0b584d54b5796d72e6016cc212842a03803c1022e05b8319403987830d6e0fc05cc879401eb00de0bd43e708580b1e6334781978431e03a607670185001821ac41f0e7e2e026368c6b18d003445c58b8701d7⟩,
⟨1388,0x35ed9fece8892c1fa0f307603701a00b1050024411c08804001e40e206802080e004e00c,23,0x603cc5c11262b8c4730a6388c6077438f43f98a651a103520b9717302fd663c0b8098da31ac6340b8b170e⟩,
⟨491,0x1a6e12583c01c20a804382000f2018,67,0x5124c4690301ece15b07f0967c2ce8322c6440e8c125624fc4f403b803482da428b8f2803d635b83f013552e605cd0bef0d78037e5b5c212842a03803c1022e05b831940398b990f060f9c634856005b300c401bc17a88580b1e63347818e981d9c21ac0c2883e2f0863c0b8098da31ac6340b8b170e1cfc06880eb800c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨448,0xd37092c1e00a804381e40c0018,48,0xb624ea49de8e03163e3d9849e85ac16d23ca07970bb01d6c3adc79801eb10b011700e0042a084a16cc2c785b81e086328c6693551e065b5c74c0ece01cc5e10c7817012e2c5c3841f000c2e643c1870998da31ac63400d101d7⟩,
⟨419,0x69b84960f0054021c0f2060,19,0x17984c281a3131a05200e0000c2dae20f8b990e9831b46358c6801a22e1c5c5876701d7⟩,
⟨418,0x34dc24b07802a010e079,24,0x10fe38706a901a31af05fac0df98f01d305c04b9918da31ac39f841f18d003445c58b8716d71d9c075c781800c⟩,
⟨419,0x3645a6cce8092c1e40f104c021c1000790340180060029,29,0xf671f8808b453513e72c7a33e01120a9803745fa0baf17812f045dfcbbf01461e084d540060d8f2b785b6c2f88b6417a618982dc98c9⟩,
⟨448,0xd3667401e40f107403841b40d80648280136098048022010e0760300100070032,22,0xbc485482eb4154c0f486b326d22c684f38b521690614c7020dc81f4e00305b215f90c4c16e4c64963d⟩,
⟨471,0x1bd6dd4e9b02fc11808003c81e20e806d03601a00c906302e81500a004382000f407602000e004001f00d806402e00a,15,0x558079696fc221e2d2c5868b482a9c15682ac834f021a00303130b64⟩,
⟨448,0x6f5b753a6ed36674049612907903c41d00e106c0324150098048021c10007303000e0060029,47,0x2c4020904111e5a0a644598dda01141a94359867703ae045cba8975e0a265fd4bc1177f2efc18bcade0ae0021a0614006032c071257e4b1e87a608b863207650fc11f8a3f2c0e009a21d924f9c5e986260b726324b6d9355⟩,
⟨471,0x69b01e20e807383841b40d806483041740b7050021c0c0040,15,0x584c701911829f86280c45986130b261385a40b4916c857e4b1e9708⟩,
⟨471,0x69b01e40f107403841b40d806483041740b7050021c0c0040,7,0x5bf088781d716902d90afc963d⟩,
⟨491,0xd3769b33a024b08c02d815007301c00c005c0290100064022005,15,0x8fcba597510a281a94044834f001e04340c2832c0712279c4598ae0⟩,
⟨448,0x37adba9d3769b33a024b07903c41d00e106c0324150098048021c10007303000e0060029,36,0x1e16330c5f002a005c82f68ba8179700345d74bad808b2a9607ac459814113ce075c0e00c582b782b80b6d810d00180cb01c48bd327ce18982dc87a608b86320c648eca⟩,
⟨448,0x1bd6dd56bd34dda6cce8092c1e40a8048021c1000790348180060029,19,0x3b30b21964103803b14c7608ab24423c100d105f10b7263247818e8631d422806d78f06⟩,
⟨1303,0x19d012584001e40e807083401920b0050024410e060,4,0x1b903dc481a8fc4⟩,
⟨448,0x6eab5e9a6ed3667404960f2054021c1000790348180060029,41,0x34f0060075c28b0d6e1d8a0ba854a18ec2f085d80ba988ab038011703d312210a2e4f9cb1e95f91b5e3c1878215bc2db663202f8810d030a0030196038916c82f4c31305b931923c0c0d10e86⟩,
⟨1388,0x3645a6ed3667404960f2054024010e08003c8180060029,41,0x34f0060075c28b13e719ec08903050d6e14d42a5022e07a61e0856f0c64010d17a61898743088c11145d4cbb002ea2f0863c00e001a3034435dc6c796db030a003019603890be216e4c648f03⟩,
⟨419,0x1b22d3769b33a024b07902a010e08003c8180060029,29,0x791adc08b47d98f671ee2494093c8fc40ad863c00e00e8603463c101c49355001856f05b20bd30c4c16e4c648f03034435dc6c796db⟩,
⟨331,0xda869bb4d99d012583c81c20a8048021c1020790340180060029,50,0x20887d0053200c004481eb069e279c0eb8e3a0a2626887318e5119f035a06b70a6a08b8052c3d312211e0806886c795bc2db663202f8810d030a0cb01c48bd32f125df8ba881ba2ebc5e08bbf97e82f02051800613e70c4c16e4c648f03⟩,
⟨331,0x3755b22d3769b33a024b07902a010e0790340180060029,29,0xf8a0a2e3f100a593e72c7a08900dd17e82ebc5e04bc1177f028c3c100060d8f2db62d905e986260b72632478181a21e60068cc7698ef⟩,
⟨448,0x34d8136094044016c07601d00e0064030014808003e01b00c8044010005,8,0x532103004585481166154c0a089e7⟩,
⟨331,0x1baad9169bb4d99d012583c815008703c8180060029,53,0xecc2c8659040eb81c000600ba84d105142ea05e0471897892ebc5d74bad0a9408b81e9828b93e72c7a39e86b2888a111836bc743014b1e0c3c1031795bc15c063202f8810d030a0030196038916c82f4c31305b931923c0c0d10d771b1e5b6c79801a3⟩,
⟨331,0xd9169bb4d99d012583c815008703c8180060029,31,0x3d9c93c84590f4e08b454a00ed026001e46b281462f085d80c78014b03463c101c49355001856f0b6d98c80be22d905e986260b72632478181a2⟩,
⟨419,0x6c8f58da6ece8092c1e40f1074032415009804802000f4076033015807a038018009c010005,37,0x18a013522c38aad95ff19143cb80460b0d05320d3c2ad04090aa60ad42b98030022e11703d303890c5e63200868b6417a618982dc98c931ac6368ba997602ff463c0c7407f5⟩,
⟨121,0x6b1b4dd9d012583c815008703c8180060029,39,0x3dc4827925024f23f100d18d651adc01e428b0eca1d9234f444b0e8605e80ba80a3178431e063a00a58b6417a61898c6b18da1e080688b6d85f1021a0614006032c071216e4c648f03⟩,
⟨331,0x1b22d63e7404960a804c02000f207001800a4010005,29,0x56104a22a44175003e02265d64bf597842ec038d8c78088a111822340d00d271a92342c768861525da003c6c796db0be216e4c648185⟩,
⟨419,0x34dda6cce8092c23011007903c41d00e106c0324150098043818008003d01c00c004e008,19,0xc01a7845c0f4c075c28b93e72bf22d9031303892b785b6cc64010d0b726324006163d⟩,
⟨471,0xdebeb235360f207883a01c20da06c03241820ba05882801360870300090032011,12,0x1582fb064411181bd46180c0f15292a500030b1e95f9⟩,
⟨491,0x7903c41d00e106d03601920c105e02e816e0b0050021c0c0040,14,0xb0994fd1c064460c27110f31166184c2c8b4d16905538b1e95f9⟩,
⟨1388,0x1b23d646a6f34424b08003c81e20e807083601920b005001e80ec06001f00c004001f00b8044010005,15,0x6228c4f8df0161c322004602990d0e1568204868d0c5e5d4cc7818e8⟩,
⟨471,0xd91eb23537a6ece8092c1e40f107403841b00c9054026012008703d01d80c005602000e0060029,38,0x5f00c6d1e16330c15282a00030022833b856c03ae0ad49f395f906b0045c22e0b330f4c18bc9aa95bc2db6632008697532ec00ba817a178431e063a019603890b7263240c2800c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨331,0x69bb3a024b07902a010e08003c8180060029,44,0x1ee249b0929904f1f88075cc6b01a3153c58f428b0eca1d9234f4443089605d4051816c17eb2f085d80ba998f0153a63a00a58f041d7e0688c6295bc2db604340c2800c06580e242ef05f10b7263247818079⟩,
⟨419,0xd916b1f3a024b05402600f207001800a4010005,30,0x2af850a04a20ba801f01ac02265d64bc217601c6c63c0445088c111a06806938d491a163b4430a92ed001e363cb6d85f1021a16e4c648185⟩,
⟨121,0x34dd9d012583c815008703c8180060029,23,0x6b028b0d65112c0518bc2176031e063a00d1814b00f23afc0d105f1021a0614006032c071216e4c648f03⟩,
⟨331,0x33a024b0bc82600b004401c0090010005,8,0x7b45d7800997e92fcc04342dc98c9⟩,
⟨419,0x69b03e01c40e004001e20e806a034018a0c10540280080031,9,0x14d413185848a78961d2a3c54745a9098d⟩,
⟨331,0x1b22d3667404961f00e407103800f207883a01c00d0054028013008804381e40c005802b00c4048008,30,0x1ed00862ec063c06d7860c1e60068c0a58bec22f8446c6948d32044835c07830f040018363cb6d85f10c4c16e4c64895131a22afcade0ae0⟩,
⟨331,0x1a9ace8092c1e40f1054026010e07903000c4052008,47,0x4ee05a90156151422583598516007c06b0bc2176031e063a00a590351adc08b47d9965131406184c2c8f641ece450893c925008b811644a88abf0c4c1290c6b0f0426aa56f057016db319017c408685b931920614006098d⟩,
⟨428,0x33a0098048016007403101700a4014005,7,0xdd0bae049a037c1170c6418c9⟩,
⟨471,0x3645ac7ce8092c1e20a804c021c0f206803000c405200a,19,0x3dc46e792531f8806b00a1163d0084185470b0f040018363c57016db065816e4c64898d⟩,
⟨1388,0x6c8f58f9d012583c81e209804382000f206803000c405200a,32,0x1ee23ecc230845c08b212681bb0d162c7a33f01118151153a2a603060f041d7e363cc628ae02db663202f8898d2fd60508bc218f031d016e4c64800c⟩,
⟨1510,0x1b2307903c41d20c9,3,0x5bf8b26964f⟩,
⟨1965,0x69bb3a024b07902a012008703c81a00c0029,57,0x13c51c083b2cc4484e330be44605f6007c011207a412b8e6319f45de89f3963d06e8182830a0d6e093406f8535045c166621700078d8f318a56f057018c8021a5d800a102eb2f0863c0c7405f1030a0030798056c0bcc075cc6d014b065816e4c6480791e060e240d10f04⟩,
⟨1303,0x6b1f3a024b0bc04601e40e806802c0140098048821c1020790340180052027,24,0x135a3b6cbf007df0ac2182c0dd0d27022608b411186141ece145c9aa800c1b1e56f0b6d85b931923cc07e20f04⟩,
⟨471,0x34dd9d012583c815008703c81a00c0029,32,0xc280b2092987a70a2e49e43d685e60ad80bacbf597842ec063c0c7401d71e08363c2f8810d030a00304c698da029601e419603890b7263240d10f03⟩,
⟨1303,0x3645ac7ce8092c2300f2078838416009804381e40c0029,17,0xf7108c2116482781be01dc383030a800c1b1e5b6cc6405f10b726324b1e8f04⟩,
⟨124,0x69bb3a024b09b04601e40f107403841b00c905e02a013009004381cc0c003801880b0052026,28,0x30bc4460c280bec16a401f058d00890fa422b424e01eb27ce57e422e0b3310b856f057016db3188632008685b9319200304c6963d⟩,
⟨121,0x1a6ece8092c1e40a804381e40c0029,39,0x3dc482792531f8801f04650afc1a2c145869308960a2e5e38bb0163d31e022183ee088d1d0c075cc6d014b131a01e47820ebf03446314b6d85f1021a0614006032c071216e4c648f03⟩,
⟨124,0xce8092c2520f307882600f206803000a4010005,36,0x169257e491d09e70c4c06b85350d4805ae183cc6b0cf831b438500dd18de27de63a0bf4175e31e05e04bc1177f2efc5e1078213551b1e56f0b6d85f10b7263247671739⟩,
⟨331,0x34d81f00f0077838019607983c41c20da06483041600af0530280130091044021c0c0040,18,0x70213b02c4c446812f951e25b853c49dc0b4916a457e4007800c2d7c2cc87ef9279⟩,
⟨430,0x1a9ace8092c1e60f1054026010e0790340180052008,68,0x16922798533860f05ac341c1018201191659f088d117b17d80060bb018f0059863a09798d711c28052cc0918a0310a61847b20f661eca3d9c8a1127911940240928045c08b222cc0ab0951157e189825218d61e0c3c109aa8d8f2b782b80b6d98c8021a5abc76716be2e6005084c681460fea0bac03e05f10b7263240c2800c⟩,
⟨124,0xce8092c1e60f1054026010e079034018005200a,53,0x7df1db038f479402032cec322cb32167c2234097c7ef06b30aca15cc00c003e02260f68c5c17eb2ec03dc49298fc431e058f40d617011c260758c6d01ae0fea26341758142028c01f0782000f318a2b802f8810d030a003019605b931925c38b8b1730⟩,
⟨430,0x35e99d008c03581a809804801e4052005,7,0x182868381be14d417c42dc98c9⟩,
⟨331,0xd3668f83e01e00ef070032c12807983c41c20da0648280130091043818008003801800a4032008,13,0x8e60282052c3fa82ea030a00307e209e716922d90afc8626⟩,
⟨121,0xd3767404960a804381e40c0029,57,0xd6e223000f80d1814b0d66406cc0918a0310a6184c2c8b491ecc3d9c8a1123a1f8806b85b215f927ce2f4c55f862631ac5d7cbc198da1aee38d871e963d112c22284460dad1d0c01f0b5f0ece2d5e01e41960f0407124d5400601a21b1e56f057016db0be216e4c648f03⟩,
⟨124,0x1e107b03a01bc0d806b8340192087,7,0x46007e2985e25a86220c43111b⟩,
⟨331,0x6c8b4dd9d012582a012008703c81a00c0030,51,0x2ccc02293e70d0e38106f4007c2d723cb476d8edc1e605954305860c31bc5fa4bca17502e8e63c0baf175d2eb45d80077006308b81e989aa800c319017c42dc98c931ca63749768d0b1e06363c70616db2c7a3858c6d18d6108001e40d10f04⟩,
⟨331,0x3645a6ece8092c15008703c81a00c0030,16,0x1ee2494c6e788341f88052cb1e8e161e080688b6d98c431b463584200079⟩,
⟨419,0x19fece8092c22010007e83841b00d005882a014006001800a004001c00b8044010005,13,0x14cc1000469804583e21c060a649d484090d0e19dc31798c9⟩,
⟨430,0x4001fe0e106e034017c0a004f825811c060,2,0x6ec93ca⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨419,0xdd5e9bb3a024b05882a014009004381e40c0030,47,0x1acc0d70b1a083a033c37982990d2a022834681a31e5c1c1838a8bb80ab8211040998d231885d4cbb6979600c615cc08b85f11adc58f430a00ab08b86320bb018f00f4c0030c6d18d6108001e46c785b931923c0c0d10f04⟩,
⟨442,0x8c02000f107403841b00c9058028010e060,12,0x2c2e5848b0d151d1c06446088798a031166184c2c963d⟩,
⟨471,0x1a6ece8092c1d00c1054028012008703c81a00c0030,50,0xa8a189e29b8622466014b11c08291815013b826d24ef404481e910102d485a41853037457e45e993552db65d4c03181001e0c35b8b1e861401561170c64176031e01e9800618da31ac210003c8d8f0b72632478181a21e08068cc74014b⟩,
⟨198,0xd3767404960f2054028012008703c81a00c0030,43,0x5ab4b530e031c086270c4480c62a403cb838a8bb80db21c1859981d7034617c42f3179602003c186b7163d0c2802ac22e18c82ec063c0c74014b0f4c0030c6d18d6108001e46c785b931923c0c0d10f04⟩,
⟨471,0x6eaf3a024b0f004001c20d806801f80f806000c804401a005,14,0xb41967c1bd031bc34389e801180228044935531925d80c780f2e⟩,
⟨727,0xdd5eb235379d012587802000e106c03400fc07c030010406002000c805c022005,17,0xd9e0734384033b96830812330014c82a003ae18bc08697532eda63c00318f2e⟩,
⟨1303,0xd91eb235379d012588743e01c808003f41e40f106c032410e07e03e006402200d,15,0x5bdcb34167c224259e46378c8813d00230044800c0bcc5d80c7818e8⟩,
⟨198,0x69bb3a024b07902a012008703c81a00c0030,54,0x65c96832d0e446820e8cc005320a8028b989e30bc61b0c449888310c0b5c7970715176e2ee036c870616664f9c063163d0c2835b808000ab00c6045c22e07a61e0c3c1000601a21b1e63202f885b931923c0cc6d18d6108001e4ba997602f2c63c0c74014b⟩,
⟨509,0x1b50d91e74049610007f83c81e20d706082c012208703c81a00b0019,20,0x2c3a5c18a8e917c03fa6280c30806f1ee20b6c928000c0bcc5d80c7818e81f8849e488d8f04⟩,
⟨727,0x10e87f032018c08003f41e20e807283701920c505d02c0122088,6,0x8a194d22c1c4ea0a809279⟩,
⟨509,0x6c8f58fa6ed1fe7404960f2078838016009104381e40d0060,63,0x4ea89b315d52ac04430b8316f705ae45f06cf185e1ee26014c078522313a626cc5018bc309662d8037951f2a405ad41600b890bf41e085b501fd1e5c63b476d8edc22363cc0763060b047a29ac6db82231ae218509aa8d8f2b785b6c2f8810d0b726324781800c0bcc5d80bf598f031d03f1093c8f04⟩,
⟨198,0x34dd9d012583c815008703c81a00c0030,21,0xfb3206a3dc492981fd24f220d07e200c60bcc052c78201a22db66310c68883f31b463584200079⟩,
⟨331,0x6c8b4dd9d012582a012008703c81a00c0031,44,0xf83810b5c8f2d1db63b70b2a860b0c186378bf498f02ebc5d80afc93e701dc2da822e094e00182b80c6405f10b726324c68883f31ca63749768d0b1e06363c70616db2c7a3858c6d18d6108001e40d10f04⟩,
⟨331,0x3645a6ece8092c15008703c81a00c0031,15,0x3dc49298dcf1f88052cb1e8e161e080688b6d98da31ac210003c898d⟩,
⟨731,0x69bb3a024b07402a012008703c81a00c0031,48,0x2a3a6278a6e18892962381052313b826d24ef40f4880816a42d20c2981ba2bf24f9cb1e86141adc02ac5b5045c129c1e987821355001806886c78ae02db663202dc98c91e06634441f98da31ac210003c898d2ec063c0c74014b⟩,
⟨198,0x1a6ece8092c1e40a804381e40d0060,21,0xfb3206a3dc492981fd24f23f1016d85e6029626340630f0403445b6cc68883f31b463584200079⟩,
⟨331,0x37adba908003a01c20d806b834014008703c81dc0c0037,7,0x1f070216b91e5a291c76e0f04⟩,
⟨731,0x3645ac70f006682000fd06d03601a80d005d0280136060,5,0x1356275237dc7018e16⟩,
⟨1303,0x6c8b58e10007e83c41d00da06a03241740b0050026c10e060,16,0x2c245c30a88951d22306278c2f18563112622016d963d303e06e870b0e0c⟩,
⟨1388,0xd9169bb3a024b08c83a01820a8050021c0f2060,50,0xa84989e2bbc5784c44807c1c085ae47968efe1e4e145c548814b1010552c5a90b4830a606e8afc884417a64d54ade05f131ca637430a85b931923830b1e8e1603443c10b5412ed1a4e342c78198da31ac210003c8d8f2db65d80bf4975e⟩,
⟨1965,0xd9169bb3a024b074030015009004381e40c0030,54,0xae2970331685af4c43807c1bd04ea49cc96b90d0e3cb4798004517700d2036c8b331e0c0e249aa8ae031ca63749768e0c2db658f470b01a21e081e9803197472eb45d40bae97942ebc6378c78176001dc1170c6405f10b726324781800c31b463584200079⟩,
⟨1965,0x6c8b4dd9d012583a015009004381e40c0030,16,0xad84f9c3d680ee08b80030c6405f10b7263247818e1631b463584200079⟩,
⟨1965,0x3645a6ece8092c1d00a804381e40c0030,16,0x1ee2494c6e788341f881eb4b1e8e161e080688b6d98c431b463584200079⟩,
⟨2175,0xd37092c3e01c40e004001e20e806a034018a0c105802a0140028,9,0x14d410745848a78961d16a45478a8e8bd3⟩,
⟨2177,0x36a1b23d3767404960f607403801820a8050021c0f2060,57,0x167c18ce5a1486e90e40436396840409e81e5029e8ad48a322bfc3cc043f98e62fd634a469382231ec856f09aa9859314062c88be18611ee220d0c62127908b8068888d823d1ae25b6c22c80ed0c286368c6b084000f2363c00605f10b725d80c7818e81e066320c648f04⟩,
⟨2365,0x69bb3a024b07903801500a004381e40c0030,47,0x3cb85dc151f0db21c543c10b6a11025adc7d998a01ee2634441f9796047a35c4b6d845931da3b186db8834318849e422e00ed0c286368c6b084000f2363c00605f10b725d80c7818e80f5a3a180630f033190632478201a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2365,0x34dd9d012583c81c00a804381e40c0030,74,0x9d513662baa4430ab017062df20b5c8be185e300a603cc4e989b314062f0c2598b62a3e54806cf0f2e2d6a5adc2910bb81e601c542fd006f0ab82da816004e724a01e9c49e92791068446c22e0459047a03b41118d710c283c109aa81a21b1e56f0b6d98c4319017c408685b931923c0c00618d1107e6368c6b084000f25d80bcb18f031d01eb474300c6⟩,
⟨419,0x69bb3a024b07902a014009004381e40c0030,53,0x110e313c6178c449888310c330070202a026d202240f4880816a42d20c2981ba2bf22da816c0d651adc04000558063034611703d30f0626aa0030b6d98c80b72632478198d1107e6368c6b084000f25d4cbb018f031d01eb474300c62c7a24f40d10f04⟩,
⟨419,0x34dd9d012583c81500a004381e40c0030,15,0x3ecc81a8f7110683f100d196db318801e474300c62c7a24f40d10f04⟩,
⟨419,0x1a6ece8092c1e40a804381e40c0030,23,0x1b646b28b3301564f9c23092530f4e068c49e97962ec063c0c7407ad001817c42dc98c91e0601e474300c6⟩,
⟨1965,0x6d43647a6ece8092c2f014007b03a01b80d406303001600a8050021c10007903a0160050010,42,0x95e119d0d0e1158c10869515f8602c36f11bf29a840bc471883a2c244430b840e5a14f463102f885b91ece56f0b6d935530b245f0c308f7124f211700d1045931906324782078216d4634441f8f03⟩,
⟨2177,0x34dd9d012583c81c00a8050021c0f2060,61,0x17062c3a3cb8a8f151d17703cc03d68d9e16d414884408bec2d6e45f07d998a030c23dc408698d1107e3a184c681a31c2c349cc768ec61b6e5e58bf5911b2d4634a41118d712db6116493c845c01da5d80c780daf018c3c1800605f10c286368c6b084000f2363c2dc8f033190632478201a2⟩,
⟨2365,0xd37092c3e010007883a01ce0d006682c0150028,5,0x83a29ea5350a8f151d⟩,
⟨2366,0x6b234dd9d012588c029c0f107603a01ce0d006682a012205d02a80c4050017,27,0x15681ff067718b8324434c84101902238c41d165e198053d4748150c2a3618bcb6d98c4107e6358420098d1b3c6194c3598a0⟩,
⟨2663,0x1ac8d3767404962300a703d81e20e8073834018c0c5054024410e05d02a80c4050017,13,0x10e3107450c8a6a1724127c24f4b091708131a34a4c2c98a0⟩,
⟨2664,0xda86c8f591a6ece8092c4601780a703d81e40e806302a012208804381e40ba05802a80c4050017,19,0x3cc0a8e8a7a2c3a3968b7e0a6722f86280c3085f10b726324781898d1a4e49e478201a2⟩,
⟨2685,0x3757b23d3767404cc24b11887c02000f207883a01ce0d006482c0150028,13,0xf2829b83cac79714b12cf85c18a7a893d2a105478a8e9708⟩,
⟨2703,0xdd5ec8f4dd9d0133092c46210007b03c81d00e706e035018c0c005802a012208804381e4050020,23,0x3ca08d706df237e238ca588fae22186178c2b189d313629f4c62179631e049e478201a216d4634441f9708⟩,
⟨2830,0xce8092c2800c004001f40ba05502080e0040017,6,0x2ac86770e461a7457b862f⟩,
⟨3034,0xd91e9b83e01be0db03f41f00f607903c41d80e807383401800ba05802a014209b04b021c0ee028,13,0x13ac13842748a2114f51010546c524151f31b4635842018e7⟩,
⟨3034,0xdd5ed43647a6ece8092c4620f607903a018c0b0054028410e08003c81600aa028,57,0x13ac13842748872080822182920c4e972d17b45c947940b0e151e39682b90a7a15223c189aa95bc31b463584200d291a4e639cbcb17eb08b249e478201a216d4494022e00ed3190634441f857309ce3678291006f05801e9c2f89760021a16e4c648f03001863c0c24184d⟩,
⟨2177,0x1a6ece8092c1e40e0054021c0f2060,75,0x552cab00a8f2df20b5c8be185e313a626cc5b151f2a403cb85c60bb81cf43cc05ed1805301e29a06cf16b70a4417e80378b6a09ce0b0092807a7110249e422e045901da446cbf597b42ec063b4b5198f01d8c34a46d78e161b6e088c6b886141c2e3c1878201a21b1e56f0b6d98c80be204342dc98c91e060030c68883f31b4635842000791d0c03184c681a3⟩,
⟨238,0xd9169bb3a024b07403041500a004381e40c0011,11,0x15b0077000c0be216e4c648f0331b463584200079⟩,
⟨238,0x1a6ece8092c1e40a8048021c0f2060,52,0x29c829f4a8f110e313c6178c4b18893110621870213b826d24ef40f488082a962d485a41853037435b8076976031e063a007713e72bf22da822e094e26aa003057016db319017c42dc98c91e06634441f80791d0c03184c681a32c7a22040d10f04⟩,
⟨198,0xd3767404960f2054021c0f2060,15,0x3ecc7b8903524a63f10077163d110226340d18e86018c3c100d116db⟩,
⟨238,0x67404962300f004001e20e106c03241820b0050024410e060,19,0x4130aa58df1168e4d58c0d1369301438106e6963d30b261845a90bd324745b6cade1355⟩,
⟨238,0x1a6ece8092c1820a804381e40d0060,61,0xf26192a0774a67966418ce2020aa5883a2cf8556ca7816841e5c3b6c305860c1a2c03b85a90a8917a65cc0b9917eb24743d989aa95bc2db662e0c5f0f7110686310b1e81a208b81164c640f0408c203b4bb018f02e025c58b87000c0be207582dc98c9318a3c0c70980c631b463584200079⟩,
⟨238,0xd3767404960a804381e40d0060,61,0x1ae27783f786cf06b32a960d4c34696640d0e59f079216842de415ccb3b0f2c1e5c139c5c48b850f042da80770389021a634441f97302e6462e0c5f0f7110686310b1e81a208b81164c640f0408c203b4bb018f02e025c58b87000c0be207582dc98c9318a3c0c70980c631b463584200079⟩,
⟨419,0x1a6e12587c03dc1c80e207001f40f107403981c20d406483041600a8050024410e028,16,0x2cc8552ca6a155b10745390b3e14f120945478a8e8b5210fe57e45e9963d⟩,
⟨430,0x1babce809f84961f008003e81e20e8070830016008003c81740b005502080e0040017,10,0xa8896641e5015c85870a912f2c5facc780d27⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨430,0xd376740496100054021c0f2060,69,0x83a29ee53707970b8c177039e80d716ea1c0c36782910d162a3c54740dd0f062e643d98273806f05901e085b501a31d0c03b8c50189a30c261647b8963d08b248e8b6d95bc26aa20d0c62046108b803b4c640e132e605abc0d10f0431a220fc08685f103ac16e4c648f03318a5d80c7817012e2c6368c6b084000f25c38063000c⟩,
⟨121,0x69bb3a024b054021c0f2060,67,0x2c385ce8d081c9634f87970b831e502a446a716f32de43cc00d704e70f042da80d18e8601dc6280c4d186130b23dc491d083408c2117022c80ed2fe85facbcb176031e058f4b808e1303ac5cc8b9817162e1c3b38b5780c631b46344c6b083f108001e4782135503446314ade16db318863202f8810d0b726324781800c⟩,
⟨198,0xd3704a01e20b10340100032005,3,0x518409898d⟩,
⟨238,0x674025009804801e40d005801d00a4014005,6,0xd6049c01ac1170c6418c9⟩,
⟨419,0xd3767404960f206803041500a0048021c0f2068,82,0x1f004ee19100a683dd020403164e582008e3126ac1acc471883a148213789de94f01010552c5a90b4730a26074a900f2d1c4436f006315fe17a64d54ade18c4021a0c58031975a2eb65d7cba80f270c404888b2a8ec5150217c491081a21e0820fc6a492ed1a4e182c68598da31ac210007717812eba2b801c498e831e05d806c796db2fd25d78055845c319018683ce8079001816e4c648f03⟩,
⟨400,0x34dd9d012583c81500a0048021c0f2068,59,0x640150008c2a96330064416402c7258dc0d18f2d16663b6c5390b931db8182c68598da31ac210007718ec1d8a3c9c54086201e080e2475f81a21b1e2b80b6d9222062c018c2f897682eb65e04ba817872eba5fa4baf18e831e05d80055845c319018682dc98c90f3a01e4781800c⟩,
⟨419,0x34dd9d012583c81500a0048021c0f2029,58,0x5a401c02a1c00c06450cea1e6006340648b6405c82a4028989a21d921290c6b0e3631b42ccc445088c111a05340c298ca319a18bc75f81a215c05b6c2f8810d00c65d6cbaf98f02ec05e24bad17812ea05d74bf4975e01561170c64061a0b7263243ce80791e0600307430190⟩,
⟨428,0x1b4ed90ebd3591a9bce8092c3e01780b004001e20b004001e40e806102c00e0040011,7,0x54206600e59091229e878218da⟩,
⟨428,0x37adba9d90eb235379d012587c02f016008003c41d00d005801e40e806102c00e0040011,18,0xb8197142e183cb47130e2203585478a8e8f061aee63a06c796db31d86378c6d18f0⟩,
⟨430,0x6f5b753b21d646a6f3a024b10e85e02d016007903c41ae0d004382000f207403481840b003801b80a0040011,29,0xfe5285a32e4b4096851caa3cb46600e59102a291c76e048914f42a4462c0ebf1aee63a06c796db1d0c63b0c6f18da31e0446c782186c⟩,
⟨400,0xd37674049610007903401820a8050024010e079,69,0x11a9238c53709ab14e010744ef4a780f2d1c4c38880d715a5282c20205a90b4e31682d20c29981f3138626cc5001ac1e0c4d54ade122224420c5803185f12f9c5d74bf4975e2f8e5d70743019031a220fc9768d271a166368c6b084031d063c0bb00d8f2db62f4c11c00ab08b8632030d05b931921e7403c8f03001821100d101a3⟩,
⟨448,0xdd4e74049611908083c41820790308160040011,12,0x9b227a0796873e1e4e28e8aff95fe1e605d80bf4975e⟩,
⟨1388,0x6c8b58e20903a01840b005602a8134028005,3,0x14701008c96⟩,
⟨400,0x34dd9d012583c81820a8050024010e079,36,0x32007009111637191015b06938d4925da342c6c796db31b463a0c7817602eb602ac3ce861a021a635842001a3062c018c22e18c8001801e42f885b931923c0c0d10f04⟩,
⟨400,0x1a6ece8092c1e40a8050024010e079,21,0xba80db22ccc25e019003465e50baf00ab08b80030ade0ae0319017c43ce861a00f216e4c648f03⟩,
⟨416,0x33a024b04c01e40d006102b00a4014005,29,0x4f103082330465060b14c8349c1ba0cf802840680540862f1b1e2b802f8810d030a5d68bad975c2f025d74bf4975e037a18682dc98c9⟩,
⟨419,0x33a024b0f803c41d00d005802600f206102b00a4014005,30,0x79695211c4c388855f8a901daa635871b18da31d42228446088d11400680bf498f02ebe5d78bb001bd1e0c3afcade0ae00be218682dc98c9⟩,
⟨2177,0x1a6ece8092c3800c105802a014008704001e40d0028,19,0x556c5a90f2e10102a28c740a85146a36f0b6d85f10c3401e42dc98c91e062f4cc6b0840⟩,
⟨2664,0x69b84962300e003c81e20d006082c01500a004081e40c2028,22,0xb8a0f202df85370a62883a29e25478a8e8b521c4238887980bd33140594478218e531ba6368c6b0840⟩,
⟨2685,0x69b84962300e004001e40f106c83241820a8050024410e028,22,0x8be161922383eb8b7e180a29a85314815083a29e25478a8e8b521f8849e45e9926f30b26184c501651⟩,
⟨2703,0x1bd6dd484041e20e006082000f206102c015408802000d805c028006,11,0x94051d07442eaa5f98be3051c1a443c9caff0d27⟩,
⟨2710,0x6c8b4dd9d012584601e40c1054028010e079,67,0x3d7cb3e10e41cb21a1c6458c88101027a053d01260a3404ecbf58a8f31d8349c762911b152c342c76892ed31c018bc0078d8f1c566394c6e98da31ac210053415a914fa068c6a0965131400e248278f6426aa62c87b8926f24f23f100c80f042db656f00d1057309ce01bc164010d0be218682dc98c90f3a01e4781800c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨597,0x34dd9d012584601e40c1054028010e079,82,0x748143107e2238c872111c086c095420494eb16345bec72a97882ef83b7033b8b4c301c33d867d0cfc152229e8548039c2a9c3dd02920ed82fd65db440409e807463ca0c780a3d31d02a5803782c809ce0f68317800f1d7e363cc6205f1021a1e7430d05b9319213985e998b2107e29a0aff0a7d03463504b2898a000f200307818389209e3d90ade13552db63dc493792791f88064078201a2⟩,
⟨597,0x1a6ece8092c1e40c1054028010e079,52,0xa382fa06910e4131d8342c53d0ed831bc63a0bf48f2731e05d78bad976004aa57f853e888114d06394c6e98da31ac21000d18d41209e5944c500f641ee249bc1c493551b1e56f0b6d85f1021a003030d00790b7263247818fc424f2064078201a2⟩,
⟨419,0xd3767404960f2078830014009104381e40c2029,23,0x35040d1904f31403e288a1127531e02da8bb0014d037a0e249aa800c2db618682dc98c91e063f1093c8f04⟩,
⟨1078,0x34dc24b11804001e40f106b83401920b0054022010e028,12,0x127a5848b7e161d22f8446cb54185930c25474b2898a0⟩,
⟨2664,0xd4de74049623011287601e40f106b02a013009104381e40c2041,31,0x5bf088e0c8716e845f0b2f18e82c325aa47f692ed2d685a7078318c51c5618682dc98c91f8849e4c6d186130ca61acc389651209e3c10b6d8ba8⟩,
⟨2685,0x6f5b755a6ece8092c2f00f2054028010e079,73,0x9d0282c50504040456148e5108a680f2d2a365470a6a083a2c244430b840e59152229e878318c80be238ac30d04e631ca6374c2c98a0318461145d416a82d6e4b98827843622f8446c5340b6a31a220fc7b28f672b784d54b2898611ee220d00d18079318849e40d10fc403203c10c7618de1a4e342cc7418da31ac189812a85b931923c0c6c796db⟩,
⟨2710,0x6c8b537a6ece8092c46017907b03c81e20c9063030015009104382000e806102c01580aa038014008002e014,24,0x2df8299cb0706d919105e542b6051c2f5e5fa8bf317e5001863685b518d1107e2fb08be12792ca261847e218e0⟩,
⟨3040,0x3755a6ece8092c1e40a8050021c0f2017,57,0x6d914ce1488bda17961cb229f453d0a960be20434006079d0c3463745d40d412d6e413c5f6117c223629a05b518d1107e3d947b395bc26aa5944c308f711068068c03c98c424f206887e201901e086380c7618de1a4e342cc7418da31ac189812a85b931923c0c6c796db⟩,
⟨2685,0x1baad3767404960f2054028010e079,15,0x5fa453e975e2ec0139c5f005f1021a00303ce861a00f216e4c648f03⟩,
⟨2663,0x1babd916a6f4dd9d012588c01ec0f206302a012208703c8104062028,35,0x5bf0b070a67191014885ba0d0b31c0363cb6d8e2b31b461c45d40bec22f849e4b2881a230c23f1078217b409ce5d80c7805f1021a00303ce861a00f216e4c648f03⟩,
⟨1965,0x1a6ece8092c1e40e7054028010e079,62,0x343939f1e501a543d686df0dbc393447196121c8e4430b8404e630b25aa08be186131da29d853386d92f2c1e74b5b904f223629a07b28f672b785b6c9aa98d60c4c3b1854817eb31e059442f88a7d31403dc441a18c424f23f10782061a0b7263247818ba816d4634441f81a30320095403c81a2⟩,
⟨400,0xd3767404960f2054028010e079,56,0x19102dd06868d2714f4583872d16fc0f5a299cc768ec615201b64bf5979631e029f48be16b7223629a05d4104f2ca261c4c308b6a1eca3d9c7b898d1106820fc0d198d60c4c095493c8fc403203c109aa81a21b1e56f0b6d98c40be238ac3ce861a00f216e4c648f03⟩,
⟨419,0x69bb3a00f307883681740a8050026010e0790308168074029,39,0x2cc87ef8f2d0fea05583130e22018c0bac07718d614ee2274c6d0d7731da6378c7418ef2fd263c0baf1760026405340de832c030a3c181c4800c0be21e7430d05b931925cd8b9d1739⟩,
⟨597,0x1a6ece8092c1820a8050021c100079,58,0x4f40c8b14921cc843f8cc02cf844607f68e86110263143ce97302e685f2c7b2185930c262807b892f31eca20d0c62135508b249e422e00ed2ec063c0b8098da31ac21000d196db15c056f06c797162e1c00302f8861a0b726320c648f0403443c0c7830e2b00f25abcb5f0190⟩,
⟨597,0xd3767404960c1054028010e079,57,0x154b209855387930b4e1c423cc012a83a317a604343ce98d1107e0f687b2185930c262e07b892f31eca20d0c62135508b249e422e00ed2ec063c0b8098da31ac21000d196db15c056f06c797162e1c00302f8861a0b726320c648f0403443c0c7830e2b00f25abcb5f0190⟩,
⟨400,0x69bb3a024b054028010e079,55,0x59f07f68c8b1d0c27a05ba0b8602a62ea05b5025530e261847b28f71106849e422e045901da5facbb018f02e026368c6898d6107e21000d197342e605c58b8716be03203c187821355001806886c798c52b782b80b6d98c4319017c4715861a00f216e4c648f03⟩,
⟨48,0x34dd9d012582400f20700308100052005,48,0x116004c33e068d17b23884018018d01922a402898d260948635871b18da1114223044680ee030a316078203893194633457005f1021a018cbaf98f02ec05e5cbad97812ea05d74bf4975e01561170c64061a0b7263243ce8f03⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨238,0x1a6ece8092c1e40c1054021c100079,69,0x142d21c85a1472a88081db8396440a8cc0035c2a4453d04891b783160be7175d1aee446cc76189b035858dc644056c1a924bb4bad810d2f8e5d70422165531bc3c100e00d271a166368c6b084000602f4c75f98e831e0363cb6d9760062c018cbf4975e01561170c64000c2442488892801900c341e7403c85f10b72632478181a2⟩,
⟨419,0x1b4ed90e9033fa22510483d81e20e8073831810e07c03a01a00aa04c,11,0x23d43dd02040316238c723110c2e10003075f97d2⟩,
⟨430,0x89443a1c008003fc1fa0ec074039419a0c906082e8160040,4,0x27fa5c40b070b58⟩,
⟨48,0xd3767404960f206082a010e079,72,0xd0e4e58017083a0408062c88616bd1c8c5c0c0d716791e5a389871100ee30a66274c4d98a0035858dc644056c1a4e5954c76111b1a92342cc6f12ed31b463584220840006063a0be397e931e05d70baf175b2ec00c580e000ab00c61170910922224a02f4c7830f041d7e06886c795bc2db663202f8810d00181e7430d00790b7263247818190⟩,
⟨238,0x6b1f3a024b05402600f207003080a4014005,11,0x35240d012ed111a63a0c781760037a18682dc98c9⟩,
⟨79,0x34dd9d0125830015009004001e4050005,12,0x9e018c4a7045c15c063202dc98c91e062da8c68883f⟩,
⟨416,0x37adbaad3767404960c0054021c0f2068,77,0xa601e5a38c4b9687ba272c23b446188000ff0233c28685590aa6156879386870cee348827d851c00de1b6416404e706ac3220bca975e0ad85f48bf517e92fcc5f94532062f15c063482f8810d0f3a1868c7292791068013c5d40b6a31a220fc07700791d7e00301c498c41da46380b2a98de31ba06887820d4925da349c68598e831b4635831305b931923c0c6c796db⟩,
⟨428,0x69bb3a024b11884602000f607883a01ce0d006683181500a104c02581220880438160082028,21,0x135e104a20209ab01df23fc3f9489394d4237e20e8886189d127a4d5400615bc2db620d0c62181f⟩,
⟨597,0x1b22d4d83300e806c03081680b005602a811002800c,8,0x7865ea0bd6051e192c3220c6d18e0⟩,
⟨428,0x34dd9d012584602000f607903c41d00e706b83341920a8050826012c0910438160082028,7,0x6b021b0fc424f220d0c62111b⟩,
⟨1965,0x1bd6dd4e6884600f1074039c1b40d006682c014209b03081740aa04c,13,0x165e2a1831ecb3c91c31e4e1a1c691069c1b3c6194c3598a0⟩,
⟨1965,0x1bd6dd4e6884600f1074039c1c00da06803341600a104d82000e806102c01540980480220080028010,9,0xcc408881d1039d97b52f8c14703d68ebf⟩,
⟨2175,0x6f5b645a9bce8092c4600f1074039c1a00cd06483181600a104402000e806102c01580aa0440100050020005,19,0x3300399150c2f8c32982b607ad22f86280c308c5826aa6324b6d8e2b31ca6374c6d18e0⟩,
⟨2177,0x37adba9d37674049623110483d81e20e706682c01500a104381d00c205802a81100820380140090032017,24,0x1000209446790e40a1a2020b3c91c326bc154c79386870cee348834e051c26aa632457018d2318804340060573⟩,
⟨2365,0x37adba9133092c3e010107883b01d00e7068033416007903b81a40ca04c,9,0xe4e1e2e322c636967c1e5a5430a8d951c⟩,
⟨2633,0xfa07903601940c205802a8110082014,5,0x17f20a3e2e6c6910d27⟩,
⟨2664,0x34dc24b11887c42020fe07c03d81e20ec074039c1c00cd06302c0150096048821c06c028,10,0x41291bf29a020e8c60910c313c62748720808⟩,
⟨416,0x6f5b755a6ece8092c2f011807902a010e079,76,0x127a1cd05340250148e3cb4b9696791e4e2924baa97c6110221fc0d602551c9615c876e0e411cb22a4453d0f060c5e003c715819031ca13987e212791068013c5d40b6a31a220fc0770ebf318863b0b2a98de31ba06886a4911b25da3c106938d0b31d06368c6b06261b1e5b6c0d0003007b40d581c4857309ce01bc164010d0be218682dc98c90f3a01e4781800c⟩,
⟨416,0x37adbaad37674049611807902a010e079,80,0x11022a5872c8edc14c02c2c796972d272c23b440007f8119e14342ac85530ab43c9c34386770db2348834e0c882f2a14702b617f52fd45f98bf281a000de0b2027383560c5e2b80c6905f1021a1e7430d019031ca49e441a004f17502da8c68883f01dc01e475f800c07126310c7018ec2caa6378c6e81a21a92446c9768f041a4e342cc7418da31ac189801805b931923c0c6c796db⟩,
⟨416,0x1bd6dd569bb3a024b07902a010e079,78,0x47683fb1980238c7f08fdf083a44a08e18687301e1a703d6851c040809747208e5914f41b646440c5a2fd25e502b617a52f325ebcbaf175b2eb4068062c1355001e17c40868e2b0f3a18680c818e509cc3f1093c8834009e2ea05b518d1107e03b803c8ebf00180e24c6218e031d85954c6f18dd03443c106a492ed1a4e342cc7418da31ac189801805b931923c0c6c796db⟩,
⟨416,0xdd569bb3a024b07902a010e079,73,0x93e104a535040008cf0e461d108e1935e0ab2439076e0e59023415cc3438677191020205488a7a0db2139c093021a02765facbe597b42f2c5d800d00d272caa63b068598e031bc63a031793551b1e5b6cc6905f1021a38ac3ce861a0320637493c8f041068013c5d40b6a31a220fc07718da31ac189801805b9319201e475f800c1e060e240d118c4⟩,
⟨2175,0x1bd7d6383c81d20da04001e40e407002d0080032014,5,0xd7709d63a5c7430f04⟩,
⟨2177,0xd9169bb3a024b07902a010e079,72,0x104a3f944001128119e603c3918a672cf2470c9af05591db83ca0343867719102a444040524024c0868693911b0276342c97698e00c5e4d546c796db31a438ac0c80fc424f23c1041a004f31885fac36c979617502da8c68883f01dc6368c6b062600603afc0d103890ae6139c03782c82ec063c00d0010d0be218682dc98c90f3a01e4781800c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1078,0x1a6ece8092c1e40a804381e40e8055,73,0x165e18f65a14b09151b22f85c948e184362d3e6280c35986530c261646cf0f280d0e2f682910524024c0868694935503203f1093c8834009e631003782c82ec021fc3ce810d2db6363c76e0a911caa390888e0e5a14f463b47630a902fd663c00d005f10c342ea05b518d1107e03b8c6d18d60c4c16e4c648ebf034400307818389006001e44408f04⟩,
⟨2366,0x1ac8d4de9033fa1f00a703c41d80e8073834019a0b0030812808c031,8,0x820238c1fd8cc029ea3a40a86151b⟩,
⟨428,0x1babd4de9bb3a024b11803d81e40f1074039c1c80c90540284130096048821c10007203081600ac0540230104062028,33,0x10e3107450c8a6a1724127c06b067b8c5a2c2458645ba117c209e6280c38986130b25b6c715883f1f8849e441a18c42ec05ed0c78111c1a1a5ea067d8d8f⟩,
⟨2633,0xd646a6f4dda40125864029c0d006682c015c0a8048822010e0610250118062028,10,0x1fd8cc01fc244a020808ed237e238c41d083f⟩,
⟨2656,0x118839c18c0af04b0244110087,5,0x26521c63f7c007800c⟩,
⟨2663,0x19d012585802940800308160096020,4,0xe64317462d0d8f⟩,
⟨428,0xd3767404960f2054021c0f2074,76,0xe6832202ad0a490cee299c34a86de11c62980c0781ac04ba5ea0bcd0cfb19f2343421b111c1caa15c476e0e5a1c842a4453d0c580c5e003c71581901f8849e47820834009e6310bda17cb0db25e582b984e72ec063b4763087f15205fac2f8861a31e006805d40b6a31a220fc077038931b4635831300300f3a01e4086800c0b72632478196db1b1e3afc0d10881⟩,
⟨48,0x69bb3a024b07902a010e079,71,0x438812d08080e363cb8b9695062c1c3678644035302e03f7c33b970c11c6156458d0b831c8e343436f072d1ca4349c57d01ac110221fcc768ec60ae62a4027397eb2f2c5db4bb018f0034020d093c804f17502da8c68883f01dc6368c6b062600603c1878203890c5e003c75f81a21b1e5b6cc6205f1021a00303ce861a00f216e4c648f03⟩,
⟨79,0x6eaf591a9bce809984960fa07a03c41600a1048822010e0790308154088019,27,0x62d0c0595c622503f84b3c91c326bc59f06cf0f280d0e322c64405220a48049810d0d2726aa6324086800c0c3463c093c8f04⟩,
⟨48,0x34dd9d012582a010e079,68,0x21c40998471967c0dbc322c0b90fde0d2a1cd03a206b30cee15c00940d401a10013c743080813d02e180a98ba816d4494041a18d131b401bc2b9845c08b220fcc6b02c809ce03b409802312fd65f2cbcb176d2ec063c09f797342e605cb801801900c341e747158079021a17c42dc98c831886314c648f041e06003c00601a2⟩,
⟨79,0xd916b1f37424b05d82600f2059,7,0x18546c505b30cd819a83179355⟩,
⟨121,0xdd569b84960d805802a010e08003c8180080018,46,0x53297e802965e04bc200d6094211702d309e32a962d206988d1b037435dc68585ba0b6e16842c785b831946334781800c10d620f8c728e6e1d7e5cc8b2a98de31ba58f478215f916d2068870b18e831b46358c680030⟩,
⟨238,0xdbe6c8433410007883a01c20d8068033c19a0ba0580280136060,4,0x3114627c6f4950a⟩,
⟨296,0xd646a6c4cc24b08803380f40300148080022005,5,0xc809a431b4660167c⟩,
⟨238,0x6df3591a9b133092c33411008003c41d00e106c03401740b005001e80c00300148080022005,10,0x2690cc301903c2c64400ee02504d54c6e98da⟩,
⟨121,0x3755a6e12582a010e08003c81800b2040,70,0xa17189b1f9254787d317141e5a291c76e0a9a1ca444707208e590a8e15580770b1a2fd05d44bc489e32a962d48bc097822efc5e105a41853303e06a442e845c037435f86c586671b1c363430a80792a5657e45b4862f001821ac41f18e51adc39b875f98e031d85954c6f18dd2c7a38580d10f04009e63a0c6d18d631a000c078198cd⟩,
⟨400,0x369da6ece8892c1e20ba058826010006802080e0052005,28,0xaec090434a852f0d6a1bd0bc9175e2ea85e00bc1177e061001b43ba926d1a902634c6518cd0c5e4d5400798dd31b46358c680bd3⟩,
⟨416,0x6d3b4dd9d112582401000790340104052005,32,0x48215d8534869515f414bc35a86f42fd05e48baf17542f025e00bc1177e061001b442e07753194633431793551e06003c43598dd31b46358c680bd3⟩,
⟨428,0x6c8b58f9ba12583c41d00d806482e8160098048821c0c0018,12,0x20646178c078f671b9e10a82db93552c7a38582730fc4⟩,
⟨121,0x1baad37092c15008704001e40c0059,29,0xd7e1b0c18540d601a0032001e4027963d2caa63b070b18de1cdc63a078218cd1e06003075f81a210d620f8c6e98da31ac63400180d6e⟩,
⟨400,0x6eaf4dd9d112583c416208703c8164080029,80,0xd7e3cb845c06762aaa5a00045808a1a0c02b000c00ad17d84460c5d985f308a61184d289e3023204a028b0eca0ae656dc74300dd0c2835e01590358018c182822e0d8a0a541fd4036804f0f4616ccadd93700cd819b8335136c26dc35b456e818d24de54bca958d48131a3c1878218d507126328c66862f26aa3c0cc67886b030a0030c6d18d631a035b8ba997602f085fe8c780b69⟩,
⟨416,0xdd5e9b84960d805802a012008703c8180080018,53,0x1c11e5032209d48df01c066228c4f85b12a3c4ee0a7888e311641f644f18b521690614c0dd0e860b7457e4b1e834901ac0ac406e04a1158011702db85b30b1e16e078203890344633cc6b18d010d60614bc218f016d201b441f0030319463340060f03⟩,
⟨602,0x1a6ece8892c2500e904802000f207002c80a4032005,11,0x2a740eb06151af006a80d48e8610d66368c6b18d0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1078,0x6eaf645a6ece8892c1e209004382000f206002c8100052019,45,0x14f01e5c238c58681411634278c5a90b4830a635900dd0ac010ba06a46c586570cce19946c695f91a00013c70b0f04319a18bc9aa8f03319e21acc6d18d631a035b8bfd0b6903201828307825a2f0863c075f800c⟩,
⟨1446,0x17809402000f206802d01580a8037014809002e008,7,0x2a68187856119f80bac54c086b⟩,
⟨1446,0xdebec8f4dd9d105b02000f205a02c80f805201b00c805c010005,17,0x7dc02321f4828b04f2112c358c2d3086b030a5e10bc717eb021a182830789e3⟩,
⟨1753,0x1bd7dbeeb1f4dd9fd079030417e0ba04001e40d005a02b015006e02900d8064010005,16,0x29e0238c5240ac0153413c81878cfc02842a60783086b030a5e10bf5810d⟩,
⟨1753,0xdebec8f4dd9d111884001b40ba058028010007902d016408002900d8064010005,23,0x26882a408961ac81b642d309e303ac2d206bc18cf10d66368c6b18d02f1c182830798e716342d48c298b69⟩,
⟨2175,0x6f5f647a6ece8892c1e20d0058028012008704001e40c005a02c8100052019,31,0xac82d307a416941b649b70b1a16a4614c0dd15f90c283c10317935510d66368c6b18d01adc5d805b4806d31946334781810d04b45e1075f800c⟩,
⟨2177,0x3647a6ece8892c25009003c816c052005,4,0x112c06a46c1086b⟩,
⟨2633,0x8c02000f207883a01b00d00678324160087,4,0x2df8542088798a0⟩,
⟨213,0x6eaf4dd9d112583c41a009004382000f206002c8100052019,69,0x2ed1622238c7970ac02ab653ac5a189a930a62924aa701190250169828b0eca056a1fd46b2035801ba0d2406a80d6093a12842b98ada08b80ac89c913b527cc1e9c43f8f04071218bc9aa98cf10d606146b717532ec05fe80c8006d31946334781810d0c1e096875f86181e0c57e430a0881086c5e10c78000c31b46358c680b69⟩,
⟨213,0x34dc24b054024010e08003c81800b2040,19,0x58f406a8614110210d80d00f0400186368c6b18d01adc5e10c78019000f220f801801a2⟩,
⟨602,0x6c8b3a39ba12583c41b00c1058026012208703c8180080018,16,0x1cd22d2074315f90b46373c0d60e1631b46358c6812791e0816cc2db85ad⟩,
⟨1078,0x1a6ece887803800f107083601600a004d824410e0790300100074018,10,0x2d2954b26d22ac87020b1f2bf22da493c8f04⟩,
⟨1078,0x1a6ece8892c2300f106c02c012208703c8180080018,30,0x8a4111b1d2e08f46db8e131ae210d812d185e1ec83d987b385ad0b6e16cc2d0858f319a4d54781800c1d7e6368c6b18d016d23f1093c8f04⟩,
⟨1443,0x1b22d63e6e84960f106082c012208703c81800b2019,6,0x6bf124e0c2a385893c8f04⟩,
⟨1446,0x358e0f303c81680b2019,3,0x35e00eb16d7⟩,
⟨1753,0xdebe9bb3a224b07882c014009104382000f206002d0164080029,27,0x1b6481b0dc9153a16989b70b1f2bf21850317935500183afc4358fc41e080cb01c485a3086c5d806b70b6931b46358c6818cd⟩,
⟨1753,0x3757a6ece8892c1e20a0048821c1000790300164080029,41,0xf241b142bc09db0b1f1194236cafc88b21c2605080a3104f317022586c286570cc8199c6c68d820db218bc9aa800c2f085fd07e212791e08168c21b176031e035b80c80b6931b46358c6818cd⟩,
⟨213,0x1a6e12582a010e08003c81800b2040,21,0xd8a0c284910920124e0db210d806a819016d263340d1083e31b46358c6800301adc5d80c780079⟩,
⟨428,0x6c8b58f9ba12588941e20d806482e8160098048821c0c0018,5,0x16f92c9a593c0d61732⟩,
⟨1753,0xdd5ec8f58fa6e12587803901c407883a410e08003c81800b204101800a4042018,43,0x28144f4090b1e5c599031c93ca2cf815e82d8904b275259d07018e042de4047870997302d5e1f3854c0a9d1d0c63283178ebf10d606140060d6e2f085e58bf598f017a61e9c93c87751e081684c668f03⟩,
⟨286,0x1a6e12582a010e08003c81800b2018,51,0x478b3b07ce2c2439f870997302e1c3b38b57904f301e62dc819111824941b640d605890b4221ac0c2883e00186368c6b18d01adc5e107b3185630bc3d9c936877f24f206883c08fc41e081e9c3ba875317a663c003c80301e060354c669355⟩,
⟨1753,0x1b22d63e6e84960f1058028012208703c81800b2019,4,0x1afc185493c8f04⟩,
⟨2175,0x1b230e403c81e20da06c02c014009104382000f2038,6,0xc079032209e2a747820ebf⟩,
⟨121,0xd37092c15008704001e40c0059,37,0x9500cae05182d30e7e10fe1b6408f185e1ece49e49368fc40efe1e043ba87a70ea62f4c06a978431e001e478218cd0c5e4d54781800c034421ac41f18da31ac63400180d6e⟩,
⟨213,0x34dd9d112583c416208703c8164080029,10,0xc74004f032054acc668f0331b46358c680b69⟩,
⟨40,0x34dc24b054024010e0790300164080018,48,0x191000a001b0d3117c6044468d97822efe16e8b1e98ec1aee342cc6900d60562037025098de31d02b0022e01a00b6e16cc2d0858f0b703c100c298da31ac63406b70d651ace01e45b480d5034401b441f0030319463340060f03⟩,
⟨238,0xd9169bb3a224b08003c412008703c81d80d006002c8100052019,62,0xb0be90116028c4590e4113421f643ee85480a8c15580770b1a13c6552c5a90b4830a6607c0dd165531d86378ba8978931e05e08bbf178408b821740d48d8b0cae199c6c70d8d2c7a18540278ed11c2c6380782062f26aa21ac0c298dd31b46358c680d6e16d2035403698ca319a3c0c086800c⟩,
⟨40,0x1a6e12582a012008703c81800b2040,57,0x189f2a3c6180a78911816a42fb0c29801803744f9847183d70bcc58f422e0ac01164169830a04a112e205080d4814609e45e10c7818e801dc0434014006d18b03c10c6518cd0c5e3c0cc67886b030a0030c6d18d631a035b87980d651ace35a003c8b6901aa20f801801a2⟩,
⟨238,0xd3767444960f106c02c012208703c8180080018,8,0x31e05d80c74043604b463347818b69⟩,
⟨286,0x6c8f4dd9d1133092c1e20d806202c015e0a6050024410e08103c81a008003a,27,0x413079316d72b3e179855811181dfc6148c2f18b430aa3cb8c07980e3018602c5990f6b26aa3cc05b48fc424f23c10c740fdf⟩,
⟨40,0xd37092c15008703c81800b2040,49,0xd8a0c284910920124e023c2fb0166001811c623281eb8ac011641fd44b88142009c0518279178431e063a02d1832c021a03b801400d516d2316078218cd071218bc0d118cf10d6061441f000c31b46358c6800301adc35946b38079⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨213,0xdbe6c8b591a9bd37092c42a2090a004382000ff07e83a01c20d006482c413009004381800b204101c0090030008,35,0x5c0cb5e8c7400f80f886f4139900265ae42bd00a5006c2f8c088859c008a11702ca05a10b703160c65135500186374c6d0d6e131a35203ba98cd2ed05d78ba897bd⟩,
⟨286,0x369dac8d4d88242000fd07083401920bc04601f00e8070034011005802400a0044010005,11,0x391863a07ba2ce8230c644008c00266374c6d17d2⟩,
⟨213,0x1a6ece8892c1e20b1048021c1020790300164082029,81,0x168719725a0c88d186c19801074c2e02a00532446004b0bec023c473046308cf15f81bcc03902510890191c30a82b2021a0354c690ac02c7a5954c76004f0c902f04c6f18e82f245d44baf17542e8e3cb45e218f02f005e08bbf977e2f080c2417a806d0eea3c1878203893194633431793551e06003c75f886b030a0030c7298dd31b46358c680d6e1e6035946b38bd317702edc4c68d48⟩,
⟨213,0xd3767444960f1058821c1020790300164082029,16,0x31e063a01ab804f0efe16cc93680d5131a63341c48f0331b46358c680d65⟩,
⟨400,0x358f9a407903c41c20d806b82c013609804802040f2068030017008804101800a4030005,23,0x37a0c4496b92a403cb45e2057a2f0800b407202f508b801b4783086b030a6394c6e8f30177016e0b1e8f04⟩,
⟨400,0x1b22d63e6e84960f105802a013008704081e40c005902080c0052018,24,0x1ece10a80d60fc409cc06406988d1c17c6346cb1e8d771a163858b990f0431944d540060d6e1aca16842d985b7⟩,
⟨689,0x358e10007f83f41e20e006c03401920b0044021c0c005a,2,0x6b78e13⟩,
⟨400,0xd37092c15008703c81800b2018,46,0x2d893a92794380c7020f6608540ac493c806d0688035017a97841e503cb8c7818e8032016242db85b30b423c10c6518cd26aa3c0c435818500186368c6b18d01adc3cc06b28bd317702edc06a802800f220f801801a2⟩,
⟨114,0x3591a6ecff67472ec24b08003f41e20e106c0324160098048021c0f8074034015808203801800a403c019,45,0x3e2023c004c5f6111830bc6274a8e94dc118c233c57e06f300e40944159045c0eea63340078ebf030a2f4c086832c071258f4bbf97542efc5d78bc117922f0063b0b2a98de31e05e100a3000c31ba6368c6b18d0⟩,
⟨114,0xd9169b84960a804381e40c0059,42,0x6c306d900e42f10bc218d2028c2b004a806470cae3638680004f31c03c1878218cd0c5e4d54781800c10d66374c6d18d631a03cc06b28d67176e035403c883e00600688305060f0bf406406b70028⟩,
⟨40,0x69b84960a804381e40c0059,19,0x25400a304f22f0863c0c740072021a06400140d671aca01e4317886b030a20f8018000c⟩,
⟨114,0x1b22d37092c15008703c8180080018,48,0x296278c5410b482fd006e8bc097842caa5a8006b04a131bc39b86938d2908b806802dd15f92c7a342c12d0e0c1c2c3c100060ebf10d620f8c7298dd31b46358c6800280b7063282c785a10b6e54ac2d998cd1e062da40d10030⟩,
⟨121,0x1a6e12582a012008703c8180080018,27,0x349868b00dd01b811700d00f04001820f8c6d18d631a016e0c65058f1af016842db952b0b6663347818b69034400c0c740072⟩,
⟨213,0x1b23d3767443800b0050026c10007902c0100074029,11,0x278c5590a3515142258548086b16d25facc7818e8⟩,
⟨286,0x3647a6ece8e5d84961c80e203c41c00da068030417e0bc05d029014008804381e40c005a02c00dc052010,39,0x11587461612295e1ef472a94f01c6e2920520917c15042f9088d8d271a5217980ee823d044636dc70988861ae23c187820f0310d6061400618da31ac6340a9598e72ec05facc7818e8⟩,
⟨114,0xd37092c15008703c8180080018,46,0x44b0e691a4c169468b011e13c6552ca0b05b4156416c85a90f3001aa6178c2b0f671ec816b407712791f88139803c80722a5635e02db85b30b42163c2dc0f04319463349aa8f03034420f8c6d18d631a000a05b48030⟩,
⟨121,0x1a6e12582c415008703c8160080019,18,0x630e6e2f0263c0bae976002601e8c937952b319a3c0c0060ebf034420f85b48030⟩,
⟨286,0x6c8b58e24b08003c41b40b0054026010e08003c81a00c005a02c00a4032008,41,0x631158605ac0c10f270abe145c12887a72caa00f8089813031bc5d78bb0975431e025c4bf517e92fcc5f94bf5804e028c183068d8d290084342c62c0f040c5e4d54007886b030a0030c7298dd⟩,
⟨363,0x6c8b4dc24b054024010e08003c81a00c0040,39,0x21a012898ec02266378bf4175e2ea863c0bc097822efc5e100d486471a6e04780a6062f26aa3c0c007800c10d663741960389107c01e403900282bf23858c6d18d631a006885b48030⟩,
⟨400,0xdebec8b58e24b08d036815009804001e40b405801c00dc04802100f005c028005,10,0x28506390ace18c4548815e1a4e342c31797eb⟩,
⟨363,0x3645a6e12582a012008704001e40c0040,62,0x79714f0161a238c2b0814105d42b0042e86570cce19940c80b1a13c62d485a41853037438303d187a40f4e00f808981302ec65fe8bc2176014f063c0445088c1cdc3a180b58f04319a18bc9aa8f031d7e633c4358185021a00301960389107c01e403900282bf23858c6d18d631a006885b48030⟩,
⟨416,0xdeb6df3645a6ece884a01e20da06a02e81600a004d821c1020790300100052008,29,0x7c1c085af4b5c8e591e5a0be877f09e31e4e2d2028b81ba030a0030c72963d2bf238585b48e0c2d4063b0b2a98dd31b46358c680f04⟩,
⟨602,0x1a6ece8892c1c20c10508240062029,7,0x128456d045c27244ed49f318cd⟩,
⟨416,0x1b7cd9169bb3a212807883681740b0050026c10e08103c81a00c005802a8100052019,25,0x5610c16044c4f197eb2ec02d200d001ba2caa6374afc8e1616d2383078218da31ac6340694804e001821ac1960389⟩,
⟨602,0x6c8b4dc24b054024010e07903401800b4040,49,0x50a04ac23282b088b20fbe182c089815e2fd65d80c780ec5034009684b8804e0284051869380421a163160782062f26aa003c0d1018516d20434196038900f25cc870b0ed131b46358c68016b029800a0781886b107c00c0039000c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨689,0x37adb4ed9084001e20e806c034016008704081e40ee037,14,0xc4e942f2a3c3f24b8a0fa6223839647968a411db63b7078218e5⟩,
⟨602,0x3645a6e12582a012008703c81a00c0040,56,0x10c639644d18a8415040ac458d0b521690614c0dd02512caa63b008998de2fd05d78baa178931e05e04bc1177e2f0806a46c586471a6e0968706014c1e0c633431793551e06003c006086b107c637403c8072005058f478215f91c2c6368c6b18d003442da4018016b⟩,
⟨689,0x3757b22d63892c2340f107403681820bf05d02c01500a004c021c102079030016807401e,18,0x7970efe277a3ca09ab05170d4634a43188d0b0c5e4d54c0f81ba1c1857e470b0f04⟩,
⟨363,0x1b22d37092c15009004381e40c0040,55,0x14282af811905d4217415889e316a42d20c2981ba1c181e8c3d207a7007c044c098176609e45e10bb00e3631e039e4445088c1cdc3a1812d016b1e0863343178f031d7e21ac0c2810d00180cb01c4883e00f201c80140ed12bf23858c6d18d631a006885b48030⟩,
⟨286,0x3645a6e12582a010e08003c81a00c0040,41,0x14211c65e047b597e8301e28bcc4589e3158037b85a50ade0cdc047831793551e060030c67832c071220f8afc8fc41afc49385b498cd2c7a3858c6d18d631a000c00d10f0402d601e40390028⟩,
⟨602,0x3645a6e125836815008704001e40c0040,41,0x9e3169006406e78f03030a0434afc8d7e249c2da4c66963d1c2c6368c6b18d01e0805ac03c976314f022284460130022600f8bb018f01cdc047875f81a2005021ac1960072071220f8018000c⟩,
⟨286,0x1b22d37092c15008704001e40c0040,55,0x159c0c10a9e1a2c3e9c4f18dee1694096831c842c007c044c09817742fd65d8071b0a7831e022284460e6e1d0c047831793551e063afc435818500180cb01c4883e00f201c801418e32e643b44b1e95f9034413987e20f04249c05ac5b48e1631b46358c680030⟩,
⟨416,0x6df3645a6e125836815008703c81a00c0040,29,0x1a026dc01086858b2026aa3c0c006032c071220f8b990d7e249c2da4c66963d1c2c6368c6b18d000600688782016b00f201c8014011e⟩,
⟨416,0x36f9b22d37092c15008703c81a00c0040,30,0xa57902b1ed66278c079889311637b833701a02caa18bc9aa98dd00f201c8014163d2bf206887e20f04249c05ac5b48e1631b46358c680030⟩,
⟨602,0x6c8b4dd9d112583c41b40c906082e81600a804c024410e060,18,0x6fb8d291ec43d986858dcf1c184d54afc8fc41afc4938c66963d1c2c6368c6b18d0⟩,
⟨416,0x1b22d37092c15008703c81a00c0040,40,0x1ed6603c471988b158037b856f025a12e205080a3178431e03b140d00c58319a4d54781800c319e20f803c807200505cc8768963d2bf206887e20f04249c05ac5b48e1631b46358c680030⟩,
⟨286,0xd9169b84960a804381e40c0040,67,0x40c4c07967c3116322c6f7138204b425c417502022a96157c0a505681334006028503d10c7218c401f011302605d98bc2176009e438d071b18f01cf222284460e6e034004786bf124e02d657e4b1e8ed11c2c316078218cd0c5e4d547818ebf034421ac0c298da31ac63405b4810d00180cb01c4883e006001e40390028⟩,
⟨363,0x1b23d3767440f206802c015406202e014809c036005,14,0x3de8204119838dc45907df02bc349c0c28a8110d65facc7818e8⟩,
⟨416,0x3647a6ece884001e20e106c02e81600a6050024010e08103c81c80c004001d00b805201e,31,0x572cae717302e5c3ca02f317181dfc06e8c5a11e71e5c614cc27984e16642d487f193b80d62632022e08e301ba2b0078218cd0018633c5b498e8⟩,
⟨363,0x6c8f4dd9d112583c416009004381e40d006002c0100052019,62,0x7970b091374369cb268e04308a06e8c458b4b169055384f187f205ac38dc76b8e5209e4197032b01a01a2c58f4111816b0fc01fd40270142028c2a045450f040c5e0614c6d18d631a02da408697eb2ff400f8435832c07121e9c2b981130f4635e044097840f483c0c098176031e063a000618cd⟩,
⟨363,0xd37092c15009004381e40c0040,53,0x49c028211704f188b20c6807ac352863915f813c868b05161d90349844b08861cfc3a180b58d780f461e904408f04319a18bc9aa8f0303440614c6d18d631a02da408680792f0800f8435832c07121e9c098176031e063a008f083e006000300140072⟩,
⟨416,0x3646079034016006e029013809002e008,10,0x53c8e370ac20be8bc20a8110d65facc7818e8⟩,
⟨491,0x3647a6ece8892c1e20b0048821c0f206802c0100052019,30,0x6a78b4a2dae3d903b1154e13c606804b8804e028c2a2862c135510d606145b4832c07125e1008987a702605d80c7818e800183f1093c8f04⟩,
⟨114,0x69b84960a804381e40c0040,32,0x2ee65d8421606310c7213c828b0ec81b0422580f584e602d600f8098176031e063a008f00790658043403903890c5e06884358185107c00c00060028⟩,
⟨286,0xd3767444960e807083601ae0d004381e40e806802c01040600290100060022008,31,0x1f0b448edc2d722a080528f2d2fd05da03890bb81e605e04bbf978400720bd478218ca10d6061400618e531ba6368c6b18d017a6163cc668f03⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨296,0x1b22d37092c1620a804381e40c0018,75,0xa6420c8cc3012c00c40940c6f0a3615d827f8aba0d0401145dc02ea2fdc00d8bdf974c1e5803f4bcb178405e438d071a8e311c6c1c54c78088a111839b808f00e41a62117003687750222349c6bb8e0c24da34002db85b30b42163c2dc18ca319a18bc9aa8f031d7e21ac0c2883e001800a05e9807231c03b44b1e8e1631b46358c68003003443c104c68d48⟩,
⟨363,0x8c81e40e404101800a4048008,6,0x17a888a2f020bdcbae886b⟩,
⟨296,0xd9169b84960b1054021c0f2060,22,0x936877f0eea04c00b5832c02502634c6683891e0606880c2883e001800a00390ed131b46358c680030⟩,
⟨286,0x1b22d37092c15009004381e40c0018,62,0x463139601ce15e86340c88008a00d8be8974c1e585e581790e351c6238d838a870631e022284460e6e023c039022e006d0eea3afc4358185107c003001418e01da258f470b01a2025016e0c65058917a601c87060f0431a42b002d9858f1a4e16d46948d0b0b6e6368c6b18d000601684c668f03⟩,
⟨286,0xd9169b84960a804381e40c0018,21,0xf67085406b07e204e6023c38302db85b3319a4d54781963d1c2c6368c6b18d0006006887820128⟩,
⟨428,0x34dc24b04801e40e405802080a4032005,9,0x16b026021703ba98cd1e0606141960389⟩,
⟨602,0x19a0c803c41d00e106d03601920ba058026c122087,6,0xc2f10321ece48f0b1e8fc4⟩,
⟨689,0xcdd092c17609803c81c80b00410148064010005,5,0x13002d61dfc4b80185⟩,
⟨1049,0x6c8b58e0f106d03241740b004d824410e060,14,0xb7c8f672c9a593c91e025a303e603c6e78e0c2e6458f470b0fc4⟩,
⟨286,0x6c8b4dc24b054021c0f2060,27,0x5ac09809500f022b7820c82b103580cb008f01281da23c10c66838926aa3c0c0d10185107c0030c6d18d631a000c00140072⟩,
⟨296,0x1b23cff67443c210007f83f41e40f107403701a00bc02080c0022005,13,0xe71d182318b4514d62e0c5714c4f18b43112621cc7818e8⟩,
⟨220,0xd37092c15009004381e40c0018,65,0xc8809a44a806600ecb2d065ae495c8e101c0604a09cc80310af415d868b0f2e02d43498b1e8bb8014a5bc824e80dd01c8037018487530e2a117003687751e0818bc9aa81a210d6061441f000c31b46358c6817532eda5e10c7818e8023c16e0c65058900602f4c0390d780b4216dcc690ac00b1e16ccc668f03⟩,
⟨296,0x3647a6ece8892c1e20e006d034016008703c81800b405802080e8060029,36,0x2ac062744f18e5a2a3e1400c7687df1e5c446c0888d271d8c17983e70b89170a08f41118db71c2622186b88f041e0621ac0c2800c31b46358c6817602f085facc7818e8⟩,
⟨428,0x3647af6d63e6903c00e1068028013007903981800b004101c0090030005,15,0x4ea47018f300af42e3068b0a9002d43b246930f061e085facc7818e8⟩,
⟨689,0x19ba12587802000ff07e83841b00d005002600c0018,5,0x5b127944ea47020e03⟩,
⟨220,0x69b84960a804381e40c0018,64,0x1b3659f03de8dc51c7a5cc06cf07df2d38148869396432c82345815889e80a0001bc03396f21e5c1f3817a8b89170a22580d60f661ece10a8094127924da3f1027300dc1af016242db85b30b42163c78218ca319a4d5478181a210d6061441f000c31b46358c68003000502f4c03917842fd663c0c74011e⟩,
⟨296,0x1bd703c81cc0b004101c0090042014,4,0xeba145854817eb⟩,
⟨40,0x34dc24b054021c0f2060,23,0x1f803ac804e05ea225809401300658043406e17842ec063c0c74011e00e400a01c4886b030a20f8018000c⟩,
⟨114,0x3645a6ece8892c1e20d706081e40d006102c01540740290100044010005,40,0x2a96556c64615d22cf23cb476e0e261c44330066196372caa2a0853202ae19106378bf417510ad863c0bc097822efe5e1006a0f061e0821acc7298dd31b46358c6818e01a36349c08884a1⟩,
⟨220,0x375610107d83c418207b,5,0xf0e1e5c3ca0aff95fe⟩,
⟨286,0x37af9ba088038013609804001f40c205802a80c004001b00c0044010005,11,0x103414c87440aec025869100bc0a480444bb697cb⟩,
⟨286,0xdd5e6e84fc24b0bd04401e40f1074033c19a0c606082c013008003c81840b005501c00c004e02000c0044010005,34,0xae298b41b3c5be4c4e189d0e8850b0a8e8da62cf2573855d0f28023c03706458c6c0fe83b70548862f26aa38ac2c785a12f965fac10d18f01a4e1fd4b1b8f04⟩,
⟨114,0x1b22d37092c15009004381e4080018,66,0x5b0155b2a9c552cae7185318de3ca0797150e1c423888798011e1980330c6440349055c5fb810d178405e438d0c78088a111839b8743007209421170036879307123afc4358185107c0030c7017321da216e0c65058f1aa800a0693911b0b6a34a468585a131b46358c6805b71e0854ac5b485b3319a3c0c0d10030⟩,
⟨286,0x1b22d4d84a41e20da05d02c014009b048821c0f206803081600aa038,25,0x14fd301e6028798100d2caa299064418de2fd015b0c7817812efe5e10c6e98e02e64636868d8d270222003093c8f04⟩,
⟨296,0x3591a6ece883c41b40c606082e81500a004d824410e07903481840b0055,26,0xc4f980e24ce57f88068f281910149010d0bec31e045f07370e861d7e6358c680d2702220030c2f0f671f8854ac93c8f04⟩,
⟨351,0x6df3645a9bd2067f444a17909403d81e20c9063031410e07403401840b005501d00e005201b,16,0x2c1c5c0c64401a302be15b0bf317e531c0346c088800c31d85954c6e98da⟩,
⟨419,0xda769bb3a210007f83d81e20e806d03181740a6050026c12208703c81dc08003a,19,0x50c87b11714277a396452089e316a42ac8c6e98da31ac63407b20fc424f23c10a958b69⟩,
⟨286,0xdeb6c8b4dd9d112583c41b40d705d028012208703c81a00c205802a8100074029,39,0x3cc00d18fe522703cb47130e22150429900af96b7230045f0b2a98ec31bc63c0783062f319e6394c6e973231b42b00693911b30bc3d9c7e212791e080478a958b6910d66358c681355⟩,
⟨114,0xd9169b84960a804381e4080018,40,0x29f6603cc05100d1e603220532021a2fd6047809405ad00e454ac5b4935500180688435883e31c05cc82c785b31aa800a0693911b0b6a34a468585a131b46358c6800300b6e63347818f04⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨286,0x34dc24b054021c0f2041,10,0xc7807530f342eb85d40bd31e0c3c0c0180028⟩,
⟨296,0x6c8b4dc24b054024010e079,52,0x118612680c2009c135a1f7c2b60e220c16349c68d8a721a1663b00d4814c0c40013817a98de1cdc5fa4bc097d22fbe63c0baf175d2eb65d68bb001310f2663347818ebf034421ac0c298da31ac6340086800c06580e2441f00300c3401c808f0028⟩,
⟨66,0x37adb22d37092c2520da054021c0f2068,53,0xf2d0ce43888c5008681474361479382510246188008986470d3e34dcbf4175e2ea80108bc097822efc633431793551e06003c00618e516d25cc81960389107c01e430d002800e404787e21279025063b0b2a98de31e06374c6d18d631a000c00d10f04⟩,
⟨351,0x10007903801a00c205502000c405c02900d8064020005,12,0xb7c2338098843c2ebc5e1cbb097e92fd05f943060d21⟩,
⟨419,0x7c038010007883a01a00c105802bc140040,3,0x53c4a8f0b52⟩,
⟨351,0x37adb22d37092c1b40a804382000f2068,59,0x5fbcbf3065d0c403b6079395fe034662806c28f641194238c21788b21580191c32b869f1a16057cc66862f26aa3c0c75f98cf31ca2da403c861a005013987e2127902505954c6f18f031ba6368c6b18d0034405084b882f5008421ac0c2800c065801c808f0389107c00c062c0f04⟩,
⟨66,0x1bd6d9169b84960da054021c0f2068,54,0xb3293962cf84d58a578fe1277a53c0aa5913816a42d1c91d9851303a54807968e261c443cc00af897105ea01087830c5826aa21ac0c2800c31ca2da4b99032c071220f803c861a005001c808f0fc424f204a0b2a98de31e06374c6d18d631a000c00d10f04⟩,
⟨66,0xdeb6c8b4dc24b054021c0f2068,50,0x72315161c943cc0793825714e418800a1004e2fd25e04bbc175e2eba5d6804e01bc0f363634021165531d86378c7818cd1e06003c0060ebf10d66394c6e98da31ac63401960389107c00c003c861a005001c808f04e624f204a078201a2⟩,
⟨156,0x6f5c10007903901a00b00290138078032005,14,0xbaa82511c6415843f98e521a9a2a0c0a8800f10d65fac0899760⟩,
⟨66,0x6c8b4dc24b054021c0f2068,60,0x346238cc500ac01b0a195c16b0e3a0c1629e42b082fa13c61d88798009c1ec81e9c0a1004e037600f8089813103785facbc217600084633431793551e06633c4358185001863745b498ed1d8c5cc876898da31ac63401960389107c00c003c861a005001c808f0fc424f204a078201a2⟩,
⟨156,0xd9169b8496100054021c100079,57,0xd9329b83a30a57951d034662806c286640cce06404f187620c5e06145b4810d1d0c5d8c719888a1da26368c6b18d01118044c01f086b06580e247b207a702623f109aa92791e0806f003c81bb2ec063c073700421d7e068841f003000181868039011e00503c0cc668128⟩,
⟨337,0x6eac22c10107883040f205801c007802e006,9,0xa6604a23cb87940a3b2bfe57f8bf598f0⟩,
⟨66,0x3645a6e12582a010e079,55,0x62807b10672277a3ca07970e211c4402705a901511ec817103d381bb007c044c09881bc2eaa5d8071918f0111422307370e86008449e47e2012800f2186819600721da25cc878218cd07124d54781800f00183afc0d1086b107c6368c6b18d000502da408f0030⟩,
⟨114,0x1b23d3767444960f1060821c0f20680308164052018,32,0x30bc21fc7b392790852109422e00dd1530357c6af0d6e1e084d54006086b31b46358c6817eb31e063a02dc18ca0b1e35e02d085b72a5616ccc668f03⟩,
⟨114,0xd91e9bb3a224b078821c0f20680308100052018,41,0xfcf29b846f079405b1295e3884a0b13bd29e016d006a8ab016a43d9093c8429084a117079700dd14ea2a0454500721e084d54006086b2fd663c0c7405b83194163c2db952b0b6663347818b69⟩,
⟨156,0xdd5eb234dda40ce8e5d84960f207883a01920c1058026012008704001e80ec06102c80e8070029,43,0x3cb8aff8b0d149233788f602a129e653ac7f3008b11c622c83f607d92a9627a0b1c8c6c1980330c3fa80c9055c0d24250845c00da1e4c1c498ca319a633cc6b18d0030a003071597532f085fe8c780d6e⟩,
⟨156,0x1b23d6469bb3a224b07903c41d00c104381e80f20760308164052018,22,0xc2f0f6710fe16b493c8fc4013835786b70f0426aa21acc7405b8319416dc560058f2a5616ccc668f03⟩,
⟨213,0x1ac8d3767472ec24b08804001fe0f207883a01780b004c02400f406102000e8052005,22,0x5b0155b2a9c614caa5950e18d832206600cc301920ab8250845c00da1e4cc6518cd31ac63407158b69⟩,
⟨114,0x34dc24b054021c0f2018,47,0x3d887ef18a02270547c2d692791f880354ae70f281e5c38847110f30152002707650ec9112c227c73f0e8600e454ac2db85b30b1e16e078218ca319a4d54781800c034421ac41f002816d2047801817532fd663c0c740042⟩,
⟨40,0x1a6e12582a010e079,38,0xbb0867a0b7c388435284f2152014587640d82112c07ac2e2079300f200f8098861a0658043403917eb2ec063c0c740042023c00a00c2886b107c00c00d1000c319a0e243178f03⟩,
⟨48,0xd9169b84960f005402000f2068,28,0x31d80c20c6f178131e05fa0bf5897d0c1821f82f8832c0712208cc6e86150b4e342c78198da31ac3d607a78d8e318e3d5801418cd⟩,
⟨66,0x1ac7d3765241e009804801e40d005801d00a4032014,18,0x1a50ead2f0263c0bae976009420b0022d87a5319463342f8832c07126324c6418c7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨48,0x1b22d37092c1e00a803c81a00c0040,45,0xa4313c65ae455902db1c0849a493c00421e6000c09aa882330a43d50c430f50303a3d4cadd8adf0c2a14a42d396a01a52342c7818e0c1e084f985b498c9319035c0c6e18da31ac3d607a78d8e319a631c7ab0028⟩,
⟨66,0x6c8b58fa6ece888c04581e007883841b00d706a03241740a004d818008003a,16,0x2d724eac5a90ab21bee38100d195f92a5058f4b28984c30a4627cb990b69⟩,
⟨48,0x6c8b4dc24b05401e40c0040,33,0x30114c01089f30b691e0c4d547aa0f55104662187a815bb15be6324c6416a01a52342c7818e0c1e0835c0c6e18da31ac3d607a78d8e318e3d5801418cd⟩,
⟨66,0x3645a6e12582a00f2041,32,0x1c620c1845087c42f0263c00b5975d2eb45d8016e096a17a63c182f8832c0712208cc6498c81da218546c718c71eac63342d38f0331b463587ac0028⟩,
⟨48,0x1b22d37092c150079,58,0x93c8f4d08b65944250898d1d323cb41840e261c383cc076d98ec1506182cc6f08a12fd263c0baf176005820b003c48e2b006001082948d271a16185476897321e0c3c10c650f551e9e17c419605a71e060e244118d8e15be6334c6498c8318e3d58c7298dd31b463587ac0028⟩,
⟨66,0x1b23d3703c015009804301e40d003a,21,0x8b205081f0800007ce05ea05204be8eb00be20cb02d3838910466324c6418c71eac5e10c7818e8⟩,
⟨114,0xd37092c1e20a803c81800b2040,45,0x13ab1a084da40d1951e1c082d4855905e62bf258f49f305a60c1e182830a0d6e1e084d547aa85a71e066130c29189f310c3d4056f98da31ac3d606bc0d8e1e9e633401815281ea856ec5b498c93190631c7ab0028⟩,
⟨121,0x1bd7d37652413009003400e8052019,10,0x250835708b61e941c498ca319a6324c6418c7⟩,
⟨156,0x1b2303c81a00b00370148064010005,9,0x1a0022601380c285f12ec05e10c7818e8⟩,
⟨114,0x69b84960a803c81a00c0040,38,0x29602eb05680a1413f00000138278c5590a8a249e01c85b4935530a43d502f8832c07125d80bc2126d00f263c0c7408230b4e56ecc6498c8008400c056f98c71eac63340140f03⟩,
⟨213,0xdebe9b84960a804c02180d0041,7,0x1c602ec896a319a169cc638f56⟩,
⟨66,0x1a6e12582a00f2068,26,0x188061a1c56493c0390b6901aa49b403c80420658169c7818389104656ec56f98cd31926320c638f56005063c0c740030⟩,
⟨114,0xd37092c1e40f107403841b00c904301e80c0040,25,0x16ea1e16552c702151e1e982ac8afc93e62a502da49aa9852313e3d50c430f502b762b7cc6698c93190631c7ab163d⟩,
⟨221,0x1a6e12582a00f2041,21,0xd650ea60b702ec8bd3319a0cb02d38f030712208cc6498c8318e3d58014176031e063a00180042⟩,
⟨66,0x1a6e12582a00f2060,28,0xe434584430f041e066368c6b0f581af036387a798cd1d0c22987830e7e31926320c638f561a4c3b2844b00420060208c01400dd⟩,
⟨40,0xd37092c150079,23,0x18d029402d2058018683c480422ec063c0c740030065817c4c6388230b4e3d5801418cd071218bc9aa8f03⟩,
⟨48,0xd7a03cc0ac054,3,0x341cb5f16af⟩,
⟨66,0xd1f67404961c008003041700b00548280110040,6,0x8ba983a27aa2d2cade16db⟩,
⟨114,0x6eab643a6c07903a41920a9,5,0x16fd31d85218a43948e⟩,
⟨221,0x1bd6d3667404960fc07903c01b00b0054826012008703c81a00ac054,29,0x60d2fce5d3c1720cf31f6651800390eb61e4e130c11318f01f943c10b6d98e51a02363c55f95bc15c01e98031845c319000302dc98c9⟩,
⟨286,0xdd56c874d99d012584401e40f006c03241600a904c024010e054,20,0x19e60b907d99460098601c81130fca1b1e5b6c55f95bc15c01e98031845c319000302dc98c9⟩,
⟨221,0xd9167404960f0054826010e07903401800b2040,69,0x129330443228a58114d044053ac3439544257a505067b09d20d1a15548b810e01cc83b7012889e715363cb85220f28023c5d5467c85731530045cbf597602ea63cc006e95fc00844f2c3d31456207c00c09f3947910182afc31318d604483404c6d060f0c1418546b708ac1f943c10007800c2b782b806bb8d8f2db617c42dc98c9⟩,
⟨296,0x6c8b4dd9d012583c016208703c81a00c0040,51,0x3758b5c9674291c3c9c7968c8831d83ad87980edb08da3ab4c6f060c0c165fa4ba818f01a62089470b175e2eba5d80c6d00ed31ac11709109222101820446a4098d1e0822b000618e02b782b80c640d771b1e5b6c2f885b9319203740140f03⟩,
⟨328,0xdd569b33a024b078026012007903401600aa005,37,0x18b1c62061052089e818da2ae86618eb61db633c026b060c0c160b9023697e92ea05fb0261975e2eba5d680318ea1152811703d30d8f319017c42dc98c9157e56f05700d26⟩,
⟨114,0x37adb22d6367404960f007002c015209104381e40d006002c0154080019,60,0x1c62327c7320cdb0d9619dc10c8f2d0d32576858d17db0a385fd45a617e82fcc5f94816060c040260086798f3019843228c1c9838104e0108818902f21ec01c8762945621e83abcc728e121c2838689aa88ac1f943c10b6d810d001863c055f95bc15c051e46930d2724a01898c6b18da⟩,
⟨39,0x1a6cce8092c44221507982fc1780a904c01e40c00580200040010005,15,0x5030a5812eb27701a8c3598027007e56f02f886260b726324a3c975e⟩,
⟨39,0x6f5b645ac6ce8092c1e00b0054826010e07903401800aa040,60,0xd96330c33b8c670d3a325428e006f004e2c68bfa8b5f148e5fa4bf317e5301645d47968a38089e3c9cc1d15fc1e60279caa58eb32796402822a8b5b2e745ce0b98123a24f040f8039125009cc052069393551f943c10b6d810d00180374c7806260b72632455f95bc15c051e4c6b18da⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨63,0x69b33a024b05802a413009003c81c40d006002c0150080005,29,0x154b05ca2d6cb98145d0458352467c0a812fd25d40baf175d2eb4130c0318a9408b81e987820d8f2db663202f885b931922afcade0ae0⟩,
⟨39,0x37adb22d6367404960f005802a413008703c81a00c0040,65,0x6d30fdc1acc12a13b8119252c0463940c27e01fd42a30b1a2fea5e34bbe8b5f2fca289c8ba8f2d1458155c51c0f27307457f079809e72796402822a803016b65ce891d1278207c139801f93e7044c089001398d128f22afc31318d631b44d544560fca1e08003c00615bc15c016e4c648d771b1e5b6c06e98f0⟩,
⟨63,0x19d012583f41e40e106483041600a9,4,0x28ac4f2c9f39477⟩,
⟨39,0x6f5b645a6ece8092c1e008703c81a00c0040,50,0xb3a0dd6191011b4261003f2d723c9c7968eb61e603b6c306060b2fd25d40baf175d31ac03b4a4716a002901170c760d29207c639475698de044a3858b9918dd004e63c0782000c31c063206bb8d8f2db617c42dc98c901ba00a07818128⟩,
⟨114,0x6c8b4d99d012585e01e40b0054826012208703c81a00c0040,19,0x3cc030600420448515881f000c1f943c106c796db157e56f0570147924a018982dc98c9⟩,
⟨114,0x6c8b4d99d012585e01600a904c021c0f20680300160080010,20,0x145800c06a6860c1e6011544f3927816b6385003906261e0816e46bb8d8f2db61170c6418c9⟩,
⟨39,0x3645a6ece8092c1e008703c81a00c0040,21,0x103e1c2c5cc8c6d18d600e4117007697eb2ec0009c09400dd1e0800a000618c80be216e4c648f03⟩,
⟨114,0x6c884960f106d02e81600a904c021c0f206002d0164074019,17,0xfb328c02afcb1e98d600600890c6d060f0c1418546b7000c1f9435dca440f04⟩,
⟨221,0xd6308c043a11907903c41740b003c81a00c005802a8100032005,18,0x28e0c9504023228a7d8b1d1e603b6c306060b2ffa5fa4baf175b1e08043475f8d27⟩,
⟨221,0x1b22d6367404960f105802a413008703c81a00c0040,29,0x125024722a5006e8e1404482d88c1d183828c051e48bc8abf0c4c6358c6d135500183f282f894881e0801c82dc98c92db62b80ade0d8f⟩,
⟨39,0x1b22d37674049608703c81a00c0040,41,0xf30298a1830b8097e931e052acbaf176021c2437c07690d521f8516c22e163d0832089470b0e0c2e6403740390b5a2910009c2f88d770b726320b6d8ae02b78363cc648f0426aa3c0c014000c⟩,
⟨221,0xdeb6ea7643a6e12583f81f80f207803841b00d406302e016009004382000f207403901a0080018,28,0x13d02900b1f037a1c824e106798e55315a45dc885983821ec52382c218ec1d5e3b1479698f007124d547e50f040050163cc668f03⟩,
⟨296,0x3755ac8d4de9b82e00f207803841b00c906302e01600a904c024010e08003901a0080018,10,0x8bb894221ec1610c760eaf1d8a3f28c6e98da⟩,
⟨328,0xd3767442020f607903841b00d706483041600a904d821c074036,13,0x169025a845dcc1c0f8c157a274888d90e022e03f2883789e3⟩,
⟨296,0x6b234dd9d112583c81e00e106c035c12008703c81c80d006002e0154080018,50,0x2588584181443b4b1f0f1215e02a845328edc0290278c4f40a441e5004a0bfa17eb2fbc037422e0c5826aa637476398da31ac63402dc18ca0b1e16dc6948d2727963cc0afe05b228ac16e842105b3319a22b0a3b80281e062da488d8f04⟩,
⟨337,0xd37674449619007083241820a904c024410e018,10,0x2d8901c1ed449e07e505ba108416ccc6688ac⟩,
⟨221,0x3645a6e12583c010e0790340180080018,49,0x1481db828bc6a686612fd604a006e8151223657f079805b5279616c86938d1b1a52515887a02251c1821086bb85ba0b6e16cc2d0858f1e08633431793551e0622b000618e028ee2da401418dd2e6438587638ed131b46358c680027⟩,
⟨296,0x3645a6e12583c016208703c81a00c0040,63,0x39180c58fa20308552c4f4148e22ee33c027018ec0c18182c02500351d5e3b1488d97e92ea063c0698975e2eba5d68bb00d001aee018c0558d8a1c1811703d1804f2b764dc0336066e0cd44964a318d48131a633431793551e0600307e50f04005063805b498dd2e643b4470b18da31ac634001380dd⟩,
⟨328,0xdeb6c8b4dd9d112583f81f80f007082e016008704001e40d005602a00e8070011,27,0x27a047e963e19e64e1068198ad307a60e087b148e097463b07578ec531e04d547818fca1e0800a0c6e97321da26368c6b18d0⟩,
⟨337,0x3755b22d37674449617007803841700b004382000f206802b0150074011,20,0x1a0660f44a110f6291c12e8c760eaf1d8a3c0c7e50f0400506380c6e97321da26368c6b18d0⟩,
⟨328,0x3645a6ece8892c1e00e1058024010e0790340164080019,55,0x58f89c210d6315a60e07c608c621c023404f189e815de3b606c98a441e500544bfa17de029057f079818d2279619c0560045c1b16191c32b86670d3e36386c686610c1e182830a804f1adc633431793551e063f282f894562e646368c6b18d01e0851dc5b48028⟩,
⟨351,0xdeb6c8b53624b10485c01b40c906082c015208704001d00e206803001600aa014,38,0x7938c95279614709b50bec12e232208be89422c6c446c7d996a01c1831609aa8fca31c0385876394561a525238c1e981a30706180c1e10f631d86374a3b8ec531e03b44b9918da⟩,
⟨351,0x37adb22d4de6e84960c105802a412008704001e40e206803001600aa019,16,0x89202b89e493a702be5d78bed97e92fd05f983060f040be204340060d27⟩,
⟨351,0xdeb6c8b4dc24b078024010e07903401800aa040,53,0x7b80408062c7230e8c2bea5d6c9c0937e01564d609b5044a27244ed43d38b511e4e3cb4a7c0eb61d6e3cc00af98b4303460e4c1c10f631d83abc76298f0319a4d5400618dd1d8e3b44a2b17321e0851dc5b48028029004a006e8e1631b46358c680027⟩,
⟨363,0x1b7cd3767442000e106d03241740b0054826c10e040,14,0xc0d136a30702ca087b148e31d83f28a3b8b6931ba6368c6b18d0⟩,
⟨388,0x66e8496118070830414209003c8160032005,4,0x8b802ac9f307a7⟩,
⟨351,0x6c8b4dc24b078024010e07903401800aa040,32,0x13c653ac52194e116a22d489e58b4e03083cc030617eb2ec0057cc66800c31a2633ca2b17321e0851dc5b48028029004a006e8e1631b46358c680027⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨400,0x37adba9da769bb3a224b0e003841b40b0050021c10007903881a00b00500278134080038,23,0x5f6cbf40cdb150608646508ed82bf83c9c59413cb27a200307e5147716d25238782002831ba6368c6b18d0⟩,
⟨400,0x1bd6d9169bb3a224b07803841b40b004382000f206802c0150080038,36,0x1aee089c6c5819019103300b1b163819e63eccc66800c1f94638076394561a2c638c7818eaf291c60f487b18ec31ba3c10a3b8b691d8a63c0768973231b46358c680028⟩,
⟨400,0x1bd6d9169bb3a224b078038416009004382000f206802c0150080038,17,0x175f2fd434fc5390d001b1a0640c760ec531e0633478197321da26368c6b18d0⟩,
⟨337,0x6c8b4dd9d112583c01c20b0048021c1000790340150080019,31,0x11700a886571b1c34dc53918ec1d8a2a209e581842fd65f78bb00190319a18bc9aa800c1da217c4a2b173231b46358c680f0428ee2da40140148⟩,
⟨363,0x37ada6ece8892c1e40f0070836016008704081e40e4040,29,0x15f53168442cc1c8f2726fc4e08b5610f6291c3ad80b598ec1d5e3b14c78135531ba3b1cc6d18d631a053e079814561e0851dc0140b69⟩,
⟨328,0x3645a6e12583c012008703c81a00c0040,36,0x13c653ac52194e116a22d485a713cb03085d800b58f3002a234580af8148319a3c0c00618e331a2633c7688e1601ba5158094173231b46358c680f0428ee2da40138028⟩,
⟨221,0x1b22d37092c1e008703c81a00c0040,56,0x19b63284bed8f272fd05fac64708f714e229bc64408b21e60576830a91bf11b62d345a60d8a15b452bca708f6a1fbe33009e593d11fa4407093c0c13206249380a4145621e804a02f880dd18b063347e50f0431c051dc5b480282e6438587638ed131b46358c680027⟩,
⟨39,0xd9169b849608703c81a00c0040,55,0x325479395160a385d6cbb00fae040214a469381840b744938b208d161c1835b85a810fd30c06154a8f183d307860e4c1c0c881f283e387c794f81f3057e4b1e8b5a291003747638e161da25cc8c6d147731ac2da4c680027319a3c0c0060fca1e0800a0c7198e0⟩,
⟨221,0x1a6ecd103c018009804801e40d005a02c0104040005,15,0x12205e117e92f2863c0baf176003e8117078318c831b4635831305b9⟩,
⟨296,0x1b22d3688c01b40d80680324152087,7,0x3ecc60f8c581f945cc8c6d18d6⟩,
⟨328,0x3645a6dce8092c1c20d806482a4122087,9,0x463207c04a093c04e62db65cc8c6d18d6⟩,
⟨221,0xd9169bb3a024b04381e40d0060,47,0x4b50b5c906e1e5a4358a320edb1db86170306060b23005fa4b1e94882ebc5d8006e81f40290446cb500d29044a383030a8ec71c2c3b44b9918da31ac18986bb85b90f045b6cade0d8f31923c0c0060fca1e0800a05e98027⟩,
⟨331,0x37adb22d37674449617c080034014008704001e40ee0710300170082018,43,0x20645ce89e31e4e052c16d8c5826aa22b0c700e161d8e16cc693981f02506224c2f91801c183f28a4718ec1d8a63c076897320050637488d85b51a5208946bb85b731b46358c6805a1319a00307818f04⟩,
⟨337,0xdeb6ea7591a9bcd208003c017008e04041f80f807803841b00d0060028013006803001700820300100060022005,15,0x4e782bd0e02191002d0b7304ae15ee579c7938eaf31ba2f08c7818da⟩,
⟨331,0x1bd6d9169b84960f0058828010e07903401800b8018,66,0x26b0cc012265a007968e022dec02940a8814b1d8e163c22e05b831945da0bf7979114ca5f9cbc90aa231126304c2f918012845f6cbc985800eea49602d98bd3131a63807578bc2004e3c1870b0e0c1f945238c760ec531e03b44b99002831ba446c2da8d29044a35dc2db98da31ac634006e85a1319a00307818f04⟩,
⟨337,0x1b4ed6469bb3a217c0bc03a01c20da06c022010e08003e81e40e80710340170082028,13,0xa4013c6390440c8ae9173a2bdc62c0f0431ba6368c6b18d0⟩,
⟨351,0x6b235379bacd184401c20df06b82841360710180080022005,6,0x26b00bf19801ac4b401367⟩,
⟨331,0xdeb6c8b4dc24b07802c410e07903401800b8018,75,0x282479689e32dec41bcb4492d402be0294793815102966224c2f985c23003b704a10a652ea05f6cbf397ef2ed05e4cbc917912f2052382c018ec17843abc76298f01e0c4d544560fca31c02a885e998dd2e6438587638ed10b72383068d8d27223616d469482251aee16dcc6d18d631a016840060f04131a1dd4013845c24b016cc06e80280b706328c668f03⟩,
⟨337,0x1a6ece8850018009b04c02000820380180080036018,5,0x5760d2a1ad437a18cd⟩,
⟨351,0x92c2000e807083781b80d8068032418c088,4,0x3112617cb449180⟩,
⟨331,0x6c8b4dc24b07802c410e07903401800b8018,59,0x330005f963819e6057c2bb039a011832206eb16b917743cc00a880a50e2a302874c85802f2c5db4ba9814b18b018bc9aa8fca31c02a885e998dd1da238587060111223616d469482251aee16dcc6d18d631a016840060f04131a1dd4013845c24b016cc06e80280b706328c668f03⟩,
⟨363,0xd37674449608003c81d00d005802080c0040018,9,0x17952fd40544541862f26aa3c0c5510bd3⟩,
⟨331,0x3645a6e12583c016208703c81a00c0018,58,0x20185761980026834c963819e632200af8dd62ea65ae4c780c0a17742f085d80f3002d619846cf014b08b81dd492c098d1e0c316031793551f9400a0c70002731ba3b4470b05b8319416cc7060d1b1a4e446c2da8d29044a35dc2db98da31ac634006e85a1319a00307818f04⟩,
⟨400,0x369dac8d3767442820f207083681b00b0054821c10007903a01c40d0030,17,0xa401cb2278c87090ed21aa2508bed97e72f265e48a470f0431ba6368c6b18d0⟩,
⟨416,0x3755ac8d3767444960f207803841b00b004382000f207403901a0082018,21,0x10210eea1e9c2c00190291c2534c760eaf1d8a3c100140bd331ba6368c6b18d00b1e16dc78198cd⟩,
⟨418,0x34dd9d112585001300900400104070018,8,0x2a2160c3ba862f26aa2f4c2c798cd⟩,
⟨428,0x19ba12583c81c20da06c03241740b0054824410e018,10,0xb7c9486290e3d9c810842a24f013989aa8fca⟩,
⟨416,0x1ac8d3767444960f207803841b00b004382000f207403901a0082018,12,0x2f2c63c00d101a0154406b02db85b31e0600a0c668f04⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨331,0x1b22d37092c1e008703c81a00c0018,61,0x142621a255a0870040a2a96330004d0e0b2c7033cc0af80a52eda5d4cb5c871531e030285dd0bc217603cc00d0045c0b061dd40d6014b1e0c31607e5002831c02f4c01398dd2e643b4470b05b83194163c2d98e0c1a4e446c2da8d29044a35dc2db98da31ac634006e85a1319a00307818f04⟩,
⟨331,0xd9169b849608703c81a00c0018,48,0x2d004b50a7215492a365bcca6c14c52df06284c4b943421c241b886f985d30b8516c87e10ed21aa4600a33163d2910052c88d85b51a5208947060d770b6e16cc2d08f06319a3c0c0060fca1e0800a0b990e1631b46358c6800dd⟩,
⟨416,0x1a6e060026012008003c81a00aa0410180080032005,9,0x43d01565e54baf17ea2fd218303050aa2⟩,
⟨491,0x69bb3fd9d10d405001d00c0054821c1000790388104060020,11,0x45a0a0610e028d423184f188cf0ddc1c307e50f04⟩,
⟨537,0x1b4ed3767444961780b8044010007a03c81d00e206801d00e006e030010005c022005,13,0x8d6116424cc06504df1c8215c85200a9a31ba6368c6b18d0⟩,
⟨491,0xdeb6c8b4dd9d112583601a00b1048021c10007903881a0082019,73,0x140129aa2318644140e01160230723029c1ca43b683e5821904a23c9c159065e2ea05f6cbf3975c2fde5e64baa17472f2a5e4cbc917912f2007acc1e81281f94003cc700aa21d8e04346c6866700c611706c718d2158019d8323869f0cae34000d00775319a26345e9800c1e0635203179355291c63b076298f01da25cc8782002831ba6368c6b18d0⟩,
⟨491,0x6f5b645a6ece8892c1e00e1058824010e08003c81a0082019,31,0x5f74ba90942009407acc760eaf1d8a63c0c7018dd2e643b4468b18e31e08018c22e0d8e1a0006803ba898d17a63c0c6a418da31ac6340c66800c⟩,
⟨491,0x3645a6ece8892c1e00e1058824010e08003c81a0082019,43,0x274876e10e0153461204f18afa163415cc09406ee0de81c3c159004a2fd65e58bb0175303d6018c22e0d8e1b1a340068b01a00eea3c10c668f030050638cc700aa217a66368c6b18d0021a00304c68d48⟩,
⟨491,0x1b22d3767444960f007082c410e08003c81a0082019,12,0xe5c013c3bf925803d66334781802817a66368c6b18d0⟩,
⟨537,0x6c8b58f9a412585e023811808003fc1fa0e806d036012008804381e40d006002a8104040019,20,0x742057c705806208b85ae488d857209ce0b0005596a00c1618286948f0415443858086800c⟩,
⟨668,0x1ac8d4d892c22010007f83f41d00e106c035c1a00c904b022010e07a0180080022008,15,0x330c78582a02a960230ab40c8825a859d0c2e015f23005ae488d800c⟩,
⟨668,0x3645a6dcdd092c2f011c08c04402000ff07e83c01b40d8054824010e07903801a00c005602080c0040019,46,0x460c880540432466013562d064d9c7080e033112617c74b16ad2d625a8014e181f0ae604a0159004a00c619d822e06470cce1a7c6c70d000432632831793551f9463805510e16021a00306050c581e083b44c6d18d6⟩,
⟨722,0x6c8b58f9ba12584601b609003c8080032005,5,0xab08b81854b6c8d8d⟩,
⟨668,0xd9169b737424b0bc047023011008003fc1fa0f0054826012008703c81c00d006002b0104060019,8,0x538383016907751e080030c6d18d6⟩,
⟨491,0x1b22d37092c1e00b104381e40d0060,53,0x12d22d72446c76e0d310c1615cc6bb8d0009ce3628706004f0efe4dc0336066a26dc496892c029c2fd65db4bb017531e5063c05db8bba17842ec079801eb1a9026347830f04319a18bc9aa8f0300502a8801398dd1c2c6368c6b18d001ba04340a5800c⟩,
⟨400,0x369db22d3767444960e106d03601a00b004382000f20710340104060020,29,0x14ab162a013c4c80a1713465f9cbc481902f245e4037709e321be43f087690d5319a3c0cc700bd32e645238782002831ba6368c6b18d0⟩,
⟨726,0x369dac8d4de9b84960e1068832413009004001c40d004101c00c0032005,14,0x31804a087a1c28bca97512fba5f704a10bd331ba63683ba98cd⟩,
⟨726,0x6eab645a6e12583c012008704001e40d0060,38,0x9078ded27924e9cc44182e032043f016b0d16034052384b118ec1d5e3b14782135500500030c7198e015442f4cc6e97321da23858c6d18d631a003740a581eb0eea3c0c01398cd⟩,
⟨726,0x3645a6e12583c012008704001e40d0060,49,0xf8c307a231809409e3119e634802506ee0de82b0025a00630cec1170323869f1b1c38306bb864905a413acbcb17602ea663c016b0775319a18bc9aa8f031f943c1001418e015442f4c0138e1631b46358c6800dd021a052c00601eb⟩,
⟨400,0x1baad9169bb3a224b07803841b00b0048821c1000790340104040019,29,0x6b10d6a1c10bca97ea14e4064030a8963088e4914920902231d83abc76298cd00502a885e998dd2e643b44c6d18d631a0139893c0f04⟩,
⟨731,0x1b22d7ae9b737424b07083681b00c905802a4122087,6,0x6c28d861aee04a07e51278⟩,
⟨400,0xd9169bb3a224b07803841b00b0048821c1000790340104040019,22,0x2b884e71a9a340030a8d8d05b6183027597eb2ec063c00c80f04319a00a055118da31ac6340086800c⟩,
⟨400,0x3645a6e12583c010e08003c81a00c0020,31,0x18cc2e286b52f2a2534bf50a6f0c182b786c68d161c1835b80c80f04319a18bc9aa8f0331c62a885e980271c2c6368c6b18d001ba052c0f582d6⟩,
⟨400,0x1b22d37092c1e008704001e40d0060,26,0xa4316f921f8517c7060f670efe1e043d3819024f00b58c6693551e063f287820028004e5cc870b18da31ac634006e81eb⟩,
⟨726,0x1b22d63892c1e00da04c01680a8005,2,0x1138d77⟩,
⟨537,0x1b22d37092c1e009004381e40d0060,43,0x12d022e029c0cae363869b82d60432383016907753194633431793551e0600307e5014b1e602ee8c6e8c0a176031607820ed100503ca05db97532ec05db4bf598f017840640c6d18d631a003740138f06⟩,
⟨668,0x3645a6e12583c01b008703c81a00c0020,61,0xedc25a45ae49b7060b21ca34c42b9923c05ac435416d84e70ba25a2030a935813c66220c0e0447248a49046ea10fc204263349aa8f0315445cc8086814b001807ac7980bba31ba30285d80c581da200a07940bb72ec05facc780bc20320009c78304e624f008647820e1631b46358c6800dd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨731,0x8003a01c20db06482c01520a004d824410e060,7,0x3f947ec9426301e622c6f71278⟩,
⟨784,0xdebed3b4dd9d111804001fe0fd07b036c17409b03a01a0088024,17,0x14d91c8c52bc3de94f11d185b94aeb9381317c62e0c6e98da31ac63409c1137f⟩,
⟨668,0x1b22d37092c1e008703c81a00c0020,55,0x29044f18e5922e440fcc1e83101db801bc3058d270cdc0d581600d161c1835b814e03890c5e4d547818fca31c62a8870b010d029600300f58f3017746374754973218142ec062c0f041da200a07940bb72ec05facc780bc203206368c6b18d001ba009c7830219⟩,
⟨400,0xd9169b84960f004381e40d0060,23,0x383060487810f4e0a7010c8bb0032007ac62c0f04319a3c0c01418db31c0009c7688e1631b46358c6800dd⟩,
⟨416,0x6c8b4dc24b06d036016209004381e40d0060,48,0x31123810c2f96b923003cb488d976017703cc069880ab241e06806bb804f0cd819a868004621b1851986a4098d0c5e4d540060fca17a63b1c768814b29101dd47818027319a60c4094163d03203858c6d18d631a003740140f04⟩,
⟨491,0xcdd026c13009004001e40e406802a8134082037010006c032005,15,0x18d034c86d708b8147009a00ab2fcc284430602010c14349c551010d⟩,
⟨537,0xdeb6c8b58f9ba12588903e017807883941c20b0057026010007903b01a0082037,19,0x5314b7914ab1e4e013c76c0a1515343c1855118dd1d8e58f478218ec1d8a63c07689732⟩,
⟨668,0x1b22d37674449617904802000f205402080dc032005,20,0x8b8363825a0d000ddc192409d17952ebc5fa8bf4862f15442f4cc6d18d631a01dd478198cd⟩,
⟨537,0xdeb6c8b58f9ba12588903e017807883981ca0e105802b813008003c81a0082037,9,0xe5931d82904762821931e06374b990ed1⟩,
⟨491,0x3645a6ece8892c4481f007883981ca0e106d02c015c09004001e40d004d02080dc032005,23,0x11706c704b41aee1bb832484eb2f2c086414e01eb0c5e4d545510bd31da26368c6b18d0021a1dd478198cd⟩,
⟨416,0x3645a6e12583681b009004381e40d0060,55,0x4d0bb0004f0cd82f10a57970c298a547479801eb1910500cad290f3281c5bdcc2e985c2300278c87090e521be43b486a945b21f80680c1e81281e0c18bc9aa800c1f94638055118dd2e64052ca4400282c7a064070b18da31ac634006e8f040eea3c0c01398cd⟩,
⟨416,0x1b22d37092c1b009004381e40d0060,36,0x2d106220b7910fc06901170a3302d215bc5b6433701a01e0c0e24317935500182a885e98ec71da2052ca4400282c7a064070b18da31ac634006e8f040eea3c0c01398cd⟩,
⟨57,0xd9169b849609004381e40d0060,54,0xa8b97141e5a5c0476e0bb82a2c182c01c96f22fd263c003183482ebc5d8022e14661a4e0b4856f16d90cdc4dfc9c10d161c1835b80d007751e0c63341c4862f26aa3c0c00618e315442f4c0138ec71da2052ca4400282c7a064070b18da31ac634006e8f04⟩,
⟨416,0x6c8b58e0f106d03601920a904d824410e060,30,0xad2940321e65038b7b985d30b847208c0112821c243947f294ce307a435412d0dce1f945cc892090213018600cc0e10fc291058f470b125b⟩,
⟨491,0xd9169b84960d804381e40d0060,50,0x286871d1db02bdcbca8f272fd45f98bf5835614e22e105c396f32de43cc0b4401a00c2a622056c04470f4e43f081098cd07124d545510bd3004e63747638ed1021a052c00614882c7a3858c6d18d631a0037478204e624b600e40c80028⟩,
⟨537,0x2090a0030010007402080f0074038012008002e014,4,0xacc1c8c2868505⟩,
⟨668,0x1ba9cff67441e20e8070836c18009b04882000f206802c015408203a010006402800a,19,0x5bc891e8f27118c2bdc467821909ce0d58bca975e2fd45fa4bf317eb0c183c105510d27⟩,
⟨784,0x1bd6d6383e81e20e106e036c15209104382040f2041,15,0x60f4826903f2e02543ca8b0bc431e03c18c6e94882c7a3c1092d8f30⟩,
⟨842,0x6ea758e26612584001f80fa07b03c41bc0d005802a40fc07c03c81a00b0041,11,0x5990a2d167c2e025a1cb8a15171e402e24a440f04⟩,
⟨39,0x6c8b4dc24b04381e40d0060,61,0x189f29ce09ac86f967c295e599091e950f069415c876e05730c16139cbf5976006202edc5dc0f3005386348560078115bc4df8337137f270434587060d6e03d6496c01c963d29100640086814b1d8e385876898da31ac634006e8bd31544009cc718f04319a0e2431793551e0600a0007800c⟩,
⟨57,0x6c8f4d80f206c03401920c605d02c0152088,3,0x45d08bb948b⟩,
⟨221,0x6c8f58c24b06c0324152098048021c0e2038,34,0xaa582e516b65cc001c911a1984135867982e409760ce022e011715281e980060fca2ea65d80c7818e82b782b80c640bd3108a18982dc98c931a022b0c6b18da⟩,
⟨331,0xd91e9b04960e006802a412208703c81a00c0019,16,0xc32522c545082708aa4d544560fca1e0856f0b6d85f109cc4940c680626⟩,
⟨400,0x3647a6ed36092c44219a07003601a209104001e40e2068032015809e04d,63,0x4b64aa48cf725c44eecb08160526ac50009ba880f2e204f589ec08c71e5023306508e8c281c336cb7f0ccc1cca38dc489060c15303c189aa97de2fd663c0c740d8f2db617c4c68925019e65158a3c9885314c5180a458b5c2cf849dc5e99276157e2b80ade0f04108a18982dc98c931a03c0c4560028⟩,
⟨331,0x358da6e12583801b008703c81c40d0060,43,0x3cc00c8060f30342a28c1c9838008445d0a2b148b16b80878661167c191449dc93b014b00183f28c7818e828f22afc57015bc17a62114456125001ba17c401380281e0818982dc98c931a03c0cc6b18da⟩,
⟨331,0x1ac6d37092c1b008703c81c40d0060,24,0x1488279c22a8b5b24f040f80a584e601ba3c10c7400270be22f4c42286260b726324c680f03115800a0c6b18da⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨400,0x1babd6369b84960f106c0324152098048021c0c0038,64,0x2bec5a58b4c16b11e5036788f3945d0d3602d09dc11e40d4a1acc33b88e6100422cc2048410083a0a680460c8a05c858dc6798fb3067015cc30c845c022e2a503d3062f00185d4cbb0176d31e05b6cc6418383170518055f8ae02b782d88c1d11791f945220a3c884511582f4c31305b931926340c6b18da⟩,
⟨331,0xd6369b84960d804381e40d0060,17,0x102824a00640758014b1e0800a0c7400270be218982dc98c931a03c0cc6b18da⟩,
⟨331,0x6b1b4dc24b04381e40d0060,24,0x2c7611540f50a8a01da35b80a588450c4c17c42dc98c931a06358c6d0f041e0622b0014000c2ec063c0c740027⟩,
⟨491,0x8743500e805b82c415209b044021c0ee017,6,0x4ed91680ad44380a350edc⟩,
⟨668,0x6c8f47d9d012588743500fc07402c415208704001e40e2068010006402e011,31,0x104849f823f0532393c2a9808913dc27980f58ed815363ca09aa8fca1e08003cba997de00c62634ba4860d2fd602a0006176031e063a02f88d8f⟩,
⟨842,0x69bb3a024b08003601a00b1048021c10007903881a00c0040,66,0x54d0e5203d6391c4f315c003d22d109b38e101c0659d014e18ed1d8c2a609aa97eb022e60f47d996db30b862d0c2e988930be2da8a31185e1a0a3220c6b080c11582b80236898d2ea604007830fca0c2802a02f898c50c14522c2d300ab08b86320bb018f031d01e9800605b931923c0c6c7814b004e3c1001415bc⟩,
⟨471,0x34dd9d012584001b00d0058824010e07903881a00c0040,50,0xb418cc01c200a80b3a01d71e5c3ca075b8eb60694018cc44985f1a0a3220c6b080c2b7822b0570046d131a5d4c0800f061f94185005405f1318a1828a4585a601561170c64176031e063a03d3000c0b7263247818d8f0296009c0140f04⟩,
⟨491,0x6d4364621d0d403a016e0b1054826c10e08003c81a0070017,10,0x7290a9a1c8e07ac7d10fca1e085facc7818e8⟩,
⟨471,0x1a6ece8092c1b00d0058824010e07903881a00c0040,76,0xfc8092414c87d418d2154c5238089147e2798aa581eb04b63cb825798ed2f345bd8ba48ec619f833e414e060d15303cc00eb8b6a28c46178c2e0d05191063584060c5826aa22b000797eb318a56f0570006302003c1805401170be2182830a046d131a5d4cc1e8fb329165b6c7e50f0400501698055845c31905d80c7818e8004e1e9800605b931923c0c6c7814b⟩,
⟨668,0x1bd7ce8092c0f207102080c0032008,2,0x5d802d8⟩,
⟨471,0x69bb3a024b06c02c412008703c81c40d0060,30,0x2518d603ae203014e098d1e0822b001417532b782b8003181001e0c1850055845c31905d80c7818e8004e1e98006014b1b1e16e4c648f03⟩,
⟨57,0xd91eb234dd9d012583c81c20d806803241600a904381c4032011,23,0x11b464404c2299a51dcc6b0f972dfc00e4a58983d21c2439486f8fb321aa3f28ba998f031d056f0b6d948b⟩,
⟨842,0xda86c8f3a024b08003841920c105802a410e040,6,0xc1d0b4f21ee4f9ca3b96db⟩,
⟨1078,0x3591a6ecbb04401c20d106483001200710200080010005,5,0x4a31ac13085b6845c⟩,
⟨842,0x1b23ce809f84960f207083301820b0054821c1000790340100070017,15,0x3cac79705722bf82a6c1a518ed1d8c2a60bf598f01e5000fc78218e8⟩,
⟨842,0x6c8f591a6ece8092c1e40e106882c012008703c81c40d0040,24,0x1d6c0d28794003f086c00a0ba9806308b8632008b85f10b7200303d318c92ec063c0c740f032c6c59f0b1c0f04⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<99 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x88010c04e0041008000f801e803c007600e801c0037006c00d401a0033006400c4017802e005a00b0015802a005200980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x10e0218042808401060208040808000fe01f803e807b00f401e003b807600ea01d0039807100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013821b004d0098012c02500490090011c0230045 else 0x192032006380c50188030c06100c1018002fc05f00bd017802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029c05300a50148028c05100a10140027c04f009d0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088)) else (if page<4 then 0x218042c2b6010a021204200838106020a041008181020202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00db01b4036406c00d701ac035006980d201a2034006780ce019a033006580ca else (if page<5 then 0x29e05380a6814c029405240a38146028a05100a181420282050009f82d2027c04f409e013b027404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40938126024a049009181220242048008f811d0238046c08d01190230045c08b01150228044c08901110220043c087010d else 0x32406440c7818e031a06300c5818a031206200c38186030a060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805a80b4816802ce05980b2816402c605880b0816002bc05740ae018402b605680ac8158018c055c0ab015502a8054c0a90150))) else (if page<9 then (if page<7 then 0x3b607680ec81d803aa07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c2038206fc0df01bd037806ec0dc81b8036e06d80da81b4036606c80d881b0035e06b40d581aa035206a00d381a6034a06900d0819f033c06740ce019b033406640cc0197032c06540ca0193 else (if page<8 then 0x43c087410e021b0434086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807a80f481e803ce07980f281e403c607880f081e003be07780ee81dc else 0x4bc097412e025b04b2096012b825604a8094c129025104a0093c127024d04982a3c125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a011382d6044c0894112022304440884110021f)) else (if page<10 then 0x53e0a7814e829b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f else (if page<11 then 0x5c60b8817082e005be0b7816e82dc05b40b6416c029c05aa0b5016982d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0 else 0x6480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c1890311061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e4)))) else (if page<18 then (if page<15 then (if page<13 then 0x6ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac195032906500c9c1930325 else (if page<14 then 0x74a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b38366 else 0x7c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c12a83a6)) else (if page<16 then 0x848108c21104210840107c20f07ad083a107020d841a0830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e5 else (if page<17 then 0x8cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242238446088a111022184420882110021f843e087a10f021d843a087210e021b8435086810cc2190431086010bc217042d085810ac21504290850109c2130425 else 0x94c129425204a309441284250049f093c127024d849a0932126024b8496092a1250249849209221240247848e091a12300e0048b091412242438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239803908e411c4238046f08dc11b4236046b08d411a42340467))) else (if page<21 then (if page<19 then 0x9cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7 else (if page<20 then 0xa4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140427f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d2086427404e7 else 0xacc15942b205630ac415842b0055f0abc2c382ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a82948528)) else (if page<22 then 0xb4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c800ee0b1e16380d1058d0b18162c2c505890b10161c2c305850b08160c2c105810b0005ac2bf857e0afa15f02bd857a0af215e02bb81510aec15d42ba05730ae415c42b8056f0adc15b40f5856b0ad415a42b40567 else (if page<23 then 0xbc6178803c85e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d481ac0b50169c2d202b1 else 0xc42188030f861e0c3a075830e061b0c34186430c06170c2c18542d306140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa80720be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f285e4))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xcc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a18903118622 else (if page<26 then 0xd461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e433c06770cec19d433a06730ce219c0337866e0cda19b0335866a0cd219a033386660cca19903318662 else 0xdc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a4)) else (if page<28 then 0xe4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e5 else (if page<29 then 0xec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc399073114ce1cc0397872e0e5a1cb0395872a0e521ca03938726 else 0xf481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b30765))) else (if page<33 then (if page<31 then 0xfcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f581eac3d507a90f501e9c3d307a5 else (if page<32 then 0x105220a041388261048208c41108211040207c40f081d1038206c40d0818102e205840a8814102620484088810101e2038406880b101420244040807100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e7 else 0x10d421a4434086710cc2194432086210c2218042f885e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a)) else (if page<34 then 0x115c22b445608ab115422a445408a7114c229445208a31144228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a22104418882110021f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b else (if page<35 then 0x11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af else 0x125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e08fb11f423e447c08f711ec23d447a08f311e423c447808ef)))) else (if page<42 then (if page<39 then (if page<37 then 0x12e224f84b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a209431282250049f893c127624e849c8938126e24d849a8934126624c84988930 else (if page<38 then 0x136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b98972 else 0x13e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c9104a27204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2)) else (if page<40 then 0x146228c05178a2e145a28b05158a2a145228a05130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f1 else (if page<41 then 0x14f629e853c0a7614ea29d05398a7114e029bc5370a6d14d829ac5350a6514c8298c5310a6114be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285240a47148c29145220a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32 else 0x15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f00dd153a2a7054d8a9a15322a600c80a97152a2a505498a9215222a405470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7c))) else (if page<45 then (if page<43 then 0x15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd else (if page<44 then 0x16782cec59d0b3916702cdc59b0b3516682ccc5990b31166001085978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2206942c845900b1f163c2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd else 0x16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b63035c2d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e068c5a30b4516882d0c5a10b4116802cfc59f0b3d)) else (if page<47 then (if page<46 then 0x17740c405dc8bb8176e2ed85da8bb417662ec85d88bb0175e03545d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e185c28b8317042e045c00b7f16fc2df45be0b7b else 0x17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117be2f785ee8bdc17b62f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb) else (if page<48 then 0x187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a1810301c6030c051808300c6010c0118002ffc5ff0bfd else 0x18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d224f46340c6718cc31946320c6318c431846300c5f18bc317462d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e)))))) else (if page<74 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then 0x197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e else (if page<51 then 0x19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf else 0x1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b811e1a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434240180d081a0e34186828d031a0434046800cff)) else (if page<53 then 0x1b0436046c00d7f1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b70d6d1ad835ac6b50d69009e35a06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d40 else (if page<54 then 0x1b8237006df8dbe1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b54009c0a581fd03ae36a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d83 else 0x1c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa374c0dd0dd21ba237406e70dcd0832068016d8dcc1b9637286e38dc61b8a37106e18dc2))) else (if page<58 then (if page<56 then 0x1c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e02 else (if page<57 then 0x1d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b47360e6b1cd439a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e42 else 0x1d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e84)) else (if page<59 then 0x503c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec4 else (if page<60 then 0x1e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f1301b83c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f04 else 0x1f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f6314c03d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f43)))) else (if page<67 then (if page<64 then (if page<62 then 0x1f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e247c40f871f0c3e147c20f83 else (if page<63 then 0x2008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc5 else 0x208a0520822104320844104820103f207c40f481e103b207440e481c1037206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406880c9018202e405880a9014202640488089010201e403812d100d2018402c80510092010401c8031005)) else (if page<65 then 0x210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134825904a209241208239046 else (if page<66 then 0x218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087 else 0x220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435486a10d321a4434486810cf219c433486610cb2194432486410c7))) else (if page<70 then (if page<68 then 0x2288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c891007c2242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e14924434886110b221444240941108 else (if page<69 then 0x230446048c0015f22fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e0b5c8a31145 else 0x238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183)) else (if page<72 then (if page<71 then 0x2404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3 else 0x248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240c48149021203) else (if page<73 then 0x25064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244 else 0x25864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a189429284))))) else (if page<86 then (if page<80 then (if page<77 then (if page<75 then 0x26084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96892d0259e4b3896692cc25964b2896492c8258e4b1896292c4 else (if page<76 then 0x26884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c9831305 else 0x27084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a31345)) else (if page<78 then 0x27884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c31385 else (if page<79 then 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c5 else 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405))) else (if page<83 then (if page<81 then 0x29065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c9458007e515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca231445 else (if page<82 then 0x29865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a429484 else 0x2a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c4)) else (if page<84 then 0x2a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a8595082a0e5418a829504 else (if page<85 then 0x2b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa39546 else 0x2b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac39586)))) else (if page<92 then (if page<89 then (if page<87 then 0x2c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c6 else (if page<88 then 0x2c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b039606 else 0x2d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2905e62ca25940b27964e2c9a5930b25964a2c925920b239646)) else (if page<90 then 0x2d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb431685 else (if page<91 then 0x2e0a5c10b8197022e025c00b7f96fe2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c5 else 0x2e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b839706))) else (if page<95 then (if page<93 then 0x2f0e5e18bc297842f065e08bc097802efe5df8bbe977b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba41747 else (if page<94 then 0x2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178c2f165e28bc49788 else 0x30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca)) else (if page<97 then (if page<96 then 0x30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a else 0x31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a) else (if page<98 then 0x31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a else 0x63c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 39, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6311) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6385, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank71767) j)) : ∀ i<6311, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
