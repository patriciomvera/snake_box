import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<99 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x19d0c40030d03150702028d432eac02eb064238080f111f0b0335aa1110210e100603019c31e128561107020f08210a0401c0201807040302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040432de0266670205030708080a0401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c0309050137a401020402040300,560) else (if page<2 then (0x36e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482020601b433fb01b629120e150808021b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e070331b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e05025a01f830e62f100809301f31200b03318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503378a042503041404081d0705032eab028b30027e4f090810031503050d00,543) else (0x2bb01af14030602bb01c0031d04054601dd1801c01602080709090331fe6068280f091b130a08080f0c02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b0403019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c044557290708022d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b03030402ae0201e01a020109030c090102e9019d2eea03e80b2401020f020408041b0e0301c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d07050a00,513))) else (if page<4 then (0x33cd0411076e18020242090233a01c046421034107025b31be0395130902010839090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b320600187070201b732f45036610502319368184057050202e9019d3291281807214708022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050334e24f01190f083007022f8502b301804020270602018901b532ee020a1238280719290b0301b532eb0f01111f192f190821260c023192743b1819050303db31ff0c0401ac111f070236e605300f040336eb2b11031c050233fb300801c7040301af0848030333d60820018804045a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f11050301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030401c03008030401c1300707040336f22d0b041805022d02a5318601830434200704018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106190504019c2f8503a340180f111008036001900f091820010f0f0c050b00,616) else (if page<5 then (0x33fb420273040533f930018601300504182018030330a302f043082810200f080301c00120030410570a4f270a0e07032d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005025b028d2eef02b33d4b175908032d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080336de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418060802028f31a257202818091723050a0204872f8503ea0c38050336f60c14240403028e34e80722180304070231a2572028213a0203080237820c2c0202140601319e5b200907300643080202a5328804082f202907022f9002f8041f14240f1a080231865b2011353b060331884f350704311b2108130a012f8502b308720608160941190a0201b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410050300,554) else (0x31a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136da28020603a024020636fa08190406050336d7030413020a02170a050e1f0c010290028d432eac02d8132040280b0c210c022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a0231e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f0503328a260e0c17110709080230b724740c1c251a0a0708081b0c0133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d43209140403038c0441060e07060236da250335040303ad0403082d0503601f0908030c21070301c708111c04033191247428251a0a070808030b0201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c030403953804061203031508012eef02b33720201117213f090201e0130c032d050232fd28580f2005032008781f040301b7180828040232c63740492805032e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b009071808111708022d33fb01b730181014050800,584)))) else (if page<9 then (if page<7 then (0x38c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c06010807045b2d33ca401107070109380a0201f730cf0180103137060230a402cd01840108091820080235a3010607040635a307020501091b1d08022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f320700804024331d9021c1f061a0a080301b401b733b50f2f070a270505072b0c0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050101b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f050201c11e020401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f1017930050301da071f0304030702021b050401d6030710080719070332c7600187030432fd2858030601e430e002e64048090827080433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050403860d0102190607110804048631d97b0507370208080302e9019d32e0091b0c070201070724050d00,618) else (if page<8 then (0x36de08020536e303090318050236e6090310040336da0421030436e3130903084806015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060236da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e3080403040333d9770d060121060203a4180403113f060133d23037030331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a01019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114020330b0131b87a060859050201f92f8503b337040303db31d45b09082f2a07020230fc01d3780e010908130c09081020071f100401892c5b32cf01f8030418070904339f1c144c0719060221090235a30304111b16060233ce06084f0403019e3190245b190708193f090333ce010631b87a0640170a060231b86f0b0e1f3109070235aa110c04031d013208012e32d650121e37200b31050a00,574) else (0x1e0100807040201e0100e030301e018020401f008060141050101b7390203082058680808060107120f0b0201c0300807040230030606040201c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f070504070509022d35a810111f410718090311240504030e10011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c070201e102060205051c0702019d3191280256402a1e081007050c0d0230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c67050332d470103709050231d901ef02070601090810031d5602530e0102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050202ba33bd145324050234a21030480216060436da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c031848050b00,585))) else (if page<10 then (0x30e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201e330fd02ea6711103f070331a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c0211707040301c01722030401c0201801060f0208080002a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a050306010181060b00,482) else (if page<11 then (0x19d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f040404872f8503d208301117070201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060201c01724030301e0011701020411070101b22c040e050e060201c0201807040301e0180304030e060131bc03ee11030701ee0280070a2c040f070432f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060130a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f0101c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f100f0504080700,629) else (0x1b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b0333ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c001300e0403634f29070509060301a70e231104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb018040201018080800,525))))) else (if page<18 then (if page<15 then (if page<13 then (0x2d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f00807030213060235901d04387f070218080302eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408474006012d31f11302b4110f121806080a5e0c03400103041c0240203e06032d32db01df1108074101150e3b021e0d0101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f90e02080741080800,487) else (if page<14 then (0x33fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a0710060404182504060e0403080301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b020032dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e78040201f90109019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682907071f0a0900,480) else (0x21e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0136e60c2414210501048632a93702200e07121c090101b401b5019d32df01022e07131b0a0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d01060398300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e0601018733cf58080b0702020111300b0233fa0920051b15080c0800,458))) else (if page<16 then (0x2eef03aa1b030330a302f32f090c0e6e070201c0201f05040301c03f020501e01f02051a061903020408070131e120018c0504012d04872ef202bf090107060a031d0f061b0c130903090404240c041019000180010104a050020160200202101002021e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070133a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180700e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c0109070201e01e010504080e0700,456) else (if page<17 then (0x1bd12111f040332ac22019e251a0a07100109050b0101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d901091f05052f8502d90a18071917070330a302cb0e0130181007032f8502d901210719100712090230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101b50130a202cc020b011005082b180a151218100201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b05011b0f0869062a060104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd0968180402107040102f060310080201c0350a09040201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a203043180202071040231db40026f08100600,562) else (0x2f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b0303040418030101e331d001af10310e0109191f08170c0136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e0a0403d92f8502b2181030481809090332bd61020c09085a061f0504380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f090202ff2d2eac02cf0c10601f07201a0b0230a1028b01c03f070218070202e932ee3f03020401071713063f0a170e026e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06015b5a019e2f8502d91109080719072216580e022f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a180608110700,549)))) else (if page<21 then (if page<19 then (0x18001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f301b820081949060231f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235ad01850809191f060201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c110400,462) else (if page<20 then (0x1872d0187019e2d5b2fce01af490722730c01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136ee042a030123060136e4010534d4010503a10105039637020432fc7d0334040407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206022d2e32b141028d0a79030e360a030390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a0905070202e9019d2eea03f33307020f0203100b0132ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f08020711070903110c1b080202a4601f06031c1c070301bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060301ef382801980721171110070a024028170505180605080101c90180400c33050202140409030c0101be1d021c010207070201c02018070302140700,547) else (0x8041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030102e94330fb3c47100c050314210b022f85028b0180400320081409180a0201ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a201060397010603920106038f180601113006012d328901e201803607180a1f01210b014331c7018040380606070201804d022f0404018040380601051c07014201b60711012906010e130a010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c01020404150300,431))) else (if page<22 then (0x2ea20204604022eef03b30203039023020303ad02043d04022ef002ae1c460307100404070901260d03028f31c80109080817181012111506430e015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e01807030301f8050211040201e01f020501f807020512060103020c30070133cd1051030202d32f8502d91a2f091947080232a738310302019d2f8602da19281f0a0e1920280b012eef03b3020302f0435d230401019d2f86028b01a808103f0920090130a302cb0e310a0e0908070a510b0201b5019d2f8602ca400a0707090802050a0e02030c240e1e1401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0130a303a3170861100601019d31910180281f08510702019d2f8603cb07050c101711090330fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e040814015b32ef0d010908220e0711080907071806132912025b5b2d2d30a402ca010d12220e071108090707110d2a110107170131e120018503023288010431db047c030231df40037a02040601329f035d200402019d319101802503183f090810050b02329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201200102080102024002011030020104a82802012d32867501c03106080e1407071130210e014331d9066104024040020238082003010180010340041c170400,610) else (if page<23 then (0x33ef071f31040201872d31bc03a6483818070202e902a531b108282e11070210010230a402db01c0030335bc03072a040330fe03d241080710060132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200202022f31970298271711380a0e421701060d0108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b3502070131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef039023030230a3018b01c03f0908100808022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a10190705022f8501b301c0170922057908012f8501b301c01739700601308a01c02018031606022eef02d91107020f0f0a07180a0b022f8501ba01b91739016f070133d6126e030101b52eef02f2106905022eef6b01e001021c090830083848180d00,539) else (0x2d32cf01f80711014e070101fb0411074805010232cf01f807110e06025a33d77908100741070134af13018703022f33d47a2004022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433d47a020433e7671f030335bf010434e8010433cf0197020433a567070140050120010308023e0301019501f807110e043d070101f80711030301ff030e13040220010308043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e2018040234b377221628050132be0e0377392706012ef003a33737040231d702da17200a0711110e1906011f210e01329118020333ae0612030333b80e6f030240010208200201348818103060050334ab08701f2a050201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117190800,470)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x5b34ea04033b05010180601f0603083507011030020101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d403700760190700,439) else (if page<26 then (0x180010135af7c0606084f060134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c71820111306011010020101cf102003150c06012020040301018061021c03063807022d2d01cb309372026c100f09012c1a0a1703100104ac01020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d0601308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d010503980105038d3c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03012e349a650a7207110d033d1b0b00,465) else (0x35aa08380180040534a30608783705060434a30e77111215030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e07022c5c2d31d7018a483840201f050c102007202907091301308501f601f1182711070504200a000180010135d81e384704031e0240030102043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f030320200203010180601f0909062907022d5b31bd7601ff21101030071011170a170f02019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f0301039023084f20031e0700,543))) else (if page<28 then (0x2eb308502e73f1107101101073f090c02432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f07021808012d35ab021c600718090803160b0234eb3f080801b0050334881b023c7f0503018041023c04035b5a5b32ef0c0109081f1137180702170a1002018040013e050517070135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050235af3c473804032d31bc03a7470805042d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060333ae3a0607111020070335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b3f070435af3c4f300404338a02b0042c02085620080402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c57382006042e01b633c90c7207110f180a0710200d00,600) else (if page<29 then (0x701090e02170181070202b1261909080503019d309101c046030770070234e70b0769040233862d0b0721481f07010180021e0301018001034004020202021c0301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070130a402ca1f204859060132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f4011072008025a025930a402ca201f190f120707110f0e025b5c30fd1a02b0020c121f053c0b065b5c30fd02ca0e121f03020c0710120d075c30fd02ca0e121f28080a0707110d0d035c2d01b530a201d2780f111f190f120707110706023913015a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f090137090102bd30a202ca200817190f080a0707180605023411010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b080101b543319742021c300708020180601f0a0806290701019d2f8602db30053b072117210a010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f18200700,666) else (0x2eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c018271805042704141809670601270414180a66060132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b10104102802022f8602ca204712050331f0054a0a040340031518030726070203c40103254002010404380301020e0202040c0202080830030131d702f21e7a040230a302da40086805022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a240181111260703202020210400,403)))) else (if page<33 then (if page<31 then (0x40010210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f050230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c01023808020204042503002d3298029c2020390c240802028e31d901f00f21203c0c02220a0236da0c09030434e04d0190030536e3010603a40106039d0106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060202cd3e050330050401b70a260a0e050231c2027701051c1d11080334ec3707073b050401af12020501b70a300707050234c90f053408010605080102e9019d2eea048e041407020f02030b0101c0300807030224070001c03f0307040302ca430607018f05010180010132b801037131b1086f210500,445) else (if page<32 then (0x31c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a105633050101b55b5b30a102e3081f2911070721300d015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa107613040137092051040302b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780810030104b4010240010308040c0301041ad00202041acf08270400,484) else (0x81002015c2d33f8281030484208022d33a901f80721050301f807120f21050235a307071a170a060202010234af027007091820010e090133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e707084105022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e07070701400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e60280c00,433))) else (if page<34 then (0x319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235d3010334d0010333f6010334dd7a020334b3010433d70104037710030231d908780f040234b3010401e333d5027e040335aa070903022d35b0020334d8010333fe010331d9018702030134a93057040308010335b1010434a901860108040201e334ce090740050110010308023e030110010308043c030132ee103060040202eb30a202ca20430412071f380a0133e76710093705012ef003bb0a0d1e050202eb32ec204712071f0632090133ef0711030433cf08701008070731080135a307070c0e2f06012d35b8020301e334de020334860103358c010433d70187020335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee08300402308803ee081020050234b377211718050135a301020c082b02130801319c435f03024010290300,412) else (if page<35 then (0x801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe01091820050131d76b3f030232c2132c0c0401338a01044532c70878082e060031bc3e02019204010180010131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b0401019d31e530020a070c0c0a4d040a0c0131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b018008022c0600,409) else (0x32c502e80202018909081020090135ad7e0f090712060235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f0402019d2f86028b651b301708300902019d2f86028b651b40071820090234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e090201e0019d30e101f00106080918160a0231fc01f00f09180102130a09012f86028a019f08191f29070232f37c07080918180702019d2f86028b0180052b103f09090235ad023c7f040430e201a404183f050434a50c6f2020030607020180403f03020408070131f32071030232840f28074205022d34a2404807012119080235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe012602081806024001030208082f0400,569))))) else (if page<42 then (if page<39 then (if page<37 then (0x390731703012d5b43308d01a25d05040117031d4f1704151001039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c6373007090501400808030134a220204838050301b532eb0f31192f110d1a0a06310c0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f0302043806015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f09031520300800,482) else (if page<38 then (0x7501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a0801018771329b0e2807051c22090101f807020401fe011110200501338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a02071127030205070722470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50802014040020201c1370721210502780802020404020103da010303d6010303d3010303cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d030905012d33eb018d02200e3b07080201804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b01018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f310800,461) else (0x802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c01370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e10050331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a07050207210151360a00,540))) else (if page<40 then (0x2f33d473030418040508025b33cf0f2020292607035b32cf01f807110e06035b5b33c90c720718020502210b01080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039807051a040401f807070a070702041d090132f95506570402338c42061f3805025b01870233c90185080927080232f3018308102005020233c9067806050401b632c9018006067201051c090301fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d06022d35a4060816050301ff0e0a0c040333ef01021f02011a07022d33a901ff080404348821780e011906035c2d33a901807818060435a3010633ab01072d33a901f807110504019907070a040433ab01ff080910050334a57e07130e050333cd0183180904035c33c90c7904075c328701c00e121f0504081027100806030f0301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c140a0801400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d0902420180360710020f1a080201fe01110d0a19060201fe0111170811060231d901ff211a0630071008091703070d0135aa1030481e1d0205080135901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024002370300,561) else (if page<41 then (0x1885a2d32cf780f092c040807220707120f0301f807050d0f0502038d0713020c05022d5b32b301ff0918203007090535a406110709050233d970071f04035a34c902065b32cf7a027c07060534ca0611030433d7700709080e06030188018731cb018478030c092c040807220707150a110335aa404811070706035c33c6211f4811060533e76007070a08060220090131b8018008391f050101f807030e13050201f80711070c1d060132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37281a080201930601f80106030e07121106380c00018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b3171030040332ac245b20081949070101b633c906067b0502060240030135ad020183030335aa1030030435aa202048113106010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b0721060235a30711030301fb04080910050208105a0620050334ce10111f48190821370900,543) else (0x1807c03030301807e020401fc02012120050131ba081870091816070132c208022015050132ca02022013050103f02ed51b03cd0203080223120a0131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060202bd019d309101c03f09081005221128060d0102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f0331057040238080201040101019d31de7a3f0139060031bf0450280a05022f32cf01970810311807033e0a015d30fb02f30f2011080916390a0134b10969070938060132c401800f10021f060235af7c07030e050201f80703020c050231d9780d030301f807060b30050101e55830a302da190f2011080927280c0133ef0703150403018732cf01f80711070722080130a102b301800838050234a50a010869072107022d31f101b80187091926220707050b0301f80703021c050201f807061b040235a307030519050234b37007100403018d01ff080811050202b1180188030434a240020535aa202048040435af7c020501e343328b01212007130f07070b045b2d2f2d319702bf093f28020a0535a30106110403339e3111710e050301f80705030401ff03020c040301ff060b030335af01830205018831bd1b02ce2c08381808090a037706030810050234ae1065190f20380700,555)))) else (if page<45 then (if page<43 then (0x18001015a3291041040050138010103ad2d3284241008500702404002023c040201018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc0311130419060101fc0303012c1106012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b11613a0800,496) else (if page<44 then (0x2f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30911801c02e1106046e2f85018b01c03f09080709090331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091801470b011f071909082a060232ee0e01291f1112460801019d2fd502023801c003041f021e020711263a100132a7102831040134a3013e0504010e2217090201ff030204083006015b5a019e2f8502d911102120090e0809280e012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418200601019d31d00e02304821180801056502144005000180010102043c030103f001020404380301040c300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c0530050135aa083847040401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101823d0600,594) else (0x1a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201e32d01cb2f857d01dd111007380a071f090b0f0201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e0602085d01c00102110403180408070a0d022fac02b31020090503020b0109180f0306080301c03f020601df20030204080602019d2fd33e01c0010509131d090107700d010503042d3034018c0c0309030b11080908026e12013302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f0902041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a10050259400b00,554))) else (if page<47 then (if page<46 then (0x34a30e6f0303028f33cd0910050132180a060a0335b9011110202a0508080202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa03020330060102e930a303a310121e27070103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b630a102db275019060210670709091f060101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f060233e967110e040234d00105018732cf01ff11070719070134cc0c0c0c040235af7d0c120818060133d40104318a0180083804023384500828122e060202bc019d2f861b03101d10243c019e010908050b030d1007130e010e21190234a7040182030301fb04031e040233ab01ff080217050235af010501b533a97c018304042f32cf01851367050435a4061110040234a77c07070e0c060201e32ed302cf190e09081f18110a0701e32ed302cf2709081f180809110e1806030f0233d7106719060217070101fb041111160501318a0180082f040334cc03190c040201ff110b050714060103880c11030d13410700,542) else (0x801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a4632080220010208010204100201700103101008030110100202100c020218080202080103040404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030101e301f631d9183867060140200202021e0202041c0202101060030101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c410400,384)) else (if page<48 then (0x33cf0197020434da3037070110060108020e03010804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07013384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011020470300,449) else (0x2b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d1030218038666030230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b07012d32c31b5b01ef1005040117031d37020e0419110101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104010202100201602004030101f00c0303010c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040232f50878030335b250300f040233cf06027e0905022d35b0020333fe010333cf010432f50187020334bd02730303368237020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e070110490500,505))))))) else (if page<74 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then (0x6301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a4e0c0003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c04200301100103040818030135af7c0609101406011010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f41011620080210100202100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c0702031107150309081f0c450a0130023e018c0311030409020d3d444c0e00,479) else (if page<51 then (0x34b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030102040c03012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e010504784e0800,358) else (0x1c01010801030210100301180741370a05011801021e020803010401011e0102180802020602020101f80106111001570700349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f806011110050133c62068041b020256080001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f30201800301018901b5019c2f8502bb1e02180f1907110809330f012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a025b319702c80711073110010e230b02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f0402540700,402))) else (if page<53 then (0x1801012eac03a3102716050135af7c0f0c0a050131b41c2047080a260608011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f0701300a0e03050a070709071206020a0e10080a2e06015b028d2eef0390231f20070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c91078040232ad3302ca10250b4821080101f807030e1005012ef01b018801a70f31181020180a0201ff030509070958070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f22570400,407) else (if page<54 then (0x35ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0131d702db10200641060201e131bd01e1020d0f09083027190b0130fc02d3186804023395016118040134c2010333e76d020234f0066703025a13130301319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135b20612383f050233d71067030313382f10040235ca6707010809060101e130ed5046019a100f0702080a0731995046019a1f0702010304161a05220e0301b401065830a303c403045c592f6f2f8502d90111301f0a0e110d02019e2f8502f32721090e0809080a01045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e080001800101040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c0901020220030132c443280201fa0f30180907120e1e5b0e00,530) else (0x1e01f06030805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c09080f210902030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005030199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040201e0031c0c053006030c10090b2d07390701338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706400208310801011e09080f2106051f03020c121e0109082e0a0103110b090b042903112c0a011f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c05071118080302b00f0907090f19101909021f0908010e0a181808025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08035b33d617110f0a1507045b33d617020f200e070418070612190709050a0903011e0a073705045b01f731de01102127080a090201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160608011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d600600,639)))) else (if page<58 then (if page<56 then (0x2d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030101b534a5047720050102021c030101cd2ed803b21f040235ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204083040600800,378) else (if page<57 then (0x35b208480302019d31d93003032e01e033ac03040328203f040133d702770302019d31de4b2f040201892d34821801310f2010090135b2082850040235b23020300f050108020e03010804020202020c030131d908483609050101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa0104039407010804011004020202020469040002e979020102e92059030101b730a202ca201f190f120707110b0130a201d17920380f120707070a680c0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd0180030135a406021304012d34b640310a0e060135e601022d35bd02640400,411) else (0x1b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060132ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f080135b1010433ce104003025d34b8202004025c31d701f00e061c200739090135ba602003010216111907090712080201e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d80810030507410804019d2fb42134043404018c0303080203110804070f0a070d06050901151a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd0203019c31d908285f690600,457))) else (if page<59 then (0x30a303a32f030130a303b22003011d040c28043404019208010908040804040c060a140b09010e18011c03c9020232e1038b3e030232e102ca0e0109180f0908101f080c0102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b0001800101020602770400018001010402060301040475030035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a0408070334720f00,450) else (if page<60 then (0x2cb26190908101a07013f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0702013a07071005032eef02d91a2f0907080b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072107020e012120071a07020186090001800181020001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b080202d32f8502cb030b0121031d100f090109027c10000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a06000180010101e133ad0f04085c06014f790200,509) else (0x1cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a080302ca211719040410018d01c00102040f0a07130a04029f3807050418080704020720060307050908020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c09182007022eef02cb0e01210304192a09012eef039d0226040130a302ce1c2018050202bc32ee01020c21161108022eef02da40080402338627040607070602010202350b0423070101c0300807040201c001053806012101860500,523))))) else (if page<67 then (if page<64 then (if page<62 then (0x380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f020807060301f10703042105020804030d090204251c09020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401b70a020501c0013703042f8501b301d7041d07110101870900,486) else (if page<63 then (0x18d0401cb0424050301af121f0304180217030409100f08110504281703070717060302ac2237030402d9082003050708090729050609100f110810060402e12002060c011d040708070a0709070b0302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050332fb11060a16110e070402b423020b131a060501830201be140c030e0905020a031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f060332fa29080a0e100807032f8502d9220315080a060806200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0201870300,462) else (0x1b01a201af080a10060501b5019d2f8502ea090f0604081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f190405019d30a901ab0c09072707060a072003040a07090f090201c31a020501bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b06020a019f090707020f0f0a150a0301b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0424080a01870700,517))) else (if page<65 then (0x2d34b10a0e111906051001db0d03050a0e111108050502fa010602ee010602e501063e010601ff030e0b2a05063012020601d80a02063801073f0307030606070709040301c0330507040201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e0a01870800,468) else (if page<66 then (0x1d7091e010513060101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c0708043006022f852602b32908280602029e1e0a0e121e06022f8502d90a18071b021308022f8502d90109073806031a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c03804042f8502d9011031050402c9070829040432a101df19030431d802cb0e1811081107042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a61802280709071201870900,458) else (0x31f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c1103045401a803180407030c0c0920040604019d2fa1018801a80e01211602080a03070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af30020501f0030c0907090f07050a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c0201e01051301870700,503)))) else (if page<70 then (if page<68 then (0x318e0d1a0a0e0a0e0702018d0401bc04120a04100b0902308d02d70a200405018d01b60a160406018d019f17110f0a10050a090231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d080707032d2801c80e01091009080402b00e01091008010619290a0102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d60208050402c810030507202201870800,529) else (if page<69 then (0x1cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b4102807090711070102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f03350602216c04018c030c09030913040b0a1f0e0230881b02cb0f090d1a09180903019101ac142803050f0901880900,555) else (0x206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040302c510200c030d03070201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f033e01880800,414))) else (if page<72 then (if page<71 then (0x1c01f110f051d06010818020101fe01091b040220010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e018d0400,414) else (0x30c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c017180907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b37040201ab01c0051b1f11060101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030110043c03014001021001020220018f0300,493)) else (if page<73 then (0x1b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd40020220200202018731fa020330a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d32970908040233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e01910400,377) else (0x60010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d109204001910600,392)))))) else (if page<86 then (if page<80 then (if page<77 then (if page<75 then (0x2d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e0180711040202bf020407030e060201e01f020501f80703020c30060101d7101811072906015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b5180803012001030204040301201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d060201b70c1d1807050202cb28170321040301960800,471) else (if page<76 then (0x31d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b33e6020402ab11070140050120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b53393020402be010502af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e090701990600,420) else (0x1fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d403104701990500,417))) else (if page<78 then (0x2a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160019b0500,429) else (if page<79 then (0x8020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c030120080202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010220010302043c0301200103020838019f0400,474) else (0x1c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140020201a50400,357)))) else (if page<83 then (if page<81 then (0x5a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e040030230100202019d31e0020402bb010402ac370203019d3290020402e3070908040131f302b1020b01212007022e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f0419080202891807051405022f8502ce0b11180811070201e130be02e8030401cf290204030c1804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c030050a0901a80600,457) else (if page<82 then (0x201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c0321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b1010402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e060134e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b711172001a90600,391) else (0x40809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080301ad0900,435))) else (if page<84 then (0x1fe0111102001b606004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb3007090401020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b3020730ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d070101f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c1101b00800,442) else (if page<85 then (0x2b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b050301fe010e0a0905030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f80711102001b60600,500) else (0x1fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f80106110e022001b80a00,491))))) else (if page<92 then (if page<89 then (if page<87 then (0x8020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff030608102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff030608102001bc0700,434) else (if page<88 then (0x5b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e010080704012002060301100c020208080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310020201c50400,326) else (0x1fe010c02101206011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010334b1010402be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e807011001c90500,362))) else (if page<90 then (0x2ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e0220030110010302081801cf0400,343) else (if page<91 then (0x34e601022d34bd02025b01032d34bb020201e333e10202338901022d358b020334b1010302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c02020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b70711070101d90600,352) else (0x28c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b70701080401100206030110040401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b01e40600,304)))) else (if page<95 then (if page<93 then (0x1e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200,278) else (if page<94 then (0x1b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c402c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101d9010101d6010101d1010101ce02b7020001e302b10200,286) else (0x1a201010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b702e10200,284))) else (if page<97 then (if page<96 then (0x5e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b03910200,259) else (0x4701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016503bf0200,218)) else (if page<98 then (0x2d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013303e902004f01014c03e10200,230) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a50200,176)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6311 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6311, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨692,0x34dd9d0125836012008703c81c40d0060,26,0x15a049615c611306b38ec01d7e01780790ec20be217c0051043530fc5c64c53189e1ad41e040060d691a981654c3f8ebe⟩,
⟨2787,0x33a024b11883c41620a9,3,0x51b4a04140a⟩,
⟨692,0x1a6ece8092c1b009004381e40d0060,42,0x7018a5d1dd65ab477694d62902384ca4a16b828da426484b9417211c2b8c7b715f71cd80ad0a2385f00be202882e604350b2a61f83c096961a9861fc75f000c1f0a3b0075f9719314c62786b50d69⟩,
⟨3431,0xd91e9bb3a224b05882400f2018,14,0x2b48b7414ca39b05971422283e163cc418ebe1d7e5d34c53189e⟩,
⟨6311,0x358fa6ece8892c2300e006c02c412008703c81c40c0019,19,0x17c00510d4708441df8325064810302cbc2eb18830c1a4c4075f087d1d7e0030c439885⟩,
⟨6312,0x6c8f58fa6ece8892c1c20d8068030416209004381e40e2068,64,0x2af8284cb2a986a2a545480b5c1813302440647af0a11198a5fccbff1505136e31287b71447097212b42a605f10bea179801902911a6c028802f0d4708441df8aba932b0c9419303241327265255bc40c0ec2310618349880ebe10fa3e147600ebf2e185c64c53189e311862184ad8d080b9804006b3800c⟩,
⟨6313,0x6c8f4dd9d1125830016209003c81c40d0005,35,0x321061884af118803000da888314b826dc4500abd1dd2105c52d86260d921b3c37486ef16e81d405970ec23106183475f170c2e9a5e50bd098a6313c256c2e60d67⟩,
⟨6311,0x34dc24b06c02c412008703c81c40d0060,28,0xbc00c82110cb40efc55d4325064831502060c5498a7310618349880ebe10fa3afc006170c2e326298c4f0d6912b6359c15a0d6a⟩,
⟨1530,0x1a6e125836016209004381e40d0060,54,0xc1f98151b8444f4b3a10d5198c36e48e597e71edc3bac2f305fa2bee2df00510d360dc21bbc2eb08df26561928326064826501d7821d8d4928462c78a1114441cd8629c2e60d671a10256c30693101d7c00307c28ec01d7e5c64ba698a6313c35a86b482b4⟩,
⟨6311,0xda86c8f4dd9d107903681b00d006302e81600a904381e40e8071,14,0x5b98b2e141e50cc70c0f4f1364426489990a5211c3e14a238ec0⟩,
⟨6312,0x6c8c10007903901c40d005502680e0060005,5,0x1b514605e84c53189e⟩,
⟨6313,0x1babd3767444960f407603a01c00d406602c010e08103c81c4080018,24,0x268a4c6cac095881dca2ba87390eed2620164cc19986a2fde3d3ca198b2f310e62147c28ec00b1e620c75f0ebf⟩,
⟨6313,0xd91eb234dd9d112583c81c00d806b835016008703c81c80e20680280100060018,37,0x8831194229448189043152575c6fa8c4a2272384c7b398161ef44310bf997f21e9e50cc5978f852f286298c4f1887310a6230c43056b0b1e164c75f1883288e3afc86a8ec0⟩,
⟨6314,0x1a6ece8892c28009003c81c4082018,4,0xad22dd05328ebe⟩,
⟨6315,0x69b84960e006c024010e07903881a00c0018,40,0x196844ccc5490d51e9e33cc66e8ceb288e34bc1020d781ba237540060f851d8035a42fd057e0b1e164c24984350b2862002b598831d7c50cc59798aa2e9a6298c4f0d6a310e621415a0ebf⟩,
⟨6316,0xd91e7441e40da06c03401920ba05c02c0152087,5,0x17f31e9e3db8a238f85⟩,
⟨6317,0x6c8f37426612587802000fa07083601a00a004c02000f207203881a00c003801b80c0030011,4,0xb00233824484b9⟩,
⟨6317,0x69b84960d8068024010e07903881a00c0018,41,0x5801dd63b947398e72315a6100c04058e142226c8a828a63163e5ba474518ac1d8017e82c78593092610d42ca18800ad63af8a198ebf0b2c62ac59798aa2e9a6298c4f0d6a310e621415a1883⟩,
⟨6314,0x34dc24b06c024010e07903881a00c0018,43,0x26dc245133f30c62844adb17ee270c2ba87a79411288e2c80b1b95f02be462b42cb18ab28662cbcc55049326203e147600ebf2e9a6298c4f0d6a310e621415a05fa0ad6163c2c984350b286200c418ebe⟩,
⟨6315,0x6c8f4dd9d112583c81e20d806803241600a904c024010e018,20,0x1dda52042b496b828d62cb884c9097286629c4847141731585d34c53189e0b1e164cc419444⟩,
⟨6317,0x3757a6ece886d81ae0c1054821c100079034019c0aa038,13,0x9a12050545484c0eeb1364388874b8a0e14605e84c530ce9⟩,
⟨6318,0xd37047013609802a813405a02000f006c030005,4,0xd0205542a79883⟩,
⟨6319,0x69bb3a224b08e04001e40f107283441920c505802a413008702a8134080018,32,0x26a6163458e86b3295a62b844b946b22d846103c10f4c15d41834988000c0b266220541856b28885ee0bf78f4a28662cbcc4398850b1e620c7c295d7⟩,
⟨6320,0x1babd3767444960f207883601a20c6058021c0f206802a8134080018,29,0x9b72ba42848ab198af22726058c3190c42fe45fb87a51433165e3e14b9318a6310e62142c785931d7c620ca220ebf19d658dcaf98ec0⟩,
⟨514,0x34dc24b070036012008703c81a00c0018,48,0x110662b81ef80b6012415783a818b004043128af995f1196862ac86a8cf319ba34bc1020d781ba237547610ec00c1a4c4075f800c2e185c98c53189e1ad26230c4302b40bf415ac2bf0593086a1650c4018831d7c39b0c550d6a⟩,
⟨6320,0x34dd9d112583c41d00e106d02e81600a9044021c080018,7,0x2ba82cb15b3165e620cc439885⟩,
⟨514,0x1a6e125836012008703c81a00c0018,36,0x28d652cca4c0eeb29b0535c3778b7c1dda15782b48750173062c053198ab282e57dc10114441cd862a82c9858f0ad6620c75f0f851d803afcba698a6313c35a815a05fa⟩,
⟨6314,0xd63e6e8496118070036c13009003c81c4032005,8,0x14010882f8077f27084d886a505cc⟩,
⟨6315,0xd646b1f4dd9d112584602200e006882400f20710100064022005,21,0x15ef190231281d10084050a02484a306351a9617c00500ec031061834988188c310c173065a005e⟩,
⟨6321,0x6d43647ac8d4d88c01e40e806d036019a0c9044021c0e206f,7,0x386064690d619023d9caf78f6e⟩,
⟨6321,0x6c8f591ac7d4de9b849623008083c81e00e006c030412008703c81c80d0019,32,0x1dd656f00db0c5a189462c448209460c8419142f80a4d1dda1834bca05cc31463a0865a0f6e315439b0b8c98a6313c003075f1883288e3e147600ebf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6315,0x69b84960f0070036012008703c81a00c0020,54,0x87c10211dd6435474b8e730a9833cc2f38cdd1464130069782040be0352c21a98ab2e185e842e601001baa35e0bf7181630545fc87b718aa1cd85c64c53189e00183af8c4197f31ea650cc59785d60404621cc4282b40bf4511c6b50f851d803afc6e88d69⟩,
⟨6315,0x34dc24b07803801b009004381e40d0060,34,0x3c10b13315662c4c550e6c31063af80061719314c6278c4618861baa35e0bf817f31ea650cc59785d60404621cc4282b41f0a17e8a238dd11ad235a875f8ec0⟩,
⟨6321,0x6c8f58e27e12588c01e20e006d033015209803c81a00c005a0268080032005,22,0x2a58edc0bce07f05248a32098034bc10205f02e325e84c53189e0b980400a238ec031463a086bc0dd1⟩,
⟨6321,0x34dd9d113f092c4600f1070036819809004381e40d0060028013c040019,30,0x441889d07d60e8013d82800108017821a86350c7a19086a598b1310618349880ebe1d7e0030b861765314c62786b50d6918946230c430dd5⟩,
⟨6315,0x34dc24b07003681b009004381e40d0060,39,0x26dcb0f8a122ac62c3c39d878231623204b1b95f32be232d07b7189e311862186ea97f02fe6618cbf70f5328662cbc2eb0202310e621415a0f850bf4511c6e88d691ad43afc76018ab⟩,
⟨6315,0x1a6e12583801b009004381e40d0060,15,0x29421a85f02d283528c55988300185c64c53189e1ad435a42e60202⟩,
⟨6321,0x36460f206d03601a00c905c02c0152087,5,0x17f31ea63db8a238f85⟩,
⟨2562,0x6eaf37424b08003cc1e00e106082c015209804801e40e206802c00dc032005,16,0x278e4a98a3c0ee1300a4e249c315881404290c0a617192f4262982e61433⟩,
⟨4986,0xd91e6e84961fe0f004001f40f607083741b00cd06081e40e2068030016c070037,9,0x137a1cf026f06a3962f1b5c3b00c4f0d48⟩,
⟨2562,0xd37092c1e00da06c034012008703c81a00c0040,48,0x21a844dcb1b95cc16404de86e0984030de6050c06180830082c4c5398d480c6a17c450109b2163e1748b7496e82d9059a8c5898830c1a4c4075f000c1f0a3b00c4f0d690bf4173010118ab1cd835a8a198b2f310e621415a0ebf⟩,
⟨2675,0x89038019a08003841b40c105c02c0136040,3,0x4c945898b06⟩,
⟨2562,0x69b84960f006d036012008703c81a00c0040,32,0x1dd026dc7758ee5142256d8ada8a732fa05fc0bf70f532822511c59016372be057c85011433165e4c407c28ec01d7e62786b51887310a0ad02fd18ab⟩,
⟨4986,0x6c8f4dd9d112582400f20710340104070005,33,0xc84186212bc46200c0036a220c52e09b711402af47748a5b0d92105c37506e70c4c1b6c5ba092f0ea02e6076118830c1a3af8b86174d2f285e84c53189e⟩,
⟨2562,0x1a6e12583c01b009004381e40d0060,48,0x2740590c6d58045308017d4bf900a500bc3d4c2498422288e1dfc550969427084d88b490d4a28662808597937a1cd83b08c4193101d7c00307c28ec01d7e5c30b8c98a6313c35a86b49887310a6230c4302b40bf4173010118ab⟩,
⟨6322,0x69bb47e24b11203c41c20d806802c0152040,9,0xa732c8656cca198b2f26205f48c03183e⟩,
⟨6323,0x3757a6ece8892c3e010007883941a00b005701e4082020,10,0x377893d2d8c51aca6b948128883b0075f8b98⟩,
⟨6324,0x6c8f4dd9d112583c81e20e106d036016008703c81a0070020,22,0x77289be2d5a3bb4c598e132d70426484b89b2211c4294c4f1417316442d0a2215f71d80621cc428ebf⟩,
⟨6325,0x1b23d37092c1e20ef07682400f206802c0104032005,14,0xa3714b3086a526077580a216982d24b8c98a6313c1d4075f1883⟩,
⟨6325,0xd91eb1f4dd9d112584001e60f1070836016009004381e40d0019,29,0x146b212e52608478ee50ca618f0312867b0be262d4a6b94d831061834988000c2f546298c4f1417316442d0a2215f71d80621cc428ebf⟩,
⟨6325,0x6c8f58fa6ece8892c1e60f1070836016009004381e40d0019,18,0x31e05f11dca2d30b5698b50c1a5ea8c53189e316442d0a2215f71d80621cc428ebf⟩,
⟨514,0xd37092c1b009004381e40d0060,29,0x11cb1b564e109b118b4316a1d405cc18b2307c5f9085a15f728882808c5585cc040417e8c43988505683b00c4193101d7c3afc6b50d69⟩,
⟨692,0x1a6e05882a4122040,4,0x165c48543f4887d⟩,
⟨1530,0x6d43647a6ece8092c2000f206c034016008703c81dc080010,12,0x141e26d470c0b2f213210b884710a5288e3afc7601696⟩,
⟨2562,0x69bb3a024b070036010e07903881a00c0040,39,0x43107098ff41bea50985079505136e29082fd0eed0bce33ac5190a430b9808102f8056d2d2c55d86a60ebe00185e84c53189e097e0ad010114471ad43afc76018a31d0435e06e88d69⟩,
⟨6313,0xd37092c1c00da06c021c0f20710340180080018,68,0xb1a4dd84460a70113a392050718ad193862a47768cf319d233746758b1016263cac69782040b12163c2bf056b1d84620c75f189d2f285e847a88f542fe05fe4bf717b82fde32d06468df503fe312891918b100186298c4f0d781902401cc0b17f21ea650cc5970f850568511c6e88d691ad43afc1010ec0311862185010dd5⟩,
⟨6315,0x1a6ece88700334100074036815209b048822010e040,6,0x8fb8aea160c0ad0a198b2e⟩,
⟨1535,0x69b84960e006d036010e07903881a00c0040,56,0x7d60f64441863d0c862a6444e85f00bfe32700dc8a4d1dda62ac2e618a9191a37d40ff8c4a246432d0c5898830c1a4c40006176b2f285e84c53189e1af03d50be817ee1902401cc0b17f21ea650cc5970f850568511c6e88d691ad43afc1010ec0311862185010dd5⟩,
⟨1535,0x34dc24b070036010e07903881a00c0040,33,0x15822d9456205198a430b9817c08621339267a164c6a516670bfe61a8bf78f5328662cb8501188326203af87c2989e05680808a238dd11ad235a875f8ec0⟩,
⟨1530,0x34dd9d012583801b008703c81a00c0040,30,0x2fd0eed0bce28c810205f02d2c353075f000c2f426298c4f04bf0568628c7410d781ba235a491a85cc0ade3f8c73605ff1ad43b0075f8202⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1530,0x1a6e12583801b008703c81a00c0040,37,0x10eb27be28cc8620fa321ac42742f816672266351cc588f53240047f0a198b2e0bf41730bdc97c20ade42d07f192351cd817fca238dd131063e147600d6a1ad20ad01010ebf⟩,
⟨1535,0x1b23d63e7404960e106c02c0152098048821c0f2060,29,0x68f0cd24e143318eeb1b843b847398e721dda61b873606001e5c3c8c7f185951fee10e8b4b157630f661fc9880f85313c12fc91a0ec0⟩,
⟨1530,0xd37092c1b008703c81a00c0040,23,0x4ca45700fe2142226c858f9692288e3fd89050b2e0bfe48d02fd02b41d804c4075f0ebf313c35a86b48202⟩,
⟨2562,0x69b84960b10548260122018,5,0x121430fe163c2ca9883⟩,
⟨2611,0x3647ac7ce8092c1e00d806802c415208704001e4032010,8,0x288e3db8300043c2d2c61ec7c28ec0⟩,
⟨2611,0x6c8f58fa6e125836016209104381e40c0041,21,0x6dc0eb4485051992340bac28085ba0e6c242e256c76018831d7c3afcba698a6313c12fc5328b98⟩,
⟨2905,0xd91eb2358fa9bd3767441e40f007003681b00c605d02c015209104381e40e8072034016808203a,8,0x372629c48d0b591cd80030c518e82⟩,
⟨2905,0xd37092c1c00d804381e40d0060,50,0x7768a0e31663860b5c1099212e26c83c1108e214a505c7f1923516b24354c460cf319d233746cf0d2f040861fcc5185930b1e15f82b585951d04511c2eb0d781ba2375476018831d7c3afc00617a1314c62785cc0a330bf408086b48d6a⟩,
⟨5087,0x34dd9fece886d835014007b03001700b2054824410e08002080e006c030,7,0x228046d889715b83fcc4c989b2⟩,
⟨6311,0x3757ac8cff67443500e106e830016e0a9048821c0f2071034010406e030,16,0x14ba2758b1788db189422800d408971fe60030ba698a614ca6230c430b74⟩,
⟨6313,0xd9181f40f20710340170082037,8,0x155826f855d17aa314c62785328b74⟩,
⟨6317,0x3647ac8d4de6e84961e008003f41c20d8068028013008003c81c80e206803000c0030005,7,0x6d86250eeb2c5e1600c4f0dc1⟩,
⟨5087,0x1a6ecff674436c1a80a003d81800b2054824410e08002080e006c030,3,0x50989ef89b2⟩,
⟨6317,0x3647ac8d4de6e84961e008003841b00d005002600f207203881a00c004101b80c0030005,7,0x62a47728d5b315a3704c4f0b74⟩,
⟨2884,0x3647af6d6383cc0fa07903881a0082037,8,0x19bc3320c548b4413be5e84c53189e⟩,
⟨2884,0xd37092c1b008703c81a00c0018,56,0x157a236c52e09d414283bacb588ee5168862b49ef891a16e85fc0bfd8e6c31105bb4a7e96e81d143c8c7e28fe31506161069b04050b26163c2bf056b31064c400060f852e9a5e84c53189e097e29945cc12341d806230c4305ff16b228cc2fd02021ad235a875f8ebe⟩,
⟨1491,0x1b23d3767441e00c003c81a00b404101d0080036019,14,0x307971c0d2216802f4891a16e8174c736174d2f426298c4f0a65⟩,
⟨1513,0x3647a6ece8892c1e40e106c02c012208703c81a0082019,30,0x7fc8fff136426dc50996ae2d5a590cc5a05d3262660f8be90a9b1a8648048fe878221683f70a2398830c1a4c4075f989e14ca2e6091a0ec0⟩,
⟨6311,0x6eaf5919fece8892c3901c40d403f41f40e106e83601a80a9048821c0f2071034010406e030,8,0x2c6e587c80295052c5e629c7600b98⟩,
⟨6311,0xd37092c1e00d804381e40d0060,61,0xad013a8285077596b11b82629c9ef98882fe05fec5418ee5302e603c7918fc50ca6246831e0d421a86189431a86450c8619ec69b060016e839b0c41860d26203e14ba697aa2f606298c4f0a65173048d0760166a2d245ba0b7494fd2dda17a45a205ff1d7e3af85ac8a331ad217e81010d6a⟩,
⟨514,0x69b84960d804381e40d0060,38,0x8718fa0230a423ca6596ad29142d307e485f12fa45ee4be10d4323fa505c85a0fe32888629cb4905e9168817fc91a0b59146617e8101188326203af87c28ec01d7e62786b50d69⟩,
⟨1513,0x674023009804801e40b0005,6,0x21a80a20b2a61f83c0987f⟩,
⟨1530,0x1b23d37092c16209003c8160080005,19,0x288211077e0c941920736141f163c359cc41860d26203afc59705e92e326298c4f0ebe⟩,
⟨1535,0x34dc24b08003801a009004381e40e20680300100070018,51,0x3da4a4a934e22ce4f1ca359180295816347759375163a39ccac40a3214864c406bc0f542fdc5fc0c0597ef302c5fc87a99433165c33ac102057e15d43e14a238dd11ad23b0075f85e92e326298c4f05fa1a5a08086b5000c0b1e164c75f1883⟩,
⟨1535,0x1a6e12584001c00d0048021c0f20710340180080018,61,0xe48121a459c73988cc23003bac45a058d2a2a51cca538590133426404d0909814e027002ff8aea1d844c40c4e9794310a5fbcbf817f92fdc3d4c2fd0f8528662cb82f48d2d2e326298c4f000c288e37446b50ec00abe3afc541858f0ad64a84b390cf31a5e15f82c998831ad2340475f0202⟩,
⟨2884,0x3647ac8d37674449622110006d82020f607803801820b004b021c0f20720340160060018,28,0x269c1634b54947326ec56504cd09a1189442600da8a701a1a280c5268eed1d84620c75f0ebf00186274bd098a6313c6230c430e6c⟩,
⟨1535,0x69b84960f0070024010e0790340180080018,65,0x13bb292a5b2852193c72d7029c09f79099213009041fb80922b9232d03c105ff15d42d10b3912a121aa33cc69784350abe164c2c7857e0b283b08c401883001e6274b860d011baa35e0bf797f32ff25fb8c3b97f11ea617e87c29433165c17a469682022e326298c4f000c1d7c511c6e88d691d7e3b007360d6a⟩,
⟨1535,0x34dc24b078038012008703c81a00c0040,41,0xe731dd628c82a68d4b086a13000510b1d0f0456205898a43149a62a808005cc0bfe39b0c418d782fe03d4c2fd0f8528662cb82f48d2d04045c64c53189e00183af8a238dd11ad235a875f8ec0⟩,
⟨2884,0x3647ac711808743e01c80e204001e40f106a03401920c505d02c0152087,7,0x3da4aeb94b71cbc3e14a238e7b⟩,
⟨2905,0x6d43647ac8d4d87e83e010107883a01b40c105d02c00f206803001600aa005,25,0x14c61c9058dc70c0791185031287110e0303f81e8853209b71dd63b946868a4d1424558cadc95b81dda5e84c53189e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2905,0x1b23d63e6e84960f107003641820b0054826012008703c81a00c0018,56,0x23600904a5893ed29884264b5c10a926ea356cac404f91dca078c0fe0c4a296e2d64b3912a121aa33cc0820ce91a5e08102c9858f0afc003c680988c310c17a46969719314c62780060dd531463a086bc0f542fe65ef0c3197ee30a65fc07a98f852866511c6e88ec0⟩,
⟨1535,0x34dc24b070036812008703c81a00c0040,55,0x3bac2a68a49163a28c8697837c1a96017421a829f098002883c10b133100628c7410d782fe0040062514b72fdc2c1852685cc16b217fcc418f5426205fcc7a985fa1f0a50cc59714471ba235a475f8ec0311862182f48d2d04045c64c53189e1ad4003075f0dd5⟩,
⟨1535,0x1a6e125838012008703c81a00c0040,26,0x95716732cce17fcc1817f21ea6511c6e88ec21f0a3b006b49433165c17a4b8c98a6313c3af875f85fa1a5a08086b5000c⟩,
⟨2633,0x36460f206d03581a80c905c02c0152087,5,0x17ee1ea65954a238f85⟩,
⟨2659,0x3647ac7d3767444960e106c82c010e07903881a0080018,31,0x56085840d5b2b1007045218a4d1364298c58f96e92dce292466b8d360b2c164c2c7857e0ad6620c75f000c313c34b4a198b2e1d7e57ecafe8ec0⟩,
⟨2905,0xd91eb1f4dc24b07803841b209004381e40d0040,29,0x13c7254c51e07709411300a4e249c315881dd2290c526814c0b98298c7360ec0310650cc59705e92e326298c4f0ebe1d7e17e8696800c⟩,
⟨4041,0x1a6ece8892c1e20e807082c0152098044021c080018,4,0x3160164c2c79883⟩,
⟨1535,0xd37092c12008703c81a00c0040,39,0x4944d9073b0c942c7c5750a491b5861049c3814c0b983f24ad9944416b257d0afe95fb0bfe17e8a198b2e0bd2620c30693101d7c00307c28ec01d7e5c64c53189e1ad435a46968202⟩,
⟨2905,0x33a024b07f83f41e40c906082c0152091,4,0x272650449061433⟩,
⟨4239,0x36a1b23d1f67404960f206802c01520a0048821c0f2077,14,0x50789b51c3044b4a0d97f01e5c3c909880f85288e3b00abb1696⟩,
⟨2626,0x3647ac8d4d892c1a209103c81dc0e40710340160070005,11,0x37d450781ff136e312852112321d806298521989e⟩,
⟨5240,0x6eaf47c26612586a41fa0f606482a412c09104381f80f8036,16,0x24223b70a389637295009304d09098136a003c0060eeb2fde5fc8bfc97ee⟩,
⟨1563,0xdebe74049607903b81740aa037010006402e005,6,0x30d81240ca81500295860d⟩,
⟨2626,0xd91eb234dd9d012583c812c09104381e40e407103401600aa040,42,0x7fa142628f026d430d84f900d4152c14f84c00f04423c521188c165e2cc85ac8e7214865c6415a14471d7e3b00c518e822aec1730080000c19d23a5c7758e960bce17a0bd098a60b2a61fc75f189e⟩,
⟨2626,0x1a6ece8092c1c008703c81a00c0040,56,0x290451c47a8140b284c26d430d84f900d40a7c2600782211e35a091a8e6c14843bac9508e961dda33cc2f385e819d204002e60d2f04081654b4b15761a9861fc0060f852e325e84c53189e1a5a34041010ebe056817fc6ea94471ad43afc76018a31d0437446bc0d69⟩,
⟨1383,0x1a6e125838010e0790340180080018,51,0x159c0f18a701a1a280c9508c4a149a3bb46798ce91f9062ac69782040b12164c2c7857e1d84620c988000c313a5e84c53189e1a5a34041010ebe1baa6230c4310ac28225f40bf70f5328662cb852114471ad43e147600dd11ad20ad02ff8ebf⟩,
⟨1383,0xd37092c1c008703c81a00c0040,30,0x95716732cce62ac52685cc0ace60c0be817f22fdc3d4ca089433165c2908a238dd11d844c4075f0f851d8035a86b48d2d04040ad02ff8ebf⟩,
⟨2626,0xd37674049608703c81a00c0040,51,0x3560b1b81df1b0637d45d38d5b141e07044da8b2f1dd610b874b0eed2a0a179c2f40ce90b982c7cb748cd71d0e16547fb843a2d2c55d8c3d987f26203af80060f852f426298c4f0d6a1ad234b425f82b41d7e48d02ff95fb2bfa159c1010ec0⟩,
⟨2659,0x1b23d63e9bb3a224b070836412208703c81a0080018,14,0xad98e6c1fc4298c2c9858f31063af815a0ebf24683b009050b2e⟩,
⟨1383,0x69b849608703c81a00c0040,42,0x7f894441f40180469b10e8300a351cbf814b40c941920ab7948a16263f885248dac1e5229342e60a63241450cc5970a422bfa57ec91a0567056817fcc41860d26203e147600ebf1ad435a46968202⟩,
⟨1535,0x3647a6e12583c416209003c8160040005,9,0xa20876359c75f85e92e326298c4f0ebe⟩,
⟨1537,0xda86c8f4dd9d10f883a01740b0054821c0f2077,9,0xa0f13643860a13141b1ea0614c7c28ec0⟩,
⟨2626,0x1a6e125838012008703c81a00c0018,59,0x220cc5703df07bc320462500922be657c465a14d90c022914c518ce91d0408106e8860d26205c30b930d6916983bac5a4988c1798306852217a116a63afc2ff8e6c26f417a4b8c98a6313c29943a80d2d1ad400302bf058f0abc15ac2b384350b2862006e585931d7c620c7600202⟩,
⟨2659,0x1fe0fd07903c41d00da06b03501a00b0,2,0xa6d1658⟩,
⟨2626,0xd37092c12008703c81a00c0018,63,0x42c8ae6181430185fccc35986e1dc2155033a84f903c63128a6496e92d90298c0820ce919ae0270afa15fd2bf629086e58d36086a164c2bf059431005c986b48ee931182f3060d0ec014885e845a98ebf2dcc2d307758b490bfe39b09bd05e92e326298c4f0a650ea03af82b398831a5a08086b5000c⟩,
⟨2905,0xd37092c1c009004381e40d0060,44,0x29b257e8300854b3146179c74102041ba235a45a60eeb16922f3060d0ec014885e845a98ebf0bfe39b09bd05e90980299408015751a965a5021a80a214845c64c53189e1ad41d4075f05671a5a08080061883⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2626,0x69b849609004381e40d0060,57,0x14d12c7c5908b1b8dcc2992152cb7496e80bce298c1bd8cd72be857f4afd8b591a6c5a506a5805d086a0a7c26000a2020029082ff96e6179839b09bd075016a617a460d0ec03100620c75f0ebf00185c64b930d691698291053297a1314c3bac5a485671a5a0808c4f0d6a⟩,
⟨2905,0x1b23d37092c16209103c81a00b0041,19,0x1d7490a06e7154e2af45230b741cd8485c4ad98831d7c3afcba697a1314c62785328b98⟩,
⟨3431,0xd3767404960e004381e40d0060,46,0xa1309b51ea0186ca6e0d68246a13e42f38ce91d04511c5a282041ba23e147600ebf1ad22d3052217a11dd62d245ac8a421a9855d8b4b006a00901300080000c14ca34b4101075d0ace5c64c53189e1ad41654c3f8ebe⟩,
⟨3431,0x69bb3a024b04381e40d0060,55,0x42c4ac10bcc2fe061b86ad8b742dd25b9c7e28f2e09f217a06748ff70874335cb5892341ace01a83020100009016543ae96962aec61ecc3f8c1a26203af80060f851d803afcb8c8d6917302d305220a652f4262987758b49313c12fc5ac8a420ace34b41010d6a⟩,
⟨3432,0xd37092c1c008703c81a00c0018,35,0x180452294dc314648d46748e82288e2d141020dd11d803afc0060d691698291053297a1314c3bac5a4989e16b229082b38d2d040435a86b3857e0b1e164c75f1883⟩,
⟨3432,0x69b849608703c81a00c0018,38,0x7ed8bcc1cd82dd0bf80a461f8a33a42028cd7246835a069b05930b1e15f860d0ec031064c4075f0ebf1ad22d305220a652f426298c4f04bf16b229082b38d2d040435a8c430d67⟩,
⟨2885,0xd37092c1e00e004381e40d0060,42,0xa150e481894381448681b51c203a5448d09b214a2291831a89df169a2dd05a28e6c0c1a4c400061794311862186b38dd5288e3afc76018a31d0437446b48a4414ca159c69682022f426298c4f0d6a⟩,
⟨2885,0x69b84960e004381e40d0060,41,0x131a268a5a44a0b10f4297a5ae07d010b12ba6506c9f097f32f8a60d4c36141430a65074a6d14d92dcc48d45a294471ba24c407c28ec01d7e35a45a60eeb169262785ac8a420ace34b41010d6a⟩,
⟨2893,0x6c8f5efa6ece883d81c20da06b03501920c005d02c015209b048821c10007102080e006c01b,19,0x4f7cbf817fb31103f14541891a1a8618d4a7e8d361492620cba698a6313c48d0a1309b2⟩,
⟨2527,0x3647ac7d3767444960f0070836412208703c81a0082019,31,0x174c3ae0aa11a942d345538e97157a335c5288a460bd0277c5ba0e6c310618349880ebe1d7e5d34bd098a6313c29945cc0b591a5a57ecafe8ec0⟩,
⟨2641,0x69bb3a20fd07883a01c20da06802e81600a9050026c122087,3,0x5fc07ed8fc5⟩,
⟨2893,0x1a6ece884001fa0fa07883901c20da06c83241740b0054826c122087,13,0x10b22b986050c0617f02fa453248fc13a614a248d0afd9444⟩,
⟨2893,0x37afac7d3767444960ff07e83c41c20da06c82c012208703c81a0082019,38,0x33881240ca6150029585e7130a335c2a60d360980351c3ad064a0c904ca45a694fd2dd25b2053198830c1a4c4075f17192f4234b45328100001848d0afd95fd2d6251107600ebf⟩,
⟨514,0x34dc24b04381e40d0060,30,0x20f93392d242d344ef95fb168a35a0c430d6716b212fc5210eeb14882d305a48a650ace34b41010d692f426298c4f0d6a18343b009880ebf⟩,
⟨1055,0x69b84960b104802180f2068,33,0x18a6170e5c6437202b80be4174c597141f1e0a256c761060d1d7e1730aba8d4b15446240c460f1530fe61f8c3e8780060810d078998803106160875f0363⟩,
⟨1383,0x1b22d37092c1c209004301e40d0040,58,0x4db84b904d6238cb8b97911dd46288bcf979e2f42124c7408a38146c4cfc52615b62b663bb47838a7328662cbc9880ebf1e1e3c50786180830ce3c44be98f100b982a88c3f987e3136624c3c00304086862001b1841f0be4352cc3e8f133106160875f16eb1d1a6240c460f15⟩,
⟨1383,0x6c8b4dc24b04801e40d0060,42,0xafb8f061cd63ba8c530b7c16e83bb419197190dc80ae02468b980ace17c86c10ec21d803afc2e615751a962a88c3f987e30fa626cc49989031183c543c0030408683c4cc4018830b04080875f0363⟩,
⟨2527,0x1a6ecbb892c23005801c0080032008,8,0xa00184814f826931060d8c3069310⟩,
⟨2626,0x69b849609003c81a00c0040,49,0x48a092639a0ad989b7267e2844adb0f0714e650cc59793101d7e3c3c78a0f0c3010619c78897d31e202a88c3f987e083e62702f809df2e326298c4f0567060810d0c4003630f001730c48188c1e2a352cc3e8f13310616081010ebe⟩,
⟨1055,0x34dc24b04801e40d0060,44,0x1dd653645be15f70b541bbc24685d317302908a2385f10be0277cba69719314c62782b3841f060810d03c00ec006c662003068ebf30aa3c442e605821d7c352c55118833120623078a987f30fc61f47898202⟩,
⟨1383,0x34dc24b07001e40d0060,39,0x2df491a85d30b682e6057e989e288e28c82f80d761b043604760060d1e185fc8c040f112fa63c402e605821d7c352c55118833120623078a9214083e61fcc3f157530fa3c4c1010ebf⟩,
⟨1490,0x34dda3fce8892c4582240cd03841b40ba04881e4080019,13,0x5d2288c5110539943315fa2cbc76013102fe4602090a0ebf⟩,
⟨2610,0x36440da06803241600a9047822010c060,19,0x3c089fd91be225a44f489396eb1b942f8460d0f122fd85fc878898121e1a6240c460f15⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨514,0x1a6e12581e40d0060,52,0x2d5a3b94a6b86ba231622d078411be224e5d34a2218a60ba6627851905b41730174887290f4241c48d02b392142292107cc428a8330fe2a886a5957530fc5f4cbe018552fe461f42c10f0c1e283c3c7880f0d1e223c4c1010ec03106183475f0ebf⟩,
⟨1055,0x1baad90e9b84962050bc02c40f20720340168080038,8,0x1bb428bc7358cb9163c342075f8202⟩,
⟨1383,0xdd5092c2f0110078036813009003c81a00c205a01c0080010005,9,0x18900410623051782c31bb439ac8ee989e⟩,
⟨872,0x6b1b3a024b08c83f41e20c905802a41200870390184080019,44,0x2f20da070216b701084d8c98d0c4c31444c4434794b71d024dd49d518072fa02c3cc3717f02fe25fb8adc021a283844c03020a82286a6230c48131000183e148ee957615465a5821a987e30fe6298b8c9444⟩,
⟨2626,0x36f99a212584642000ff07e83c81e20c906082e81600a9048021c0c2040,19,0x535ca4c15fa28ce5414a5615152fe02c9085714111ea00868a19800c1f0a4774a2218a2⟩,
⟨2636,0x6bd358fa3e10c03fc1fa0f207883401740b0054821c0f2058,23,0x356c0ee8ce92938336884b955f2ab2574c5d793e130d83d40a0b941430a26158a6d14db00183e14a220ec0⟩,
⟨872,0xd37674049609004381e40d0040,67,0x10f4340865411140f781f5827b050202106408c4a2be657c465a0a4c31182cbc5990a421dd437807768a5731445bacc4a0368083e3b0075f91dd2aec040017897132e305c84b8a0a441a6a627877205fe23bc159cbcf97172e125c58c53171901c017dc182043530fc0d8c2e6059530fe5a586a6076e310600301010ebe⟩,
⟨872,0x69bb3a024b048021c0f2068,18,0x5178b3f16d60da0522179f2e2e03802fb85cc086a1654c3f0d4c30fe3af8101000c⟩,
⟨1055,0x34dc24b078024010e0790340164080018,58,0x64095ef07ca31289b988a5234822d044187da07ee3930060009212062410bca170c2fdc157cc530cb41ea6511c736189e3162344c68e8d121a3834b40060f851d801db8101188531206230c4304350b286200541856b1a6c15f82c9943310302cb843e8ebf06d0163cc418ebe⟩,
⟨1383,0x1a6e12582400f207203881a00b005502000e0030005,32,0xd0c0fd01f4071801242410bbf97092f225de81aa179f2f3c5e6c51784b10abe37681b1860d1d7e37a43b702020ad615f821a85943100620c75f0cdd⟩,
⟨1383,0x6c8b4dc24b078024010e0790340100070018,50,0x9a713c728ce1634a561375163a56206250ee51dd607ecbf817ef1bbe378051a18a61e9e28d872a8bcc0ace30681010f8523ba107cc4b0e8d28225bac40c087d0b1e3b00a198b2e1d7e33a410405930afc620cc48188c310c0da00060ebe⟩,
⟨2275,0x6eab645a6e12583c012008703c81a0080018,58,0x70f097b1208238c68697922f3a5e54b8517082e0c02481fb82412fdc42b8258855f1bb4628873598941f0a003c8ee876e040415ac21a8594310050cc40c0b2e10fa163c20f8cdd21aa3b0084c0ebf205026c84e005670b2233ac10405930afc620cc48188c310c0da00060ebe⟩,
⟨2879,0x3757a6ece8892c36c0cd060829812c08804001e40d005802a80d8040018,34,0x6720ee50e3e4d3835897ef1dd61a342c69123150054549bb13cf1342267c74b8d0d262037a410105950ad650cc40c087d1d7e163cc418ebe13645e04bd098a6⟩,
⟨1383,0x3645a6e12583c012008703c81a0080018,43,0x56204bb0ee51dd6377c6f00eed167e31280fd98a611c640a08961098136427002b3859119d233ac10416eb312c00307c28ec00edc0808c48188c310c15f82c98818165c21f475f83680b1e620c75f041f⟩,
⟨1055,0x1a6e12583c012008703c81a0080018,31,0x229c6fa88831c3c3a14060090312083434bd097942e1812c42af8dda314c39b0c4f0567083e3afc006076e04040da02b584350b286200c418ebe⟩,
⟨1383,0x35379ba0b004701f00e0067033013609804001f40e406102d014009a02000d8060022005,5,0x1620e36153c62d80b3⟩,
⟨1383,0x34dc24b048021c0f20720340164080018,64,0x2cd8080070810c41c0a4d8c98d058d0b1c4dd4adc15881dca159cc518e821d8418349880de900181db821a859431005110c3517ef300e5fc47a50f851a3832d0af98c4a2be262c46968d1d1a6c50cc40c0b2e10fa163c2c98ebf083e3b0068997262f026298c4f0d1231206230c4303680afc620c75f0202⟩,
⟨1383,0x1a6e125824010e0790340164080018,35,0x26dc4e00ec714b43a182b397a12c6e6298af995f1313c62c468e8d121a3834b4760020231206230c430d360afc164ca198818165c21f475f83680b1e620c75f041f⟩,
⟨2275,0x1ba9d916a6f4dc24b1180874390179078830416008703c81840b0018,35,0x339027b8ee4175e56e089c14b72be2312807e810419d2336886a8d092cc615e4b8b979f2f385e840060f850b1e51107600ebf312c34d42bf05931d7c620cb759890⟩,
⟨2879,0x6f5b753b21d3767444962240e003c81e208103c8184080018,29,0x116b2bf44c688c014672a0a1634a56151526ea2c74ac40eea1bc83b0898814441d8037802c70eed103021f42c7988328663afc75f0b2e⟩,
⟨2879,0x3753b22d90e9bb3a224b118089043a1c007882040f206102c0100030005,26,0xfd8ce919b4598c2bc9719167e3128a5b8eed1d802060597087d1d7e163cc4b0d350afc164c75f18832dd66240c461886⟩,
⟨2885,0x3591a6ece8892c2000f607903c41920a904c021c10007d030816008003901b0080030011,41,0xe4822ce2abc9e397a515005df058e871623004d4c62d84ac0b1a31284c814b70b1c4c406f4988c310c15acbf817f32ff25fb8c0397f11e9450cc40c0b2e10fa163cc418f85213026c85320a6c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2893,0xdeb6d3b645a6e125824010e07d03c81a0080018,61,0x177d09ea1c580f30ce41bfe33047110cf5096c3ba8ab195b9168a37a43b70593086a1650c401863312c5bac4db89fd1d2e34342830a6c14ae2cfcc0397f12fe04774006189011c6159cc0b17f22fe65fb87a514331f0a3b0020f881810fa3afc2c78b2e311862181b411de040415f8c418ebe⟩,
⟨2905,0x34dd9d112588903800fd07903c41920b70548260080018,19,0x459c8c01498278e1634540058e26ea2c74adc1588262015aca198818165c21f42c79883⟩,
⟨2893,0x6f5b69db22d37092c12008703c81a0080018,37,0xee4169a2d644d909fd167e477400608e3302c5fc8bf997ee23bc08082bf05672dd66240c461886300e5fc4bf80f4a28662060597087d0b1e620c7c2841f06d03afc75f0ec0⟩,
⟨1424,0x369db22d37092c12008703c81a0080018,62,0x8b39490230c16346250a8026ec16400fd899a1342336881416630af25c645a68a6c14ae4c402b597ef2ff2625869a85931d2e343484c09b213fa2cfcc0397f12fe0477400608e3302c5fc8bf997ee1e9450cc7c28ec0083e206043e858f165c47781011890311862182bf18831d7c159c1b40ebf⟩,
⟨1424,0x1b22d37092c12008703c81a0080018,57,0x4661dd6558cadc8b451dca292c74098a20b202d6474b89b2136e34344fe8b3f11c65bac74698961bd200308ef11dd0edc0808c48188c310c15f82c984350b286200bf817f330c65fb8c0b17f2300e5fc47a5041f28662060597087d06d0163cc418ebe1f0a3afc7600567⟩,
⟨2275,0x6c8f4dd9d112584001ec0f104382000f2072030816008003901b0080030011,42,0xb5c116c150003fc6851180163a2d142c70ec2262037a42b5857e2fde14189a9855401663b945ac8b1f1364601cbf897f01e9450cc40c087d0b1e3e1475f8ec02e4c6298c4f000c3100620c75f0b2e⟩,
⟨1383,0x1a6e125824010e08003c81a0080018,54,0x38c06b1096c3bacab195b911c6153c0598ee514962d6458f8e971d0a26c84db8d0d140618349880de900181db81010593086a1650c4017f030c65fb8c0397f11e94107ca198818165c21f41b4058f31063af87c28ebf1d80159cb9317812f426298c4f0590⟩,
⟨1055,0xd37092c12008703c81a0080018,38,0xa0e95fa263854142c68ae526ea56207728eeb0b1c377c6f00eed0ace62782c8180730d45fccbf897ef1e9439ec20f881828662cb8988087d04043e147600ebf06d0163cc418ebe⟩,
⟨1055,0x69b849609004381e40d0018,19,0x62885ab18942f3a6298ba4974d0ad22dac532841f0afc620c75f020231206230c430368⟩,
⟨1383,0x3645a6ece8892c1820b104802000f20710340168032005,22,0xb8b80a02f3e1088517864a0c903304a0f8d080c1a4c4075f876e31063af8c48188c310c17302fb8202⟩,
⟨1424,0xd916b1f37424b0bc03c013009004001e40d005a02c0080032005,12,0x1be45c5867e81301c2033041040d0d148c17a02e60e8d⟩,
⟨1383,0x6c8b4dc24b078024010e08003c81a00b4040,71,0x22b0540065913424260b3904e613643d9c672052b2ff2312827b90d50c245fccbf700fd19d2337410f84d5154442b8a2502081a6a15300350435314404c0260033000760280c4a1717314c5e80bcf979c2f4216402b38a3606c618349880f851d8047743b718831d7c17302fb82020200107c0061433165c3afcc4b16eb31206230c430368⟩,
⟨1383,0x3645a6e12583c012008704001e40d0040,17,0x171501405df421a862d1a96159c3068de900181db8c418ebe0b9817dc20f8202⟩,
⟨1383,0x1b22d37092c1e009004381e40d0040,38,0x40c0b1d2aea153421a84c001405620b8c8ee5314c3bac72a8ddf1bc0376877685671d8021f475f91dd0edc620c75f05cc0bee0808080041f00182cb874696eb31206230c430368⟩,
⟨1625,0x6c8b58e17804001e40d005a02c0080032014,12,0x2e3037d02600cfd0a9438406608d0d148c17a02e60e8d⟩,
⟨2275,0x3645a6e125824010e08003c81a00b4040,53,0x14b7189408b807e8ce91a125fccbf70146043e55d48570d3500d410d4c510130098000ec05018942e2e6298bcf979c2f421964760060d1bd2003c8ef11dd0edc620c75f05cc0bee0808080041f001850cc59718962dd66240c46188606d02c782b38ebf⟩,
⟨2275,0x1b22d37092c12008704001e40d0040,17,0x171501405df421a862d1a96238c3068de900181db8c418ebe0b9817dc20f8202⟩,
⟨2635,0x37ada6ece8892c4481a007903c414209004081e40c2040,30,0x8b595fa23004c68a339505239852b0a8a9375163a56207750de41d843af86f491de23ba51106f00b061dda504458f0ec028662cb875f9310⟩,
⟨2885,0x3645a6ece8892c1e20da048021c1020790308168080019,33,0x1fb19d20518b8c8a4b15d434d400605f72fe05f98bf90c4a296e5fb8bf98f4f1f0a51105830eed28222c78b7598901d8050cc5970ebf26206230c431896⟩,
⟨2893,0xd9169bb3a224b0d004001c00db05802400fc0790200080032005,19,0x3ba858a9719239804c09c2136231063af88ef14112dd66240c4618861d8050cc5970ebf⟩,
⟨1383,0xd9169b849609004381e40d0040,40,0x22a5c64312867b14962d145750b4d2fcc5fc0bf90f4f160c378077688e328222c78a2205672dd618349880de900183e14760076e31063af8c48188c310c17dc20f820228662cb81b40ebf⟩,
⟨1383,0x69b849609004381e40d0040,46,0x5e60dda1e9c280cbf809b2300a601858f8b24163a5620aba8ee50a9a10d452205fe09800280bd097191dd662985268a3b0bf462782b39433165c30687c28ec01d7e1db8c418ebe310c0da02e605f70404040020f800c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1424,0xd9169bb3a224b07802400f206802d0104032005,20,0x82e0280ba61717125e5e80bcf8a360b201db8c418ebe31206230c4305cc0bee2e605b58202⟩,
⟨1530,0x66e849609004001840b605801c0080032005,8,0x2e2a0280bbe84350c5a352c3068de9⟩,
⟨1424,0x6c8b4dc24b048021c0f2068,71,0x5fc08b391861e904f1c4d916341dc8225c2958c4a1574228055f86620c2403f426104d519d23368c440d092cc62a0c10f95751a6a01a821d84350c5004c0260033000760280ba617172f405e7cbce17a10b201964c4b0363310018349880f851d803afc8ef1890311862181b40100173017e85b585670bee173020f876e1d7c00301011883⟩,
⟨872,0x34dc24b048021c0f2068,43,0x22b035c146b2aea2af4a058435148c57e8b7300ef2f425d344d909b7179839b07758b4c314c278c9bd0b49313c164052d8b6b1730159c2fb85cc083e62181b4076e1d84306876018831d7c3afc101000c⟩,
⟨1055,0xd916b1c4fc24b078036819809804001e40d006102d013c09a005,28,0x2c403ba877209b7191629a04fe8a2f193639acbd3179c2ef8629827a80fd03f631540f1810419d23374104189b312634546f48c4f⟩,
⟨1383,0xd9169b849608703c81a0080018,36,0x2fdc3d2887d841f1dda3204b1b8c4a0b1c3fb07e41411215850cc2b78b2e262008080060f851d8015f82c78593310628081b40ebf312c5bacc48188c310c61fc2ca8ebe⟩,
⟨1370,0x1b22d37092c1e00790340104030005,22,0x2ad091a19d228d8104056b0b263454c48188c310c61fc2ca8de90afc620c5328b6b0eea2e6075f0202⟩,
⟨1424,0x6eab591a9bd2067f441214e0a303c41c80d006683241600a903a01a00c205602a8128062005,18,0x49f0e4830a608f83ca01e602f2506c7118e042d763068007989328886288c4a1890⟩,
⟨1360,0xdd56c8b4dc24b04381e40d0018,68,0x2abe3d389de97f33026605c89c15c82c644f242c80c1c189403f40820ce919b4435468496630aa015e4ba617172eb85d40bb317a02f3e5e70bcd8b563144625030693101f0a2808541858f0ad66214c4b0d1531206230c43187f0b2a37a469a857e0b26620c5328b6b0eea2e6075f020228883afc91a855a0ace00307600368⟩,
⟨1360,0x6c8b4dc24b04381e40d0018,20,0x1982342451785792f425c64c53055016d629942b382020afc620cc48188c310c61fc2ca8ebe⟩,
⟨1370,0x1b23d3767441b40ba05802a414009104381e40e206803081680b2040,36,0x158a380c775959415b82c407f381ff2f70320462517ef2fdc2ba89199232282242b07a994473162344c68e8d2d00183e147600d3631206230c4317b0314c6278a198b2e⟩,
⟨1370,0x1a6e12583c010e08003c81a0080018,48,0x2dbe2230b0f88ac0b1a5aa4b1b8a8026ec5650c3c0fec1f902c409f085682822511c8958fde21302c7c4d909b7141415687360ec2262037a41010f851d8015ac2bf058f0b26620c50105500ade0da0a198b2e30fe165475f0ebf⟩,
⟨1370,0xd37092c10e08003c81a0080018,20,0x2fe03c907a512350ab450cc2b78b2e26203e14760058f0b26620c50103681d7e61fc2ca8ebe⟩,
⟨1383,0x6c8f5eda6ed2067441d00da06803001600a904382000f20680308164082020,25,0xabd141c1ae470c07da213226c8c51908e214a3a0868e8d2d1d8021f4c48188c310c5d34bd098a6313c296c5328ec2⟩,
⟨1370,0x69b849608704001e40d0018,45,0x141d27c23bac8138b4c169229285a50567246a2f30736055b0eea296c5cc0a650ab43b0860d0ec01bd2080850103681d7e2a0c2c7856b1a6c164c2bf1883310a6240c46188630fe165475f174d2f426298c4f0550⟩,
⟨1360,0x34dc24b04381e40d0018,21,0x144415d439b02b78dda16d63bb42ad055030fe28082c9858f0b2a620c75f02021f0a3b0075f8368⟩,
⟨1370,0x3645ac6ce8092c2f00f006082c0152098048821c1000790340184080019,39,0x5e44471177e040e1c346278a34190631305780fec1f902514a08912b1fbc426058f89b61d2e27d06868a440bd04c400060f851d8017302fb8d4c2aec2a8cb4b077828664830c461890⟩,
⟨1383,0x68fb3a024b08003241820b0054824410e040,11,0x58dc5901411246648c8579042e1f0a12fca19920c⟩,
⟨1384,0x358d9d012586402c00c9058028012208704001840b0020,8,0xe1a320c6260fec1f904c40abb1696⟩,
⟨1370,0x1b22d6367404960f006082c0152098048821c1000790340184080019,33,0x4d50ca83324295812a0b5642b02b4006a098000ecb8b977f314c5e7cbd0855a15046230c480ec00b9817dc080000c2aec2a8c3bc0d352d2c3530a19920c⟩,
⟨1370,0xd9167404960f006082c0152098048821c1000790340184080019,37,0x6ac0ca81c6026a8c8600d4309401d80fd1fd83f20b8b977f19d23374856179f2f38082051b16eb0cb2156890614331d804c406f485cc0bee040000618961a9855d8b4b0778⟩,
⟨1370,0x3645a6ece8092c1e008704001e40d0040,53,0xf9c1902438c643112b0e2226d48bd05320a56198c32a04d500d43128260003b0e4603f4b8b977f19d23374bcf979c041028d8b758659312062305978b320ab41de0b4b0d4c30fe183475f0de91f0a3b002e605f7040404002a8000c05680da075f9896⟩,
⟨1424,0x43a19006d03401820ba058026c122088,3,0x43f08fb97d0⟩,
⟨2275,0x6c8b5360f007003041740b0054826c13009104382000f20680308168040019,40,0x18941c3064315c8190243488620fa8255c59ccb33859030606058bf917ee215c5128c51072331285dfcc53179f2f42196451b0ec21f0a17302fb810000186258c4990ac2dd662407601433⟩,
⟨2275,0x6ea7645a9bcdd092c1e00c105d02c0152098048821c1000790340184040019,36,0x142808d07750d0d09804e4cbce97152e1a1900bbe977b2f02102831686250cf633e4471860d262037a400784bf0b9817dc080000c28225baca198ec0313e6268c499890⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1055,0x3753b22d4de6e84960f006082e81600a904c024410e08003c81a00c2019,37,0xa141dd434349c9979d136e1900bbe97811d8e1668322841f189e3204b1b8c4a1fd83f203bb078211c618349880de9001817dcc4b10ac28225baca198ec0313e6268c499890⟩,
⟨1055,0x1b22d37092c1e008704001e40d0040,68,0x136414ac80c86532ff259c826a97ee2266153003510ae21aa130001d88e43144596cb8b9791312833acbcf979e1468082032c8a361a8e52d02db864a0c9819209939329127e2a8020f94111d065bacc4998902866623052d8b2e310c15687610c1a310618349880ebe1f0a3b002e605f7040404002a8000c05680da075f9896⟩,
⟨1370,0x19d012583c41820b0054824410e07903401840b0038,20,0x1cb66240bf8188c14683c908fa842e241850cc9880de91f0a12fc73d92351d803530abb1696⟩,
⟨1370,0x1b22d37674049608704001e40d0040,58,0x61f024c2fe442607fc9634136a3b908bd052b19c8356c62506630ca813dc07e84d519d233742a6006a028c130001d97172f3e5e7026286591d063a34c48188c165e2cc82ad0d350ef05a586a6187f1d7c003c2e605f7040404002a8000c05686258a220ebf246a107c7600368⟩,
⟨1600,0x36459d1cdd092c1e20c105d02c0152098048821c10007903401840b4019,40,0xe18313cbbf8c492f3e320486206591f504ab899c93350eec59ccb339830302c60742c817f22fde5fb87a50ec2262037a47c285f702000030c4b1444246a42b0b759890311862187601433⟩,
⟨1221,0x36459d1cdd092c1e20c105802a413009104382000f20680308168080019,32,0x45c01a80a304c000765c5cbcf84c50cb234d4a5a05b70c98190030693101bd2003c2fb810000183a0c52d8ec20b985044b75989031186218a198ec0⟩,
⟨1055,0xd9169b849608704001e40d0040,26,0xbf80f241e94102832986250cf635282629433165c156891a841f310618349880ebe04043e1476004bf0aa00ad01b40ebf⟩,
⟨1221,0x6c8b3a024b08003241820b0054824410e040,20,0x16403d48b1b97f017c22a089199232161e2bfc2b3842e241850cc60d0f85097e55d85519696⟩,
⟨1370,0xd9169b747d9d012583c01c00b0054826012208703f01f00f20700340160040019,29,0x112e28f03a5c2a609b5136e179c260012c2f425c6477298a61cd239a01040bcc148230687c28ec00b9804000060d4c2d2c624cc48188c⟩,
⟨141,0x1b22d36e74049610007882e01600a904c024410e0790308160070014,29,0x381011a078c6748cca18ae340462510c129723920bf997ee29ae3fd07a8000c1f0a6258abb0d352d2c3530b7598903118511091a8ec0⟩,
⟨1370,0xd9169bb3a024b04381e40d0040,61,0x1211268a4fbc98d15d327c23cb890d941728286148c289856306a61b0a6d94da1dd4379009609b52a0a5098aaf9559011a48d4a220e831d1a1568b759893312062305978b32098a1de0b4b15761d844c4075f0de91f0a3b002e605f70200154000602b406d03afc7768dda1bc0377c20f8202⟩,
⟨1055,0x6c8b4dc24b04381e40d0040,50,0x7348b221dca3784a8295af1ffe4310957133926744cf4b399667315660c0c35186f2fa05fc8bf797ee1fe82c18a088bcc1d065bac74698902866623059718860ab4377c6ed0eed083e3b0860d13101d7c37a41010f851d800ad01b40ebf⟩,
⟨1370,0x19d0125858023009804001f00e406102c01580a803801b0064028006,15,0x1974387871f0cd208cc11a170e2eea130065d0cb90ef035303068de9⟩,
⟨1600,0x69b849608704001e40d0040,38,0x58e9515163e562052689b2165c156867e8df51c20343452305e814063b0075f000f0200003015a03681d7e3bac51d97192f0229102e605f71dca17f8bd098a60aa00808c4f041f⟩,
⟨2275,0x1a6ece8092c2000ff07e83c41c00c9054824410e040,31,0x4d143f39498242252709f790972abe4f44aac95d330d460cc9f08f50282e5050c29185130ac536c597842e2d2c55d843e8f85097e0ad0a221235⟩,
⟨2612,0xce8892c2000f106d03241820ba05802a4122087,9,0x17d12fde47dc7a50fe226203e1491a9433⟩,
⟨2625,0x34dd9d112584001fe0f107003681920bc054824410e040,18,0x9b4986f306e59e4b35180530082c74a5a132b0c944ca451a060d26200ad0a198b2e⟩,
⟨1055,0x34dc24b04381e40d0040,35,0x3d40a6c864c2d242904ac41433165c238c91a94441cd8376877686401dca17f8bd08eeb314c28ecc4f041f056818349880de91f0a3b0075f83680b9817dc2a80202⟩,
⟨1600,0x1b22ce8092c152098048821c0f2068030810403200a,60,0x18665b287020795118c22ec1a70ee4114014d86ad8c4a098413d007e8ce919b4256c68496630a6801a8c51021f09800cc001d872331285d30b8b977f2f106298bce97a02f3e5e78bce17a11a6a19647600de90b9817dc080000c16d616c8c4d9893312062303020b9815465a585ab8d4c⟩,
⟨1370,0xce8092c152098048821c0f2068030810403200a,22,0x2a5055a1a1a17a052204c01dd25e84bc09719169862984f1989e0c80003c2e605f7020000305b585b2⟩,
⟨1600,0x34dd9d112582c412208003c8160082020,5,0x7082428485c75f8b98⟩,
⟨2625,0xd9169b8496178078021c0f2068,33,0x91a0d9e39a4ba618a62f005e043168635157a1964523060d262037a42e605f7020000305b585b2312062303020b980ab4107c2a8036804043afc75f0363⟩,
⟨2625,0x6c8b4dc24b078021c0f2068,36,0xc1e1680348891a0c5218b4734974c2efe5c68c5317a02f3e5e6cbd08a41310618349880de90b9817dc5b585b2312062303020b980ab4107c2a8036804043afc75f0363⟩,
⟨1625,0x1b22d63892c2f008003c81c80d00610100064028006,20,0x468130050797151bde5c34bbe977b0c5a189467c8e100cb23434523060d262037a42e605f7⟩,
⟨2628,0x7e83941b80da06803341920b0054824410e04c,2,0x61996ca⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1041,0xdeb6c8b53624b108882428011806d03401600a904c024410e07903801a00c205a02c0110082038012008002e014,34,0x7020a440f2a225077208a019c8356c62504c209e803f46748cda1a12598c10f8d351d800030c4d9893312c5e20208973f16d612fc43e8b9831446250c531890⟩,
⟨1218,0xdd569bb3a224b07903c41c00db05c02c012c09104381e40b0041,29,0xebd16a061dcc0b186a303a602cbdc17f32fe25fc8bf797ee1ea03d288560f851730511075f92351d80599c9b1133d0c98183499c9310⟩,
⟨1041,0x3645a6e125821c0f2068,56,0x9aa184465e852b025426c8a1304c20822153003504c0066000ec316974c2e2e5dfcc5317a02f3e5e78bce17a10cb248d473d8a412dd63b00c41860d262037a4007810000186240c4606041730296c76105cc0c80156875f8ebe06c616c85b5841f0bee15401010368⟩,
⟨872,0x1a6e125821c0f2068,44,0x11682a0c35c8aa728165b98a220abd0ba629183168629246e5e84bc0974d136426dc5a60eeb314c278c51d989e082262142ad05b216d62e6020f85f70b9815401b40ec031060d8c30693101d7c3afc6f48202⟩,
⟨1041,0xd63846410007903401840b4038,7,0x628852b98942f3e6298b8b9719⟩,
⟨1055,0xd7b69b44600e905482000f2019,8,0xc00511c5f0944418343b00c48188c⟩,
⟨1218,0x6c8b4dc24b04001e40d0014,50,0x26a8612197a01a8295852f0000130012e860d2620296c761179f13fa26c889696eb242810d01820363310055d418f89df08221d902e6041f1a6c3c3075f8f122fe43c44c3f987e1a9661f478998833120623078a85f70b040da075f0202⟩,
⟨1218,0x3645a6e12582000f2068,54,0x351060f0dfa140028384c22e985c68bd0179b13fa26c889696eb0c1a2a8818f921417302bf420f8d361e243afcc040ec02fa63c40c3f987e08680c104ef84113120623078a8d4b0bee1d9010105cc0b043af81b198801e18620caba987d1e265fc87888368⟩,
⟨1041,0x1a6e12582000f2068,52,0x16945e8474118a6147862782611235146c24d03720b9815fa485020f84340608277c2088a5b1d843b001b198801d7e37a478907642fe46020c2a8f112fa63c402e605f70b043af810115753120623078a987f30fc34d86a5987d1e263c301b41883⟩,
⟨514,0xd37092c0f2068,38,0x52593aa1cba6298b8c89df060810d09058eff283c50cc5978dda16d63bb4208987f2aea61f82fb85cc2fc461f43b205821e183c507878f0d1e260da010103633100620c75f0ebf⟩,
⟨872,0xd9169b84960790300164080018,79,0x46f08d808cd164609044418890205042604531505073a43546c01765010816447758ee5314c3128b1b8cde174c33acadb13861c8610d4af815f21968081853985961f9236348608d351ba8625876113100b2862002b5857e0b26003c006189031186218bf817f32f785f40bf718072fe23d3ca198e4204043e142c10ec010302cbcc43988510fa61fc2ca858f31063af875f8d2d⟩,
⟨1041,0x34dc24b07802401000790300164080018,53,0x8f6191e312864095f02be43bac7728f6e2b6c4e182af8e3114e616587220e6c1ade3b08988059331206230c4317f02fe65f40bf718072fe23d3ca198e4204043e142c10ec010302cbcc43988510fa61fc2ca858f31063af875f8d2d2f286298c4f0368⟩,
⟨872,0x1a6e12582401000790300164080018,87,0x191c8ba11b022d823341208897110640a084c08a62a0a3b9461115632b700e6c1ce98af010858dc62511392be657c465a0f7521aa3db866f0ba6043e37441020d2f1baa62c020884350c1a4c402ca18800afc164c007800c31102a0c2b5989031186218bf997bc30c65fb8bdc180b2fde6058bf90f4f286639081010f850b043b0040c0b2f310e621443e987f0b2a163cc418ebe1d7e34b4b8c97262eca6298c4f0368⟩,
⟨872,0xd37092c1000790300164080018,23,0x35bc2b60ff606d034b47600e4204041608c48188c310c20605979887310a21f475f987f0b2a163cc418ebe⟩,
⟨1041,0xd37092c1e00790300160080018,47,0x5968afe95fb1edc2c7cafc09b2136e4cfc50395b6270c29cc2cb0e431ade3b08988059331206230c4317f02fe65f40c3197ee300e5fc47a794331c8408087c285821d8020605979887310a21f4c3f85950b1e620c75f0ebf⟩,
⟨1055,0x6c8f4dc24b0d483c81e20d404802000f20740390160070018,49,0x984237846c04d90241142a4a84b6010c4296242589f690991c2638606fa8e97147c294c76113101c8408087c28ebf001e0030c48188c310c61fc2ca97f92f785fb8c4e98a31d044354b2d059331065fcc2c10ebe1d805e84c53189e⟩,
⟨1218,0xd91eb234dc24b07903c40f205802a8100072018,57,0x10962c6e5ae062695c82ce4558c89c0f67296c57c462501fc1dca2d6484c09b714e02700761000c311862187a817f030c65fb8c0b17f2300e5fc4c4e98a6313c4354b2d0ceb0b265fcc7a794331c8408087c28818165e621cc42887d30fe16542c798831d7e160875f0ec0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨872,0x69b849608003c8180080018,42,0x91a8590083e13086748ceb1ba835e06e882041baa62c02088368262015f82c9800c31206230c4317ee2f885fc87a794331c8408087c285821d8020605979887310a21f4c3f85950b1e620c75f0ebf⟩,
⟨1055,0x3757ac8cdd07201f80e806c0324136098044021c10007a03881840a0030010006c030011,16,0x190202d87b5854f189402cc62f8ee500186230c43187f0b2a5c30b9318a6⟩,
⟨1218,0x34dda40cd1892c38013608003c81920bc05802a40ec04001c00c802200f,16,0x294e22d029103dc07c81a3456e1375163a620c3069433165e621cc42987f⟩,
⟨1360,0x1b2311803f41e40e806d036019a0c905c02c0152087,7,0x5ae0a0710d62b8c3d9c7b70f85⟩,
⟨1370,0xcdd08b43bc1ce0bf03f81c00da067832818c0b7054826012008804382000fe07a03b006c03000f,15,0x2b4c72603e718f20f94346936e204a40a012290980b2a003c00603f7⟩,
⟨1370,0x37579ba12588b43bc1ce07f038019e0cc0650318152098048022010e08003d01d803000f,12,0x1abc0fd41fb0c841d8e54142ad0eeb0c1a164cbd818a6⟩,
⟨1055,0x1a6e12583c012008003c8164080018,76,0x14e054542610b1d2b78156886a11dc2c2c1540ac4041f0124157c21a876e1d841834988059431000030541856b30306088c1b97ee302c60a8bf918072fe237a46898d22313a32d07b70d2d2fe63d3ca198818165e621cc42887d0b1e39087c285821d803afc68e8d360b265c30ba298a6313c3a184b80e2c1cd80808689189031186218c3f85950afc620c75f0368⟩,
⟨1055,0xd37092c1e008003c8164080018,52,0x1dd62b14aca0adc19022c407f38feb315647dc20f8e6c2620164cbe817ee2f705fbcbe217f2300e5fc47a794331c843e142c10ec010302cbcc43988510fa163c75f8d2d1a26348810117b0314c6278689189031186218c3f85950afc620c75f0368⟩,
⟨1218,0x19ba0b004701c009b04c02000fa061028013c09a02000d8060022005,5,0x6ac0e36153c62d80b3⟩,
⟨1055,0x69b849608003c8164080018,80,0x21ac0904b5c054c215210fc98d11c1212e1a342c6936615b857e89ba8b1d0b1c5414adc158816b23b942610c81189410d43b715f32be2402020f97812e565c98c530cb4313c3db86898d1d1a2434b430693100b28620069b057e0b26003c006189031186218bf817f32ffe5fb8c0397f11e9e50cc72102021f0a16087600818165e621cc42887d30fe16542c798831d7c3afc6f48368⟩,
⟨1218,0x6eaf4dc230116888443a0f607903a019a0c906303141740b0054826012c07403081600aa018,25,0x134e278e51ac8e102450aa84fb484c8ee50cf05ac827e04f92b902ebcc40188330fe16547c2800f314c04100060582⟩,
⟨1370,0x1b22d37092c1e008003c8100040018,61,0x54f0d5819e064087180e2c57bc65a113809844a84b390f6721aa31282c881fb2f0233a467598a60412390c761060d26200030bf717ef2fe66058bf90f4f286639081010f850b043b0040c0b2f310e621443e858f1d7e37a41b4041f312c5bacc48188c310c61fc2ca8d350afc164c75f1883⟩,
⟨1388,0x37adac8cdd08c043a0fc07903c41c00c906082e816009b04c02000e806102c015408802000d8060022005,24,0x2b723ba8a5b86b11894153c25600b30e3e1c58b92977c03ba13d06720ee43136624cc48188c310c61fc2ca8104⟩,
⟨1491,0x1bd7dd56b2337423011686381ec0f1074032418c0c5054826c130096048021c0e806102c0154036018,24,0x2360425812294b127da426435996bb0a9e572033c0c4a09f207ec7c2800f31206230c43187f0b2a04100060baf⟩,
⟨1388,0x1baad7a6b233740f207883a01c00da06803041740b0054826c13009004382000f206102c0080036018,39,0x5b187b494d7297256e02b605d3175e44e0950967221aa33a46758cf3199434047b7000c31206230c430f502fe65ef0bf7180b2fde6058bf90f4f286661fc2ca8f851d8010d42ca1880⟩,
⟨1491,0x1b22d7a6a6c4960f106882601000790308160040005,22,0x27a01e3020833a462b8cda1a12598c10f97152efa5df03860c81189457ccaf88cb41d8062406f49896⟩,
⟨1218,0xd9169b849609004001e4080018,54,0x261113818944a84b3910d503f633a46798cca314c34042b60f6e0ba6156869a96eb312c1834988057e0b260030c48188c310c5fb8bf797f3302c5fc87a794331c8408087c285821d8020605979887310a21f4c3f85950b1e3afc6f4841f0edc620c75f0368⟩,
⟨1370,0xd37092c1e009004001e4080018,39,0x10f42a78c2e07d00fd804907181d0c26dc2af84b11c5829902830a0a1cd82940761060d26203afc101000c0b0437a420f876e06d010d42ca188031063af8b8617262f026298c4f04c2⟩,
⟨1388,0x6c8f37424b0fd04041e20c104c02000c20580100060022005,21,0x6b10a9e1c6005984b61dd63b944db95632b7256e0505860d2620163c2c98de92e4c5e04c53189e⟩,
⟨1625,0x6c8f3741f007903c41d00e006802c013609804001840b004d010006c030011,13,0xeeb0d6253642a78ee50cec316c38b070f09585e04c53189e⟩,
⟨1625,0x1b23d7b66e846021d0f8072038810007903c41d00e006803241740b0054826c13008704001840b4058010006c030011,15,0x44e05a210d519d659bc6670c4a0cb23e14c48188c310c61fc2ca94b6⟩,
⟨1764,0x6b233740ce066026c13006102f8174036018,9,0x54f0d5819d86408c4a31186218c3f8595⟩,
⟨1625,0xd91ebdb37423010e87c03901c408003c81e20e807002e81600a904d826010e08003c81840b4058010006c030011,21,0x54f02c419f474786e40e301c58af98cb40cb252d87610ec000186230c43187f0b2a5e04c53189e⟩,
⟨1218,0x69b849609004001e4080018,71,0x5324af88ee50dc827fc6ad87180e2c435025b0bd8136454149570b1f2dda5ba4b3c966a0cb215b02ad1781314c627826104350edc3b0860d060d26201650c40000c1a6c15f82c99890311862187a817f330c65fb8c0597ef302c60c0bf90f4f286639081010f850b043b0040c0b2f310e621443e987f0b2a163cc418ebe1d7e37a41b4041f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨872,0x34dc24b04001e4080018,65,0xac514d439b0528020818aa326c64597b02f023bacc53159415b832046250e431c8832d05880fe7246648c891a8590315647dc261041f1bd20da0c0397c42f705f40bf897f22fde5fb87a7881828662cbc761131010fa3908101057e0b1e164cc41800c1f0a16087600ebf310e6214c48188c310c61fc2ca8ebe⟩,
⟨1055,0x34dc24b079038412008003c81640ac018,51,0xf9011883cb0a3c386c4600e170fb442643e709b2211c4294c5115f728446250721970d2e826298ba3974d0abc15a47610ec00c1a21f475f8e420b262a0c2c7856b3106003c006058231266240c46188630fe165475f0a6506d034b46910202⟩,
⟨1055,0xd9169b849608003c81800b2018,23,0x161090a041f19ba081869a96eb1ba83b0075f857e0b1e164cc41800c0b046240c46188630fe165475f0d2d⟩,
⟨1218,0x66e84960e807083601920b0054824410e018,3,0x10147ee04bf⟩,
⟨1055,0x69b849608003c81800b2018,45,0x7aa12de230035c89b20fb41f383c110a527c23f8c91a90081ba235bc26112140ad25d34ba298a6313c107c6910d2d1d8021f475f8e42040416082c98a830b1e15acc41989031186218c3f85951d7c29945cc0368⟩,
⟨1370,0x69b849614104001e40c0018,41,0xe17147c4264674908e040c6288afb94221a6a5bacaff8dd43128390cc4f179d314c5d24ba68ec21d803afc72102020afc163c2c9988300181608c49989031186218c3f85951d7c29941b4041f⟩,
⟨1388,0x1b22d63e6e84960e806d03241600a9048821c0c0018,5,0x4051fb857fc6ea04bf⟩,
⟨1412,0x69b84960e004001e40c0018,69,0x12111dca51ac7b48aba29626058c0586fe0f044fa0bf917ef2fdc3c9084c8ff82836384c70c0df51d2e628c51f0a5321aa3a086748ceb043e37441020d2f262015f80060f85150615acc428b98246a2940b8c8a522f426298c4f056c2428163c2b4855a31206230c43187f0b2a164c2c10ebe1c84080875f98831d80107c5328368⟩,
⟨1055,0x34dc24b04001e40c0018,52,0x292010bca35909727a2312889390b11e9e07f0bf80ee519ae372c7920a51098410142c21235314c2940c4f056c242812fc2b4855a083e4c4072102020b2862002c7800c1f0a16087600ebf1a6c15f82c9988331206230c43187f0b2a3af85328368⟩,
⟨982,0x34dc24b04802000f2018,73,0x3df11680f5864094b11c9842589f693e12132307011f0e171d2e03f451f0a53020833a466d10d51a12598cc5114221a6a3454c4b05793128390cc4f179d2e2a5d70ba81766314c5d24ba417472e9a10d42b48ec218343b0075f8e4204041650c40057e0b262a0c2c7856b31066214007800c0b04624cc48188c310c61fc2ca8ebe14ca0da06f4841f⟩,
⟨1218,0x34dc24b04001e40b2018,47,0x1ea84b788c00d721f683e709b2211c429491a8e650ab65d34ba298a6313c62706910d1d1a2434b4760087d1c8408082c10d360afc164c541856b31206230c430a650eea107c5cc036824280f582c7988330fe165475f0ebf⟩,
⟨1370,0x6c8b4dc24b07802000f2018,60,0x28ca3e6890890e31dca5fbcbf717c204143fe0a0d8dff1c2e45e873285540e46156c6250a3e02c05e84bc0974d03f633a4c5302081c863b08c400e42040415f82c9800c1f0a1608760189314ca37a43ba841f17300da090a03d60b1e620c75f84c2312c5bacc48188c310c61fc2ca8ebe⟩,
⟨1371,0xd6469b84960f207883a01b00c905482601220800308160082018,45,0xc77189e52800ab132218945858a6a94d60aa816348be118b2300438ca359099213a3e8084b984d30486068be10fe3211c505c85a18802620164c0060f850b046230c430de90eea2e6090a058f310661fc2ca9235⟩,
⟨1412,0x34819d110e831812c091044021c05c028,7,0x3e6812088b40fb46214007800c⟩,
⟨1764,0x37ad9a410e85001e20e806683001740b005682a4130096048821c10007902080bc040018,30,0x78f14a01ff047f8a6a94d630a45fbcbe08554242219c477206b90d743e14c4d989331206230c43187f0b2a299491a8ec0309823349e39490⟩,
⟨1764,0x37adb4ed20669043a0f607883a01c00cd06303001740b0054826012c09104382000f207402c0104040018,33,0x148c29705b388b3987630a64fa484c941b1c2e28f8bce97490dc852408be13c7112e22682c20ec210fa3e14c44189331206230c43187f0b2a299491a8ec0⟩,
⟨1764,0x1bd6da769033480f607883a01c00cd06303001740b0054826012c09104382000f207402c0104040018,16,0x2b905af089c0ff830245fb83720f8531266240c46188630fe165491a8ec0⟩,
⟨2559,0x6d3b645a9b07883a01c00b0054824410e08003c81840b005602a8134070020,18,0xbf98a541ff0320470b8c4f147c1c58bce177c01fa315cc499890312c33a4082000c⟩,
⟨1764,0xda76c8b4819a407b03c41d00e006d03181800ba05802a413609804b024410e08003c81840b005602a8104040018,36,0x187c5b7412613e9263452e0bf917ee1e48614c84c8ff8283645e870b8554147c0580bd086e4189427fc7c2800f0018624cc48188c310c61fc2ca8a65312c48d47600ce9⟩,
⟨1764,0x6c8b4dc24b04001e405e018,66,0x50a888c2dcc47fca480abf1dca225c35c86ba11343b08c44174d14a65e84532855402c031280fd98a61d02628837212a12ce443546798d3524281dd46f48b98150615ac2c9858f26206200746800c0b0433a46608d010ab61568b7583d6083e0da072102021d7e3b002bf188331201308c46188630fe165475f1896⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1370,0x3645a6e12582000f2018,38,0xbf711270b081f6837212a121aa33cc680855b0ab434d4b75989610fa3908101057e0b263e142c10ec0150615acc48188c310c0da020f921407ac163cc41987f0b2a3af875f84c2⟩,
⟨1371,0xd91e9033a221d07903a01b40d906683181600a9048821c10007903081600aa038,26,0x90888972fde3b9444d0ff80414161070c0df5254228f8b2a8ce919d621f40060f851d806220c518e8214a45e84c53189e⟩,
⟨1764,0xda86c8f3fd9d107883341800b0054824410007902c010405e020,18,0xa0d8e1822ce28f8a48117c278e2afc55e88970d7222687600a652e9a5e84c53189e⟩,
⟨2188,0xda86c8c4420f2078839819a0c905482000b0038,5,0xa40277c4f2470c16b8⟩,
⟨2624,0x69b84960f206682000f2018,42,0x37f17ee11185fbc89388a00fb4220c372087d1c843e142c10ec0310a6220541856b0eea107c5cc121407ac163cc41987f0b2a3af875f8a5004045d34c518e8214a45e84c53189e0ab413085328368⟩,
⟨1537,0x69b84960f204001e409a018,47,0x53643008ee514a62ae838386fd1dd6188c358854f0e1e057c30693101c8400302c10de90eea107c5cc12140b1e620cc3f85951d7c3afc91a8a5004043b001eb17262e9a5e04c518e8214a45e84c53189e0ab413085328368⟩,
⟨1537,0x34dc24b07902000f2018,43,0x3da4c0b180b2fe45fbcbf70ff81c2638586fa8a3e19d233ac6670c4a0c022900721057e1f0a1608c4618862428163cc41987f0b2a3af875f923514a0080876003d614a45e84c53189e0ab413085328368⟩,
⟨2624,0x8743200d006682e81600a90538244110087,4,0x22f8438c9f78fa0⟩,
⟨2625,0x337424b10e83e81ec0e806c034019a0c905902c01520a104c024410e018,23,0x4064a829321189a1634631918021c658dc7d1902921a4401c89e981727c22900bfc93100b1e3e14be110b4⟩,
⟨2625,0xcdd092c1f40f607883a01b00cd06482c81600a904c024410e018,9,0x109d227a449cc0917ee14823f8c7c29235⟩,
⟨2625,0x337424b07d03d81e20e807003581a80cd05902c0152098048821c0f2018,12,0x14804f84be2982c30624ab85208ec20b1e3e1491a8ec0⟩,
⟨872,0x1a6e12582000f2018,51,0x7ec66407070d5c188c2a7870f02be312852096ed29fa5ba4b7416792cd41804bc0974d2e4c6298528189e0ab4130890a03d60eea37a420f8b9814ca0da0c48188c310c34d8006187f0b26163c2bf05820b2a620c30693101d7c3afc7210202⟩,
⟨982,0x1a6c05d02c4050019,2,0x40c8604⟩,
⟨270,0x1a6ece8092c16209004382000f2059,53,0x1098048e54141fb8c81097009e8140028501041950359810e18943a182230e2c1cd8153058f010a056a5c64b8618a6313c17c8c48188c07ac0c1021a8cce30fc1e04abb0d4c30fe0d8c75f087d1c8408082e60f851d803afc007800c1a5a17981b4095b⟩,
⟨1055,0x1b22d37092c16209004382000f2059,52,0x278e449044b9098284c5fcc45009b221821b3c36480452e9a5c30c53044206082cb8c440e43086a507c5418d490c6a352c6a50d271ba817c8c4b0ec231060d8c30693101d7c390810105cc00183e147600ebf1a5a17dc1b4095b31206230c43010e⟩,
⟨1218,0x6eaf591a6ece8892c1e40e106c03241820b1054826012008704001cc0e206902b0150070019,49,0x10181dd64490c090ad221303314bf985462a0a31282a60f6e097032b82568291008a00c818204221a6c1df8aba864a0c98192099488182866620c1b1860d262021f47210f85020000304ad989031186218b8617192f60629869f8e86⟩,
⟨547,0x1a6e12583c016209004382000f2059,46,0xb8d970e0c1e088c34883040c521d402d00417165c130869f8e2c1c6239b07220d6f1d843b00c4183630c1a4c4075f0ebf040417300078100001834b42fb85e60bd60da04ad98903118621808717192e9a6298c4f041f⟩,
⟨270,0xd37092c16209004382000f2059,15,0x1b70a1114230ebc2c78111974d314c627820f810e1d7e17301b4095b⟩,
⟨270,0x69b84960b104382000f2059,18,0x90a0d271ffc28ccc48188c0ba8202c15a010e1d80620c75f087d1d7e34b42fb8368⟩,
⟨547,0xdd56c874d99d012583f81f80f207803601920b00548260120087040015009e04d,15,0x323c47b17921dd43b90b85170c0928336072e8aa3313610d4c3f187f⟩,
⟨547,0x36459d012583a01600a904c024010e08003c8164032008,60,0x1f2e0fdc0e6827b2e325c30c5302232a0a26dc042161f267e313064196372c9656d8af815f219685f705790f6e30d05fb8a0993a228222d8ca0e11300c082a08a1a988c1992624069a8d2e0ba017c8988000c1f0a3b0069685f7199655d85519696198435302f585e60f0210d4c3f187f⟩,
⟨73,0x3647ac8d3767404960d8058024010e0790388180080019,52,0x233e0fdcb25937604f629ccbe817dc039a0204bf817ee2a0a26dc7a994111d8e4e88a199637009257c0af90cb4089835e07430e8a14c038b09880e4204043e147600ebf2d2c0c1021a987e06c65c302a6010a2e326298c4f000c0f0261fc2e60ebe⟩,
⟨73,0x6c8f4dd9d012582c012008703c8164080019,48,0x22e8459832394942912604c0e696b8227a4f44aac946d136a426484e909731645ee4c588f6e214a423885a15f70be217c052c8e6c009218349880ebe1c8408082e6000c1f0a3b0075f8d2d0bee5a586670d4c0bcc5c64c53189e⟩,
⟨73,0xd37674049609004382000f2059,39,0x1fb47108e0f19765e0c1a704800904126c29a0b9800920428ba69719314c62781118304086a1e0460d0ec006c63af843e8ebf1c8408082e6000c0bcc17ac1b4010e1a982a8cc3f187f⟩,
⟨547,0x19d007403841b00c905802a4122087,2,0x9078fdc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨73,0x69bb3a024b04382000f2059,54,0x5690c8f1dd6565056e0b101c583f9c6418e6c2f7048cc80417ef2fdc159c90618b1282242b0bd8141c22602a086cf1435314c6230c4f18900bec1750697020404460124b4b0aa32aec353075f0e42040400307c28ec01d7e34b42fb8ccb0bd617981b4010e⟩,
⟨1055,0xd9169b849608704001e40b2040,58,0x46488830c882298bd80c811894354077298a62be433147758e4321826058adb15b32fe65fc8575138628223d3c6a41433165c3b087210f851d803afc69685e61a4408080871899312c37502fb96eb1a4e3af8c41863f0bd6352832286350be46240c46188600920da03069310⟩,
⟨1100,0xdebeb234dd9d1cbb03c81d00e106d03601920c005802a412008704000c0040008,9,0x9b2214a1b24022974d2e180030c461886⟩,
⟨1218,0xd9169b849609004382000f2059,72,0x19080f7c76383cb1c365224ba38f4f1180385cb5e14670caa26c8a8297f30fb4426484b87ce214a331084710b4314457dcc4a0e321c866298226048d0ea02e6020f8304086a2a0c31a86450cf6352c6a50d272dd637502f918961d84620c1b1860d26203af843e8e42040417307c28ec01d7e34b42fb85e60bd60da0087189331206230c430049⟩,
⟨1370,0x6c8f3a224b0f003c81c20d806803241820ba05802a410e060,6,0x9d00dab2c8662b09881433⟩,
⟨1383,0x6eac38010107083041700b004001e80f2076038813c09a040,13,0xadc16462b4c55f8c8f15503bac77295b62b6a5ea8bd818a6⟩,
⟨1370,0x34dc24b07802e812008704001e40b2040,57,0x4506081260211969427084d886d6873d14e6159ca828ec718943204b1b95f02be41568c418363262000306968d222e186298c4f0e441ade17dc1b40e861c585044bf817d02fdc6100bf90f531c6239b0c48188c310c3b08a198b2e009204382610e4204043e147600ebf⟩,
⟨1370,0x1a6e12583c012008704001e40b2040,23,0x2c8c994956f0ab450447188d6f1cd83b087601310040417dc1b4010e31206230c4304c228662cb80248ebf⟩,
⟨1383,0x3647a9bcdd092c1e40f107003601920b805802a412008703481800ac054,36,0x1760386c5e08df522722eac5d7839b0108320462515f32be232d021a98b10c7a19083218d4b1a9432d46bc0dd50c1a0030c4817652ed66298c4f18162fe43d4c7210f85⟩,
⟨1383,0x6c8f537a6ed1f892c1e40f106c03241700b0054824010e06903001580a8040,8,0x316457dc2b397f01ea6620c7210f85⟩,
⟨1370,0xd37092c12008704001e40b2040,25,0x18b2216857dc6e885670ab450cc5970ec01d7e39081010d2d0bee17982f58368021c621cc4298903118621802484c2⟩,
⟨1100,0xd37092c1e009004382000f2059,33,0x44c06081b9420b8e3111d424bc7360e441d843b001b18ebf1c8408082e60d2d021c6240c46188600925d34c53189e09842e602ea03680ea0156875f1883⟩,
⟨1383,0x1a6e12583c81b409004382000f2059,42,0x55d06b81dca22b0b569469127e62ccc0b06c92d7044f44d91099213a425c852908e183417307c280492e9a6298c4f04c217301d4075f1883282e57dc22605d40ab40da07600ebf1a5a04387210202⟩,
⟨1488,0x92c3c01a0070836c1b00d00600260120060,5,0x11cb1b564e109b11310⟩,
⟨1100,0x69b849609004382000f2059,48,0x15b8260032a86ea0d92123421a867b1a9617c4a7e96e80ace1740c1f17e4216857dc73d844c0c521d402ea0b980ab45d34c53189e09843b08c41860d26203af872102020b983e147600ebf1a5a17dc1b4010e31206230c430049⟩,
⟨1055,0x69b849608704001e40b2040,27,0x5fcc8040d4a1ea635bc65a8dd11fec50cc20f8b2e1c8408087c28ec01d7e34b42fb85e60bd60da0087189031186218024844c⟩,
⟨1218,0xd3767442800c004f027010004101c00c0040019,5,0x68d0cc61a442d01883⟩,
⟨73,0x34dc24b04382000f2059,54,0x7ff9127136e1f6837b86ba1dd63b94b5716ad2c8639b09888a83123424fc261174d314c62782f885f2262660f8be90a9b1a8648048fe878221683f7091a05d41730107c226189031186218024810e1a5a3068c41931010fa390810105cc06d03e147600ebf⟩,
⟨270,0xce8092c1e00b104c02400f206902c00a0032005,9,0xe4331206298c46171907ac17a4abb0ec2⟩,
⟨1055,0xd37092c16207902c0100032005,22,0xb8c80a0314c10d4721877e2aea624040c188c165c621808702b4163c3b08c418ebe10fa3afc10105cc⟩,
⟨64,0xd3767404960b1048021c100079,38,0x1a708a00d321b3c374860f00800c10ba597092e345c0021d97152e2e5c58b89987e021c17a45518d4c30fe0d8c306887d1d7e08082e6095b17301d4075f041f009200301b41883⟩,
⟨270,0x1bd7d37674418009804802000f205802080e0060005,3,0x105c077974d⟩,
⟨64,0x69b84960b1048021c100079,26,0xba5971711be0280a11043b1c86629808700400ea03b08c418ebe1d7e08082e6095b312062303020b98083e01240060368⟩,
⟨1100,0xce8092c28011804c02000b004101c00c0032014,3,0x130029a075d⟩,
⟨64,0x34dc24b058821c100079,26,0x3ad12140c801130ba69719314c390c90b8040312062303020b98083e256c76118831d7c3afc10105cc020000301b40049⟩,
⟨1370,0x6c8b58d9d012588442c00f10700344192098040016004802000a0044010005,11,0x78c10280150e1a02106418c4c2be657c46a61696⟩,
⟨1370,0x1ac6ce8092c1e40e005802a413009004382000f206902c00e0028008,60,0xd6646c032a14b1234200b09f490991756385c6f912a12ce4435452a0a3e283233a46758cb91a023db82ad017831443a046a6169623ba1e0421a987e30fe5c50b8b177d2e2a62785290e5d149e5e7cb8b9713314c5c642f4800c28382a0855197bc2fdc44c0c4618901c843e147601576⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1370,0x1ac6ce8092c1820b0054826012008704001e40d205802000e0028008,31,0x2c3c23293aa1ba4156859317f022606230c480e421f0a3b00abb169623bc1e0421a987e30fe627872e8a4f2f3e5c5cb8998a62e3217a40061433⟩,
⟨1125,0xce8092c1820b0054826012008704001e40d205802000e0028008,54,0x420c25002653105d58e171be428fca5b821a08c411946ea0b262fe65fc0bf70178215c6288b7598940ab43d40a198e421f0a3b00abb11de23ba1e0421a987e30fe5c50b8b177d2e2a2948c4b0d35313c3530b4b0e5d149e5e7cb8b9713314c5c642f4800c⟩,
⟨1370,0x1bd6dd4ed3b643a3e0bc04d81e40f106d03601a00c605d02c015208704001e40d2058,20,0x1dd42304a6b09cf2928385cb5e13ef0fb64264c0909b5282e423889e90a510fa39087c28ec0⟩,
⟨1383,0x6f5b753b21d4de8fb3a024b10285e02c00f105802a413008704001e40d206102c00e0040011,29,0x109927c2385c52a0a3e19d232e4680855a21a832042e984621d80390800615762e822948c4b0d351a985a58b75989e31446250c4818a6⟩,
⟨1125,0xd37674049609004382000f2040,50,0x84e855a211c57dc6e50d2e0ace6288b75989431246240c460b2f1664119472e8a4f313c5df4bcf9741314c0c10b8a97172e265c6421a87810bd247748ef0ec006c63af875f8e4204041730080000c06d001240200d4c2aec5a58c3f187f⟩,
⟨1370,0x6eab6440f007001e40d2060,4,0x1ada39ac6bc8dd8⟩,
⟨1383,0xdd56b1b3a024b0c803c01600a004c024410e08003c81a40c205802680e0040014,17,0x4f518aa33a4103806a149e0a9cbce97152efa5dec2b40ec0001861fc6a61696⟩,
⟨1383,0x6eab58d9d012586401e00b0050026012208704001e40d206102c0134070014,2,0x3bc0567⟩,
⟨1370,0x6eab58d9d012586401e00e0058028013009104382000f206902c0134070014,3,0x159c2ad0a50⟩,
⟨1383,0xdebe9b347d9a212588904421b608083f41e40da068830417e0bc05802a412208704001fc0f205802a8134070014,22,0x8b3899a2dbe45e48141473213048d833189b5136e19d450a04fa14a650640f18ce919d63b0000617a1⟩,
⟨1370,0x1ac6ce8092c1e00c105802a413009104382000f206902c0100070014,50,0x2b40778040a159cbc08eeb314c1568b54959416402c407f396371898601cbe217b82ff248cc919123430f05fc0bf897f22fde5fb83fe941c22602a08c4618901d844c4043e8e4200183e14c3f8d4c2aec2a8cb4b1433241813145280ec0⟩,
⟨1370,0xce8092c1e00c105802a413009104382000f206902c0100070014,22,0x391077831183fb07f50dd40fe65e048560ff7314c5bac721855a241850cc760087d1c8439107610a50⟩,
⟨1370,0xd3767404960f004382000f2040,65,0x134e28e25fbc7cd13cf1fe83b94871852d225644b084c142609f845e84da806a0cc61950625012c09801c8c74b82f0023007ec3ba8a531ba85e84bc0971919d23fdcc5302092dd6390cc48188c165e2cc82ad0d3514a039107610ebe1c8408082e60f851d803afc080000c06d00124020187f1a9855d8b4b0465⟩,
⟨1383,0x67404960f107403041600a904c024410e079,22,0xb3c92ae1ea4574cbf815b31f883c887970fc51fc610b890614331d844c407c295762d2c12fc91a8ec0⟩,
⟨1384,0xda76c8b53797607883b01d00e005e02c015a0a9052028013009104382000f206102d0160070020,12,0x13fe33046250d01085e3f8c7c284bf246a3b00c481896⟩,
⟨1515,0x1b22d3683d01e20e807303941c00da06c03181800bc05b02c015a0a9052028413609804b024410e079,26,0x949165626445728a8192a4276e615c8c0181530266048a6b116a2fce4410a0b90c11d843e1491a8ec02dd66240c461494⟩,
⟨1521,0xda76c8b4dba3ecbb06a01e20e807003681800ba05802a4136098048821c10007902d0160070020,32,0x302644e09df15c8189427fc6608d010bd615a0a4a14712d78427481390972abe4f447fc8ff8224e42c47fa0f85246a624cc4b16eb1b166240c460ec0⟩,
⟨1521,0x6eab4dda6dd1f67404960f1048821c100079,62,0x90895a028e25b387cd13e82d760904ae414b9148044e062512a12ce443544ff8cf3198234048041877302c5f10bf997f12fe45fbcbf705f10eea3fdcc510d8b2dd634d4c4b1894313c3b0898805cc06d03e14007800c00923530abb169630fc61fc91a8ec00ace010072102021d7e3af8c48188c⟩,
⟨1526,0x1b22d3767404960e004382000f2040,66,0x9b38f9a2ffe536c87197ee1ea03b948bd09a1225644b07fc9098284c13f074b8c4a0d6615304da806a14a607ec3318654098004b01780ce902301dd40a30d8b2dd634d4c4b13100b983e14080000c06d00124c3f8d4c2aec5a5891a8ec031206230b8c97a1314c17c45978b320ace010072102021d7e3af82ad0465⟩,
⟨1537,0x6f5f647ac7d1f67404960f107002c0152098048821c10007903481800b0019,52,0x26ce5b004c20f991f3426d49f482412ff2186c95084c02fdc600027d0f780f0442647fc141b1756384c8478e971c3037d4c518a53147c43547410ce919d6087c6e882041a5e3e14007810000183530abb1696246a3b002b38e422e322948bd085cc⟩,
⟨1600,0xd3767404960ff07e83c41c00c9054824410e040,2,0xb7308e3⟩,
⟨1621,0x36a1a6ece8092c3500e004382000f2040,34,0x3200ee51dd63a4c4608a3e139e26d470c07db1ff23fe0893887d0b980da07c28ec000925d14bd098a60be22cbc5990567008039081010ebf1d7c156823285f6⟩,
⟨1563,0x6eaf647ac7d1f67404961a907903c41600a9053024410e08003c81a40c205802a8110040019,51,0x38305a20c4d185e4fa4a3c11380a9638606fa967221aa3b9430d8a53147c07ecb2c84fc09f433a46758e421f0a55d891a98a31d042948bd097ee30165fbcc0b18532fe04020bf996962c6e0930bf90ec0001e153026005cc02000030b8c98a6⟩,
⟨1563,0x3757b23d4de8fb3a024b0d483c81e20b0054829812208704001e40d206102c0110040019,43,0x4598a481352278e4c44a3891701f323e6812090d611181c88667061b0498003c6a618902f021530260010000185c64c518e8214a45e84c5305cc2fde5fc8be817ee1e485fc091a95762d2c3e147601310⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1563,0x1a6ece8092c1e40e004382000f2040,51,0x2af451f016d0288386087189b527de42647d010980c365f10bf917ee0caa628c7410f852aec48d4760172614a45e8403502a70eea18042fb1890311861fc08005cc06d00124b8c98a60be22cbc5990567008039081010ebf1d7c1568232800c⟩,
⟨1526,0xd3767404960e004382000f2040,33,0x1180ca83320295812a136a2c7c30d84c00eea18042fb05cc020000301b4004930f66240c461719314c17c45978b320ace010072102021d7e3af82ad0465⟩,
⟨1125,0x69bb3a024b04382000f2040,49,0x149028e2535884b8eeb224e2850ae61856136a6030bf80a611f883cb858f96c82cd41f8c111920f1fee17d8bd098a60be26240c460b2f1664159c91a855a08ca5a58551957630f64c4075f087d1c8408082e603681f0a3b0075f8040⟩,
⟨1370,0x1a6e12583c01c009004382000f2040,67,0x4d384cd0a80134242604d917f90a565fbcbf706620c243a5c6250f4f1dca19e052981fb2aea13f027d014f19d210d42a6006a041002802600330007604c0316876e1ade0d8cc4018830c1a4c4075f0e421f0a3b00080000c008050cc5970ebf1c8829402e6036800925c64bc097a1314c390c761020231206230c430465⟩,
⟨1521,0x6c8b4dd9d112584601c20b0048021c0f207702c0100040019,33,0x133f2bf056d8860854b15d457fc26001302620173008013862fe6618cbf70af31c8408087c2938c02980030c4194112dd66240c46188628662cb875f8ec0⟩,
⟨1370,0xd37092c1e009004382000f2040,51,0x587cb1b89b7267e57c0af90a072b6c430457515ff0efe17c45298e9330c63b94bf997ee270c2bcc9c6014c0ab45e84b8c9411314c5bac7218a501d84620c9880ebe1c8408082e6036800183e147600049008050cc5970ebf31206230c430465⟩,
⟨897,0x37adb22d4d86a42300f107403801a00c105d02c010007902d01600ac044010006c032005,23,0x39201c094d7296e08b802e84c000763b002e6000f0200626cc4996eb1ba85fb8bf998532fe033a46609890⟩,
⟨897,0x1bd6d916a6c3520f107403801a00c105d02c010007902d01600ac044010006c032005,21,0x15b81dc852dc6720c4a09e803f4b8a03811d800400c4d9893312c5bac6ea17ee2fe633a46609890⟩,
⟨897,0xdbe6c8b4da24b07883a01c00da06082e81600a904c021c10007902d0160040019,43,0x558c62694b72c6e152c6250a5314a813000fd97a12e320e045d7913821aa33a46798cc11a0243042e98d350c1a17307c2810000186258b758dd42fe6618cbf718162fe442b8c511893312062307601433⟩,
⟨897,0xdbe6c8b4db9ba12583c41d00e006082e81600a904c024010e08003c8160080019,39,0x3a4c51f0ee41bfe2c5c709979f1ef05c5cb8c91cc255c04c099c938426c459ccb3383811d844c407c2989b2dd617e82e6000c0edc3750bf318302fe442b8c511893312062307601433⟩,
⟨897,0x6df3645a6dcdd092c1e20e807003041600a904c024010e08003c8160080019,18,0x8e6138c0c9419201c097e62fe442b8c51060d2620624ca0896eb31206230a198ec0⟩,
⟨897,0x1b22d37092c1c009004382000f2040,48,0x296e56e0bf997ee18943b947a78c5509f855d427d0146086a01a869a80a0007604c0b8c98a61d020e042fd076e1ba83a34b75989631063af872102020b983e14760010000180da0024804028662cb875f989031186218232855a⟩,
⟨1521,0xd37092c3520f2070024010e08003c8180080020,59,0x4dd84c209b22360285412096ce29624fa484b10991d2e38605298a3e21aa33a410f82041a5e3b0875f0e4204043e147600ebf001e2cb8c48188c310c11942ad189d2fe65fe4bde17ee0a9813000800d4b2d2810d4050000c2e32620cc518e8214a45e84c53189e070201242e60368⟩,
⟨1526,0x3647ac7118088443a1c807903c41d00da06803041740b0054821c10007903081600aa038,17,0xb442270082c86a8a532cac33a4675800c2f426298c4f0f501f0a3b00a19980b⟩,
⟨1537,0x1b23d6386a422c0f207883a015209004382000f207402c0158070017,31,0x1acc11a11b0142a0904b6714b127d2425884c90d61d2e38605298a3e1d843e14760000f00186274bf997bc2fdc1530c518e8214a45e84c53189e⟩,
⟨1526,0x3647ac70d483c81e20e806d03401820ba05802a413009004382000f206102d0160070017,28,0x276256e0b6313c91dca38147498e101d2a1804b870cba0bec34047b70f851d805fb8bf797f3302c5fc8c518e8214a45e84c53189e⟩,
⟨1521,0x69b84960f207002e812008704001e4080020,51,0x4dd41bc068d0c24343829916370e3057ccaf88cb40bec17c430693101d7c6240c4618860ab45e04c0397f11e9e39081010f851d8050cc597046500803afc260010000ba00ecc3f0d4b2d2810d40500049001817301b41719314c62781c09883⟩,
⟨1521,0x34dc24b07002e812008704001e4080020,44,0x6f018489ba852b024a26c856f0b1f1ba217c421a805d0140130001d98830c1a4c4075f05cc020000301b4004931206230c43055a2e326298c4f0381300e5fc47a78e4204043e147601433165c11940200ebf⟩,
⟨1521,0x1a6e125838017409004382000f2040,65,0x116618c64f1c89c0c281a1c5194a4e96dd2ca658dca5893e9212c435874b8e1814a628f884c0e93314626c84db8ee51d04558c50495b81ba22ba83bf876e0f0417c4c0b18632fe65fc8bf797ee1e9e620c75f0e4204043e14760004028662cb875f989031186218232855a14a45e84c53189e070201242e60368⟩,
⟨897,0xd37092c1c009004382000f2040,15,0x28021a877e2aea17c4b8c98a6313c0e04c418ebe0b980da00060049⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1521,0x1b22d3767444960f107082c012008703c8160080019,51,0x315877204f42d8c5c50b8c81e319d23da40a60cd72bf62c50c59181630163128a6b94d82fe05fc8bf797ee1e963d407a794b428225bacc4b189931063af872102021f0a04000061887310a50cc75f989b31266240c4618862bee3b00ad98b2e⟩,
⟨897,0x69b849609004382000f2040,33,0xa0086a1df8aba8aea1b5861049c3814c2e326298c4f05f12b6657dc6f483810ab4620c9880ebe1c8408082e6036800183e147600ebf009201005970465⟩,
⟨1370,0x1bd7d916b2353624b0d483a01c00c105d02c0152098048821c1000790308160040019,36,0x157a04906608a530a8204a82a59505136e3ffc957133d2ce6599c2c8062d09801c8c761060d262017307c28100001842b0b7598901d8050ccb8c97812f425fb8c1817f2⟩,
⟨1370,0x3757b22d64674737424b07803a01c00c105d02c0152098048821c1000790308160080019,35,0x315464d8208191616687758cb42b2832046250f2416203fb07e4077a0ef61dd83c1055a2fe03d3c306931000183e1485614112dd66240c46188628663b00bc098a6⟩,
⟨1370,0xd37092c1e00e004382000f2040,50,0x4c009b20a56194c74b867814a613e8674806a0410130001d8d470e7819283260648264e4ca42ad17a12e3262986b78e4314a0391076118830c1a4c4075f0e42040417307c28ec01d7e04000060368009201005971890311862182328381⟩,
⟨1526,0x36459d1cdd092c1e20e807003041740b0054826012208704001e40b0038,40,0xe18313c4dd90c9189226dc6408f781ffe3ea09571339266a4cf43bb16732cce60c0c0b181d0b205fccbf917ef2fdc3d3c76113101f0a624c91a98961ba842b0b759890311862187601433⟩,
⟨1563,0x69bb3a224b0d404041e20c1048821c0f2058,12,0x141226c872d8ff91c840808a198ebf31206230c430e7b⟩,
⟨558,0xd9169b84960e004382000f2040,61,0x67809f4194c11705a2098026e85d7898522704a8486a8cf31982340480418162fe65fc830d8d351a8e2c1839e064a0c98192099393290bec50446ea16eb3132620c30693101d7c390810105cc1f0a003c080000c06d001240201433165c3afcc4d989331206230c430465246a15687600381⟩,
⟨1442,0x6c8f3a224b07883a01c00c105d02c0152098048821c0f2058,23,0x282c86489b71ef03ffc957133d2d2459ccb33859030605f10bf997f22fdc3d3c76113101f0a50cc91a8ec0⟩,
⟨558,0x69b84960e004382000f2040,41,0x12ae216860b8b3c966a300c2c74a5a0a0b130a1530260073b264e4ca4ab785a22e326298c4f022e246a156876113101d7c390810105cc1f0a3b00080000c06d001240201433165c119475f8381⟩,
⟨1370,0x69b84960f004382000f2040,41,0x161f136e45f0b1b946b140e3e2c7ce0f9a1b12193099e90ac17aa57fcb758e4314a03b0860d060d262017301b4004928666240c4618861bd23fd87600e4204043afc020120a045c0e045970465⟩,
⟨558,0x34dc24b04382000f2040,23,0x449cbf80fa01626362478c15b30ab4482891a0de9045c0e04a198b2e08ca4c4072102021f0a3b0075f8040⟩,
⟨897,0xd37092c1e00e0048021c100079,72,0x269c4f1c44b97ef1140449c37e90990a62385c62506620c2428f862b8ee51cdc622008b8ce919ba13e827e0934150608200350435021c1c2037e0130098000ec05005e92f425d34b8c8e820bf4629874696eb1ade390c5280e441d84620030693101c8408082e60f851d803afc080000c00920100c499890311818105cc03680ea03af81171883⟩,
⟨1125,0x8302800c0040010407803a01c008002200a,4,0x9000d3836786b9⟩,
⟨1370,0x35379d012583c41d00e005802a413009004382000f205802080e004000a,34,0x84c93e11c2e295051f0abd08ca320423118a21a6a3750c4b1894313c5df4bcf974b314c10d4b8a97172e3261f82f4969615463530c3f8ec000182e60c499890⟩,
⟨1271,0x6c8b58f9ba125846012008003c819c0c205801b8080032005,19,0x5e7c27b8a3e0cf033a43090cc10a5601a821a812b098000ec050060d262004002fd05cc⟩,
⟨1526,0xda76c8b4dd9d112586a017409004382000f2061,32,0x139e5e7cba097172e2613dc56b8e1728d626c884c9097225c449c721020200183e147600ebf00920100c499890311818105cc03680ea03af81171883⟩,
⟨1563,0x23010e87c03901c408003c81e20e806a03401920c505d02c0110087,4,0x1ed2575ca5c94d7⟩,
⟨1621,0xd37674443a1f008083d81e40f1074034018c0c005d02c015209b04b022010e036,16,0x27d05250b7014d628d64d9c8e091bc1342090484c09b2001e0030bfc97ff⟩,
⟨1271,0x6d3b645a6e12584601ec0e005d024010e08003c8154088037,47,0x5d300ee86b9116819e033894b1212a42643090e170a5613dc5418aa2086a13000500ec00c1a4c40080000c31266214bf985f61ba862402ad03810ea0620cc460604173008b802000490b980da072102021d7e3af81b18ce9⟩,
⟨1271,0x6d3b645a6e12583801b40ba048021c100079,80,0x127c5b7811f0e1715063b9051f06c90df8339060e0c4a2f3e5d2c27a00fd2eb85d40bb317172e285c4cb8c84f70caa186c5d791382ce44a8486a8ce919d633cc6608d012182614cc0b180b2fe65fc0bf917ef2fdc17d860d13101f0a3b0000781003136624cc42855a008039081010ebf06c66258b7585d31a6a17e82e6075031060e040248dd4312062303020b98045c0da00060ebe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1271,0x3645a6e12583801b40ba048021c100079,65,0x14d70caa5fb87a80f4f284c26c8b1a052b1d2e3128772861214a607ec27e011719d2336886a96630a9801a821a821f098000ec07797a12e32629874098a209ee174c69a860d26203e1476001000ab40e040200e4204043afc1b198962dd63a342fd0dd4312062303020b98009217301b4000c0ea03af81171883⟩,
⟨1491,0x1b22d3767444960db048021c100079,21,0x4c22e961234b8b843502602a84b4a138426c417300061890311818105cc03680ea03af81171883⟩,
⟨1526,0xd3767444960bb04802000b004101c0080032005,8,0x2e2a0280ba484350db855d449e8b98⟩,
⟨1271,0xd9169b84960e0048021c100079,21,0x4f70ba617d82ad0381311818105cc00401c84080875f83630ea03af8c41822e009200302e60368⟩,
⟨1530,0xd37092c1c009004382000f2060,67,0x46f04d089b2236027788e116c004825fe484b10952fdc4f8489397be2132506c7098e181bea59c886a8a3e3146087c6748e821a5e08106e885d626203e14760000f31202948bd0854c09805c640800d4b2d2810d407798a6313c13dc2ad03810ea0623030200400b980da072102021d7e0d8c5cc022e00923af80061883⟩,
⟨1852,0xd3767472ee1a80a003a01800ba05802a41360880438200082038010006c032017,13,0x6120ce214ac35c89b20fb450988938f4f310621f454186fc⟩,
⟨1886,0x375621d0e407101e40f107683a01a00cc064822010e06102c0154088014,6,0xb630ee51ed213f067598a6⟩,
⟨1886,0x3647a9b11808743e01c80e204001e40f107403801a00c905d02c015208704001c80c205a02c0158088036010006c02e014,17,0x2330e1e5c386250cba199c1d78a5c8e5e1f0a003c00618901cf65e04c53189e⟩,
⟨1621,0xd37674443a1f008083c81e20e806c835c1a00c906002e81600a904d825810e036,4,0xcaa59c886a8f85⟩,
⟨1537,0x34dc24b07903801a009004382000f2036,65,0x5310e0e08d0300970e197433ac52486550ebc34047b7000f31202948bd0806a007615306a596940bf45fb8bf9980b2fde6058bf918532fe01cf021a80ef09805c64080174d314c627827b85f600183e1476013100c1a50984d9055a07021d40c41988c0c082e601170040009217301b40e4204043af81b18ebf⟩,
⟨1621,0x1a9bcdd65dc49616008e03c41c00d106482000c2058020808002e005,9,0x6120a64058438c07162be232d03069310⟩,
⟨1530,0xd37092c1e40e0048021c100079,47,0x3bac37a94d90ce20cb8309052b0c02614cbf8073c2e9a17d87c293100c1a19542fd043501de15680200e4204043afc1b184c02e32173008017812e4c6298c4f04f707021d4075f188c0c082e601b4022e00920030c418ec0⟩,
⟨366,0x69b84960e0048021c100079,54,0x52987070a96151862696371ed63128957016e2dda5ba4b3c966a0bf460c0c0b17f20e7810d426000ef2f425d34b8c98a6313c13dc2fb055a07023b081b1860d2620390810105cc1f0a3b0075f8100001801240201890311818105cc03680ea03af81171883⟩,
⟨270,0x69b84960f0048021c100079,52,0x1c2e5b0851f0f7819d233ac1040e6e0e78352c49a15ff086a04383840130098002802f497a12e9a5c6474118a61d1a5bac7218a501d8418349880e42040417307c28ec01d7e040000600490080624cc48188c0c082e601b407501d7c08b8c41816e⟩,
⟨897,0x358f9d012583a01c20d005802a413009004382000f205802080e004000a,27,0x385c84c8a3e211c2af4c5115ff2dd61194c4a189e2f3e5d2cc5304352e2a5c5cb8c987e0bd25a58551987f1d8000305cc1893⟩,
⟨1125,0x6c8b4dc24b048021c100079,60,0xc8e04948ba06f822ce5ab8b56949429024ef8b5918133024557c9e8913d28d642c47a79099213a425c4d917bb2fe64238852941721683db8aff85d32dd618349880f85312617d81c095f7021c3b000b71890311818105cc00401c84080875f83630ea03af8c41822e009200302e60368⟩,
⟨1271,0x46021d07903a01c20da0680324110087,4,0x2caa57f4afd8f6e⟩,
⟨1354,0x1b23d7b6b1c4961f00e407101e60f1070836016008804382000f20720348160082017,26,0x62b0c4d19902d78704854b0a943b945a40b4f299858dcae610d421a445007610e422bee3b00bd518a6313c59a8b6416e9⟩,
⟨239,0x34dc24b048021c100079,66,0x33a866218943b84a6616ad1dd214dc27d0cd70a945bb427b9853302c61a8c0597f32fe05fc8bf797ee1a6c1cf0b4a0d4b00d410d452904c0007603bcbd0974d2e326298c4f04650bec0e04afb810e02dc1d401b19880310618349880ebe1c8408082e60f851d803afc080000c00920100c48188c0c082e601170368⟩,
⟨270,0xce8092c1e00e005802a413009104382000f206902c0104040019,57,0x14651f34484412097ef2fdc42647fc0e171cdc3b9451f10d51894250427e0ce9043e1c3c38c02081a6a043422616962aec39087c28ec0001e624c7220e822dd63a34528174d2f4218b4bc0860d1ade01a801d854c09805c64c530e431d846240c46060417301730080000c⟩,
⟨366,0x1ac707903c01cc0e403c81c80d2066,3,0x38286f70e54⟩,
⟨366,0x1a9b12583c01b40d005d02c015209804b024410e08003c81a40c205a02c0110070014,37,0x14651f34484412097ef2fdc42647fc016e148831286ad8ee5147c07ec86a84fa09f833a410f82081a6a39087c28ec0001e003072216eb1d1a2940b8c97a1314c390c7611890⟩,
⟨897,0xda769bb4819d112586a02f013604382000f2031,24,0x139e22e84d90e170fb444b87fc112710fa39081010f851d803afc024804031266240c460604173008b81b400ef⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨270,0x69b84960f0070021c100079,63,0x3e8c89990f4255c4a90c1817e62f885fc81c08e6e126023a49c213622ce6599c0b70a830e1004382a6006a0c5a18a4260003b0e465e84bc0974d2e8a5c647410775314c3a34b758d6f1c8629407220ec2310618349880ebe040417307c28ec01d7e0400006004900806240c460604173008b81b400ef⟩,
⟨366,0x1baad916a6c1e80f107403981c00c605802a414809104382000f205802b0154070020,15,0x44e0c0995c8277c31284ff98a22d7662507c292351d8062586ea1890⟩,
⟨1100,0x6c8b4dd9d012586a02300e004382000f2020,58,0x87197c122f84d386250ee50cc626b80fd84fc023004b0c53016e19d23368684966300d4087c01d8ebe0b9804000060049246a61fcc4b0dd41a6a3530b4b0ff81ff204389e8955f1fe855d807796eb312062303020b98045c0da084b8fa0213a449c72102021f0a3b0075f8040⟩,
⟨1100,0x3645a6ece8092c3500e004382000f2020,44,0xa5e148c4578cc10d7233a455e8a3e1c2e6288c4a179f2e965d04c5317182e2e5c4cb8c844c212e3fe47fc11271c8408082e60f851d803afc0248040312603bc0870d4c30f43750c48188c0c082e601170368⟩,
⟨1016,0xdeb6c8b5379a211803c41d00e006d03141600a9050826c12208704001e40b005602a80e0040014,19,0x5aec1fc15c8189427fcc511894314c3068c4d9893097e48d476018961ba862406748baf⟩,
⟨1016,0x1b22d3767404960e004382000f2020,66,0xb6e8c3e27d03c7852015c822f431286ad866303f613e808c03f80c362ebc89c1672254243546748ceb19e6330468090081e48614cc0b17c430165fccbf817f22fde5fb82260d351ba85bacc4b13101d7c390810105cc1f0a3afc080000c00920100c48188c0c082e601170368246a043876000ef30fe3530abb1696⟩,
⟨1100,0x6c8f3a024b07903981c00d005802a413009104382000f2058020808003200a,36,0x1488356c0b0815f065a195029882040e0e33a451f0b481c30384cc5196b81d043b003069890311818105cc0d4c2d2c5c98ba684c02e3204000060a522f426298c4f05cc⟩,
⟨1125,0x1a6ece8092c3500e004382000f2020,48,0x2f88438c8ff11792930198c77286710d741ae49e388af135c05086e8844c1f40425c7fc8ff8224e0d8c75f0e42040417300060f851d7e01240201890311818105cc022e06d048d40870ec001de61fcabb187a2e9a6298c4f03f8⟩,
⟨1100,0xd91e74049623011088743900f207883a01c00b0054828413009104382000f2058020808003200a,35,0x4598a481352278e4c44a3291701f323e68ae615d3048244e084c90d62d84402022613101f0a003c91a8ec02aec5a582a604c02e326298c4f05cc02000030be8180b⟩,
⟨1016,0xd3767404960e004382000f2020,46,0x6269637136e2ce47d401421ba25bb4b74967908983c90c18181630445fccbf817f22fde5fb8232989e07f05a58abb0ec206c64c4075f0e42040400307c28ebf00920100c48188c0c082e601170368246a043876000ef⟩,
⟨366,0x3755b22d4d86a01e20e807002e41600a9048821c10007902c0154070020,9,0x16e19ba3fe084e91271f0a3b009e8955f⟩,
⟨1100,0xd9169b43500f407883a01ca0e006d03601800b005682a414809b04c024410e079,10,0x2f58fe321623fe07fc9027213a449c7c28ec0⟩,
⟨1100,0x1baad9169b43500f107003681800b905802b415209b04c024410e08003c81a40b003e01c00dc04001b,23,0x273cbce97412efa5dec3168cc11a0211300b70e1731445aecc4a18931ba86240c460ff81ff239089e8955f⟩,
⟨1125,0x6eaf645a6e12586a01c00ba04382000f2020,63,0x614890894d62930312850a8ee5314413c86608a5315740e04541806a0c5a1c1c35c06c90c5200ec2d617a12f025d34ba29719314c3b08c41860d26203af82e601000018012491a98962dd63750c48188c0c082e601b409b211582b5ca359097224e3e147600040045c3fe4077810e1c84080875f83f8⟩,
⟨1100,0x3645a6e12586a01c00ba04382000f2020,50,0xbf210b4254834002b40cc12d284e109b10d4a29286288226016e2d7662502328ad727a251ac7a798830c1a4c4075f05cc009248d46ea1890311818105cc022e06d042c47fc1097224e3e14760004013643fe4077810e1c84080875f83f8⟩,
⟨366,0x1b22d37092c3500e004382000f2020,36,0x198204ac0b70e5b2e2a6298ba4974d1a8e1b703250648127a11304d90ff9310618349880ebf1c8408082e6000c00920100c48188c0c082e60117036801de39ec08703f8⟩,
⟨1100,0x1b4ed916a6c45a21d0e603c41d00e006d03641740b0054828413609104382000f205802b0154070020,27,0x4c68621931128ca3e647cd161904823c7852012a121aa3128b2d89ff19d63e14007800c246a3b00c4b0dd431205f40c0c17c4⟩,
⟨1125,0x69b84961a907e83a01ce0d90680324152096048821c03c01c,17,0x12110ca05730ae982412270426486b16c21f0a003c00617ee30165fbcc0b17f2⟩,
⟨1354,0x6f5b69db21d37092c35217e07903c41b20c905802a412c09104382000f807a034817803c01c,16,0x1dd43578a6b0e1b1c385b1870b96b208ca3b90721189b246a5fb8c2997f0⟩,
⟨1100,0x6d3b645a6e12583801b40ba04382000f2020,53,0x17810a941530260063c2e2a5e94bd5977d2ef85dec31686250c8a190c33d8cc10898183472102020b980400006004931265bac6ea189031185fb8bf9181d2fde3c90bf800401f0a4c4068090c10c082e601170368246a043807797f302dc3afc7600ebe⟩,
⟨1100,0x3645a6e12583801b40ba04382000f2020,59,0x519446692110b08312877290d503f613f0674821f198234d4541854c00d418b431484c000765e04ba69719314c3a04c51044c1a024304c41860d26203af843e85cc1f0a3afc080000c009248d40870ec001de0fe0c4b16eb1d1a3750c48188c0c082e6011703682fdc5fbcbf9816e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1354,0x12588743b01c80d006401e40f1070036c1800b004c024410e079,9,0xfef25484ab89c213622ce6599c7610ec0⟩,
⟨366,0xd9169b84960e004382000f2020,55,0x152c6268a5301fa1300b1b8ce92f3a5c547f60cc12e925d209520d470db84cac3250648127a340422610c10a9460c0c0b17e62f885fccbf917ee02dc3750b7598830c1a4c4075f0ebf0b980400006004900806240c460604173008b81b41235021c3b0007783f8⟩,
⟨1100,0x3647a6ece8892c3500f104382000f2020,55,0x5730c06117c2cd45050c2990e22d705358b730e13293027786fa8ee5139e1ae856b88b428d62a0c49f86c913643e8084b8ff91ff0449c60d0e4204043e1475f8040246a3b0007798852e8a18a4ba68b981d7c08b898818830c1a2948bd098a6313c01242e60368⟩,
⟨1370,0x6c8f4819d110e87203880f207883a01b40c005802a412c09104382000f205802a8104070020,22,0x37215cc1c26161089c0df521aa28f8b2a8ce919d621f47c292351d806220c518e8214a45e84c53189e⟩,
⟨1384,0xd91e9033a222110e83c81e20cd06002c0152096048821c10007902c0104070020,14,0x86b058411181b9043e8f851d806220c518e8214a45e84c53189e⟩,
⟨1491,0x6a6c49616008e03801b40cc04c02000e405a02c01580a804101d008002e005,11,0x183c299015f0e1e3128b8e0cbb040833383069890⟩,
⟨1125,0x34dda4012583c81c00da04382000f2020,65,0xd5e1c36387070c0eeb08ca5364772863c0c4a1914321867b0ba615a02ad0d01314640207410ebf1c840808020188c0c0848d476000ef2e4c5e04bd517b00c525d345cc0ebe045c4c40c41860d14a45e842a604c02e326298c4f05cc0200003002483682fdc5fccc0597ef302c5fc8c2997f0089805b81fc010e⟩,
⟨1125,0x1a6e12583801b40ba04382000f2020,64,0x203254149908c4d2622318c8c010e32b983e8c86911402c6e4ab87d414fd2dd25ba0b6416792cd4119487d8ec21c8408087c28ebf008048d476000ef0a981300b8c85cc0200003002483682ff25f40bf7180b2fde5f10c0b18302fe411301fc010e150618a4ba698a6313c05b85cc0ebe045c4c40c41860d⟩,
⟨1370,0x92c3520f1070036c1800b004c024410e079,8,0xa945a48bf717c42fcc6058c1817f2⟩,
⟨366,0x69b84960e004382000f2020,18,0x36e093d08ca1568226174d314c62780b703f81d7c17301b40040173008b8077810e⟩,
⟨270,0x34dc24b070021c100079,45,0xad728d6273c4d910972f425d1470c0ff9224e628cc53141b2fe03a08c4f0f241af037446ea075a0eba1d703ba878202dc48d4087188326203af872102021f0a3b0075f804900806240c460604173008b81b400ef⟩,
⟨366,0xd37092c3500f004382000f2020,41,0xe6e0702246836489b22130449c7210f851d043a34ba297a1150618a475f174d314c390c7611310310618343840ff72dd629402e60202312062303020b9806d003bc020010e1d803afc024822e⟩,
⟨897,0x6eaf4819d111088743900f2074039c1a80d006002a412c09104381e4082020,16,0x24223b9444b86ba113416107b490d62d8421f47c28ec02e9a6298c44180b⟩,
⟨366,0x69b84960f004382000f2020,64,0xa8c3ffc3838a61147c387070b83811cdc2468261133d26c4599c7eb8d8d302c5f10bf997f22fde5fb80b70a830a9818a42600708310618349880ebe1c84040000618931bd248d0c4c8ff701de01000870ec01d7e3a08b758e8d14a0173002497192e9a5e84c530e431d840808c48188c0c082e601170368⟩,
⟨366,0x34dc24b078021c100079,23,0x57fc7ee075c0f0405b85280ec031063af875f8e42040417300248040312062303020b98045c0da0077810e⟩,
⟨1016,0xd9166e84960f107403941c20db06c034018c0b905802b415209804401e40b004101b8080032005,37,0x15502d219d4338868d0c2233b0663052b0256130037c0c4a2d5a5358a44913c282e3b0030685cc0200624cc48188c0c082e60c4c98962cce3528b39938426744ce49881494⟩,
⟨1016,0x3755b22d37092c3500ba04382000f2020,52,0x12de1ae04af174c2e825e80bcd8a6107f0387070b98a22d766250c418ebe0b9800300249893246862647fc109d1364362c6f493101e9e22b056b946b212e449c7c28ff902dc39081010ff72dd66240c460604173008b81b400ef008004387600ebf⟩,
⟨1016,0x1b22d37092c3500ba04382000f2020,41,0x6110ce214ac35c04c02e9a5c64c5303f8115851ac6c598830c1a4c402e60100001801246f49097224e3e144d90ff902dc39081010ff72dd66240c460604173008b81b400ef008004387600ebf⟩,
⟨1125,0x6c8b58e0f107083681920a904d824410e060,2,0x6c515ff⟩,
⟨1384,0x24b0d483c81e20e8070836c1b00c905802a4122087,27,0x4288a3f94d52d5c43f8aeb964321b63de08690f852468599c9b1064c0c1a4c40c2617ee2f705fbcbe21840302c5fc8c2997f0⟩,
⟨1491,0x1a40ce886a42800f207883a01ce0e106c83241800ba05802a41220870400104070020,16,0x22f83e3444b93a7114052e837f1006213248d0c4297ee2fe66220be217f2⟩,
⟨1515,0x7e83c41d00e5070836c1a00b0,2,0xa6816ad⟩,
⟨1526,0x369dac8d4d88743980f207883a01cc0e106e036c1a00ca05802000f205802a80e0028005,16,0x18ac3b9027a01e30bd65e70bd08a3e1892385cb590ec03136624cc480ce9⟩,
⟨1526,0x1b4ed646a6f4819d10d483c81e20e106e036c1b20ca06002e81600a9048821c10007903481600aa04101d00e0040014,31,0x13985030aba2f3a5ab877207a42e925d20ba694ba299838102e990062d8417d8721000c3136624cc4812341d805fb8bf9981d2fde614cbf80ce9⟩,
⟨1016,0x6c8b4dc24b04382000f2020,56,0x1dca31582f58c4909f45ac803505d300765d34b8c98a61d0262882fb0cd70ad06074bf797ee15060fe055093390c984cd42328ff71d1a5bacc4b1899310618349880ebe1d7e390810105cc020000300248040312062303020b98045c0da06f49234021c3b00077816e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1334,0x1babd63e7404960f107403841600a904c024410e08003c816008804101c008002e014,26,0x7728536299813e8c2b15cc3018335c7e20f2e2d9059a87920223241e3fdcb4b157630f64c407c28b9824683b00ba698a6⟩,
⟨1384,0x3520e106d03401740b004d8244110087,5,0x11f81e485fc0be817ee⟩,
⟨897,0x69b84960ba04382000f2020,51,0x2d202f58e132d700e04b4916670ad02a0c7c292341d8018a4ba693103106183452917a10a985fb8bf798162fe4113029b006a00761300b8c98a6313c04380779890311818105cc022e00800124080000c0b980da072102021d7e3af81fc016e⟩,
⟨73,0x34dc24b04382000f2020,30,0x36e093d070214d803504c000765d34b8c98a6313c0fe075f0ebf1c8408082e60100001801240201890311818105cc022e06d003bc087016e⟩,
⟨64,0x1a6e125821c100079,40,0x85e5240ae6146b2d904f4484b96571e9e449c858980c2bfa57ec2b40f241f883f8c2da075a0eba1d703c1004902dc48d008704bf01de08b80200f851d80620c9880ebe1d7e39081010368⟩,
⟨73,0x69b84960f004001e4040011,62,0x4608ad311063bac4510ee52b6c26dc55b1386274229cc40c1433097032b465705aa0dca3a1822084931c5839b02f805f21a4234884ef830406c64c4043e8ebf0b980da07878f0c30103c44be98f102aea352c551188330fe61f8c3e8f132e185c64ba697b0314c390c76102023120623078a8040⟩,
⟨73,0x34dc24b07802000f2020,60,0xce21848092052b0a800000260025d14a614046748cc10b5817c87360934136416a88968afd2428452421a00491d800d8cc40060d26203afc72105cc1e245fc8c040f112fa63c40aba987f30fc180069b0d4b30fa3c4c786188306d05c64ba697a1314c390c76102023120623078a8040⟩,
⟨73,0x1a6e12583c0100079,25,0x5d21ade1e002da076400923af810103681e223c3c78a0f0c31065f4c78815753120623078a987f30fc61f47898040⟩,
⟨239,0x358e24b08c84041e20e006082000c205801c0080032011,15,0x16bc25909b71dd43b904dd15b92b70626cc49977d2e2a6278c531719⟩,
⟨270,0x1b22cdd092c2c010007883a01c00d006482e01520860400160040011,24,0x19021c30a5184ac1e1031287818f0929b0535cc2a8f111e0a6258b758d2e1a9661f47898f0c31246240c460f15⟩,
⟨366,0x3645a9b0b003c41c00d106482000b0020,8,0xe18320462515f32be232d0c481896⟩,
⟨239,0xcdd092c2320f107403801920c1054821810005801c0080032011,18,0x8700ef286634b86a5987d1e263c30c49189002dc6278c5317192efa5c54c460f15⟩,
⟨239,0x69b84960e004001e4040011,28,0x91a1b9459700ef2e965c5c4ef85f01d803afc72102020b98352c55118833120623078a987f30fc61f4789804000920c101b40363⟩,
⟨270,0xd3768fc4481c00cd03c41c20da05802a4136040,4,0x2b6629cca198b2f⟩,
⟨239,0x34dc24b04001e4040011,38,0x2f909df313c5c54c5317492e9a1b942468b98021c03bc1820363262017301b40f0f1e283c30c040f112fa63c406a58aa23120623078a987f30fc61f47898f050092010075f9883⟩,
⟨558,0x6c8b4dc24b08c02000f206102c0110040014,51,0x5c940ee837419d219e0660861200ba14bc2958000098009741b1860d2620352c57e97d31e2060207861575136444b4b75989031183c548a4843401de62007600f050092620c75f8e4204045fc87888f1230fe61f84ef987d1e2601002e60368⟩,
⟨897,0x66eb2ee24b0a0020008203801b8080032015,8,0xd44184837e85000a0e18349880b98⟩,
⟨558,0x3645a6e12584601000790308160040014,11,0x1a8000022e04ba0d8c4ef987d1e2601002e60368⟩,
⟨1016,0x66eb2ee24b04001e40b004101b8080032015,7,0x5d304fa83810a0214282e60d4b⟩,
⟨1100,0x33fd9d111603c419a0bc058029006200d,5,0x11692920225c1d903bd⟩,
⟨1315,0x6d3b64221809b02d8100079030815c06e019,3,0x148c29785cc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<98 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a0090011c02300450088010c0210041 else 0x184030406000bf017c02f405e00bb017402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0230045808a011202200438086010a02100418082)) else (if page<4 then 0x2060408080810001fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c3 else (if page<5 then 0x28405040a0013f027c04f409e013b027404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a011302242cfc0888110021e62b8086810c021604280848108020e04180828104 else 0x30206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b785ff02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a3841f028c05140a20143))) else (if page<9 then (if page<7 then 0x38006fc0df01bd037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad315006b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18182 else (if page<8 then 0x40007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1 else 0x4840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045a08b0115822a045208a01138226044a089011102210440087c10f021d0438086c10d02190430085c10b02150bd20850109821204220840107820e041a0830105820a041208201038206040a08101018201)) else (if page<10 then 0x5040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c09141220243 else (if page<11 then 0x5840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415982b213be0ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a141420283 else 0x6040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c3)))) else (if page<18 then (if page<15 then (if page<13 then 0x6840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c141820303 else (if page<14 then 0x7080e0c1c1038006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a20343 else 0x7860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da844c07680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c30385)) else (if page<16 then 0x80a10102018402080210001ff83fe07fa0ff01fd83fa07f20fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c4 else (if page<17 then 0x88c11142220443088411042200659087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083c107420e041b0834106420c0417082c105420a041308241040207840e081a1030205840a081210202038406 else 0x90e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c08d611a8234846801de119c233046408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844b089411242240447))) else (if page<21 then (if page<19 then 0x992132026384c60988130c26084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488 else (if page<20 then 0xa0c141428205030a0414041fc03810a0013fc27f04fd09f813ec27d04f909f013d827a84f409e613c804684f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d9045c136026b84d609aa135026984d209a2134026784ce099a133026584ca else 0xa9215202a385460a8a15102a185420a8214fc29f053d0a7814ec29d05390a7014dc29a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a1414242840507)) else (if page<22 then 0xb1616282c485881404161c2c305850b0616081b405810b0015b02bf857e0afa15f02bd857a0af215e02bb85760aea15d02b985720ae215c05ac856f0adc3f242b684110ad615a82b485660aca15902b185620ac215802af855e0aba15702ac85580aae15582aa85540aa615482a8854f0a9c15342a6054b else (if page<23 then 0xb94172429185c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc83d60b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d504c20b5216a02d385a60b4a16902d185a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b1e16382c6858c else 0xc26184830886100c1e1838306860c0c16182830486080c0e181830286040c0618082ff05fd0bf817ec2fc85f80bee17d42fa05f30be017bc2f705ed0bd817a82f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d2168a17c42e885cf0b9c17342e605cb))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xcac195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c8218fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186830c86180c2e185830a8614 else (if page<26 then 0xd2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c0657 else 0xdae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c8698)) else (if page<28 then 0xe321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc61b8837086e00dbe1b7836e86dc0db61b6836c86d8 else (if page<29 then 0xeb21d603ab87560eaa1d503a987520ea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e4805b839187220e421c8038f871e0e3a1c7038d871a else 0xf381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0eba1d703ad875a))) else (if page<33 then (if page<31 then 0xfb61f682c207d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d else (if page<32 then 0x103a207040d881a1032206040b8816102a2050409881210222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f907f10fe01fbc3f707ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc else 0x10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e)) else (if page<34 then 0x113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e else (if page<35 then 0x11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f else 0x12442484490091f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608eb11d0239c47308e511c8238847088e0)))) else (if page<42 then (if page<39 then (if page<37 then 0x12c8258c4b1096112c0257c4ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f449e093b127424e449c0937126c24d449a0933126424c4498092f125c24b4496092b125424a44940927124c24944920923 else (if page<38 then 0x134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe51e04bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b30965 else 0x13ca27904f189e213c227804ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a027384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4)) else (if page<40 then 0x144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a041406280450009fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e6 else (if page<41 then 0x14fa29f053d8a7a14f229e053b8a7614ea29d05390a7114de29b85368a6c14d629a45338a6614ca29905310a5f14bc297452e0a5b14b4296052b088c14aa294c5290a50149c29345240a47148c29145218a3e147a28f051d8a3a147228e051b8a36146a28c45180a2f0ab628b85168a2c145628a85148a28 else 0x157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e))) else (if page<45 then (if page<43 then 0x15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed0c8013145760aeb15d42ba45740ae715cc2b945720a4215c4292c5708ae015be2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf else (if page<44 then 0x16742ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2116402c7c58f18b2163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838a73160c04385828b0416062c085808b0015fe2bf857e82b4 else 0x170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b10b6116c02d7c5ae8b5c16b62d685ac0b5516a82d4c5a90b51169e2d385a60b4b16922d205a38b4616862d085a08b40167c2cf459e0b3b)) else (if page<47 then (if page<46 then 0x178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86 else 0x180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6) else (if page<48 then 0x1888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186829106198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06 else 0x1908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c45)))))) else (if page<73 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then 0x198a330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c85 else (if page<51 then 0x1a1434246840d071a0c34146820d031a04340467f8cfe19f833ec67d0cf919f033dc67b0cf419e633c86788cf019de33b86768ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6 else 0x1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878a4c0b4434346860d0b)) else (if page<53 then 0x1b1e36386c68d8c1b1611946c48d881b0e36186c28d841b0436045190d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b60d6b1acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b else (if page<54 then 0x1ba0373c6e70dcd1b9837286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36746ce0d9b1b3436642e80d981b2e36586ca8d941b2636486c88d90 else 0x1c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd1))) else (if page<58 then (if page<56 then 0x1ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7188e301c5e38b87168e2c1c5638a87148e281c4e08087130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e11 else (if page<57 then 0x1d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e51 else 0x1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe0ab415282b38ebc1d763ae802480401d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e951d283a4c7490e91)) else (if page<59 then 0x1e1c3c347860f0b1e143c247840f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece else (if page<60 then 0x1e9c3d347a60f4b1e943d247a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc05200f2f1e5c3cb47960f2b1e543ca47940f271e4c3c942b40f241e463c887908f201e3e3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f else 0x1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc27b8f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f620c363d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f)))) else (if page<67 then (if page<64 then (if page<62 then 0x1f983f2c7e50fc81f8e3f187e28a511f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d else (if page<63 then 0x2018402c80510092010401c80310052008400c801100120003ff87fe8ffc1ff63fe87fc8ff81fee088c7fb0a341fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd else 0x2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d)) else (if page<65 then 0x2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d else (if page<66 then 0x2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab149262c42a810aa215242a0c5610a7214c429485210a32142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847108d else 0x221244208839106220a441088191022202440087f90fe0b2043f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb))) else (if page<70 then (if page<68 then 0x229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a else (if page<69 then 0x231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a else 0x239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a)) else (if page<71 then 0x241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca else (if page<72 then 0x249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121a2432486090b9216242a4850909921224224840907920e241a4830905920a else 0x25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a125324a44944928124f249c4934926124b))))) else (if page<85 then (if page<79 then (if page<76 then (if page<74 then 0x25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b else (if page<75 then 0x26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb else 0x26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b)) else (if page<77 then 0x27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b else (if page<78 then 0x27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c else 0x281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd))) else (if page<82 then (if page<80 then 0x289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090571942328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141228225040a07940e else (if page<81 then 0x291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e else 0x299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f)) else (if page<83 then 0x2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a017aca678a63 else (if page<84 then 0x2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d else 0x2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d)))) else (if page<91 then (if page<88 then (if page<86 then 0x2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d else (if page<87 then 0x2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd else 0x2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d)) else (if page<89 then 0x2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d else (if page<90 then 0x2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d else 0x2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd))) else (if page<94 then (if page<92 then 0x2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e else (if page<93 then 0x2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e else 0x2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e)) else (if page<96 then (if page<95 then 0x301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce else 0x309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e) else (if page<97 then 0x311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e else 0x18a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 25, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6233) : wantedMask i=outRhs i := by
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
  · by_cases hh73 : i<4672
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
    · by_cases hh85 : i<5440
      · by_cases hh79 : i<5056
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
        · by_cases hh82 : i<5248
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
      · by_cases hh91 : i<5824
        · by_cases hh88 : i<5632
          · by_cases hh86 : i<5504
            · have h := outPg5440 ⟨i-5440,by omega⟩
              rw [show 5440+(i-5440)=i by omega] at h
              exact h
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
            · by_cases hh90 : i<5760
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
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
          · by_cases hh96 : i<6144
            · by_cases hh95 : i<6080
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6311, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank72284) j)) : ∀ i<6233, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
