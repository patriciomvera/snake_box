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
    let pair : Nat × Nat := if page<98 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x19d0c40030d03150702028d432eac02eb064238080f111f0b0335aa1110210e100603019c31e128561107020f08210a0401c0201807040302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040432de0266670205030708080a0401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c0309050137a401020402040300,560) else (if page<2 then (0x2f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482020601b433fb01b629120e150808021b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e070331b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503378a042503041404081d071503050800,538) else (0x2f8502bb01c106190504019c2f8503a340180f111008036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c01602080709090331fe6068280f091b130a08080f0c02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b0403019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c044557290708022d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b03030402ae0201e01a020109030c090102e9019d2eea03e80b2401020f020408041b0e0301c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c0408050400,512))) else (if page<4 then (0x3001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090233a01c046421034107025b31be0395130902010839090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080a02623707071a1a02040121020f0c010201f72f8502b320600187070201b732f4503661050231936818405705022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050334e24f01190f083007022f8502b301804020270602018901b532ee020a1238280719290b0301b532eb0f01111f192f190821260c023192743b1819050303db31ff0c0401ac111f070236e605300f040336eb2b11031c050233fb300801c7040301af0848030333d60820018804045a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f11050301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030401c03008030401c1300707040336f22d0b041805022d02a5318601830434200704018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a170f0c050b00,591) else (if page<5 then (0x2f8502d80192200a1e06022d35b009071808111708022d33fb01b7030533fb420273040533f930018601300504182018030330a302f043082810200f080301c00120030410570a4f270a0e07032d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005025b028d2eef02b33d4b175908032d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080336de24190a12050302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418060802028f31a257202818091723050a0204872f8503ea0c38050336f60c14240403028e34e80722180304070231a2572028213a0203080237820c2c0202140601319e5b200907300643080202a5328804082f2029070201870101b3019d2f861b0c075d01cf70081809182810022f9002f8041f14240f1a080231865b2011353b060331884f350704311b2108090232d20181034308200d020303130b0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024010050300,585) else (0x48631d97b0507370208080302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136da28020603a024020636fa08190406050336d7030413020a02170a050e1f0c0101b530a302da402117213808022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a0231e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f0503328a260e0c17110709080230b724740c1c251a0a0708081b0c0133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d43209140403038c0441060e07060236da250335040303ad0403082d0503601f0908030c21070301c708111c04033191247428251a0a070808030b0201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c030403953804061203031508012eef02b33720201117213f090201e0130c032d050232fd28580f2005032008781f040301b7180828040232c637404928050330a3039a38211805032e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e121e14050600,585)))) else (if page<9 then (if page<7 then (0x2e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c06010807045b2d33ca401107070109380a0201f730cf0180103137060230a402cd01840108091820080235a3010607040635a307020501091b1d08022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f32070030335a3070701091308150809024331d9021c1f061a0a080301b401b733b50f2f070a270505072b0c0101805b150c030917070201b333c50f110f38042c080336e6240c14040236da301d0328050101b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f050201c11e020401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f1017930050301da071f0304030702021b050401d6030710080719070332c7600187030432fd2858030601e430e002e64048090827080433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050403860d010219060711080724050c00,615) else (if page<8 then (0x33af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336da0421030436e3130903084806015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060236da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e3080403040333d9770d060121060203a4180403113f060133d23037030331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a01019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114020330b0131b87a060859050201f92f8503b337040303db31d45b09082f2a07020230fc01d3780e010908130c09081020071f100401892c5b32cf01f8030418070904339f1c144c0719060221090235a30304111b16060233ce06084f0403019e3190245b190708193f090333ce010631b87a0640170a060231b86f0b0e1f3109070235aa110c04031d0132050900,573) else (0x2da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b7390203082058680808060107120f0b0201c0300807040230030606040201c0380601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c070201e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070131b80180081721050232f326020c67050332d470103709050231d901ef02070601090810031d5602530e0102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050202ba33bd145324050234a21030480216060436da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090136da15031848050600,560))) else (if page<10 then (0x5b32dd4f0a1109041226310a0501c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201e330fd02ea6711103f070331a2183f0a072a2e170a1e0a033001a70907180821070401c0011f18040401c0211707040301c01722030401c0201801060f0208080002a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df20100806010181060800,490) else (if page<11 then (0x318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f1117060201895b30fc02cd041a60031c090f290c0333d0180801a1040401f72eac02b301c02018060332f004aa0d070907060201c01724030301e0011701020411070101b22c040e050e060201c0201807040301e0180304030e060131bc03ee11030701ee0280070a2c040f070432f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060130a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f0101c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f2808210f0504080800,638) else (0x61480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c030040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b0333ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c001300e0403634f29070509060301a70e231104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f104118080800,522))))) else (if page<18 then (if page<15 then (if page<13 then (0x36ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f00807030213060235901d04387f070218080302eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408474006012d31f11302b4110f121806080a5e0c03400103041c0240203e06032d32db01df1108074101150e3b021e0d0101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960080800,477) else (if page<14 then (0x348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b1507022ed801ac01825e031b0109050307670c03048931e1045c41050304872d31b604702d06032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401d101f93f0a0710060404182504060e0403080301e11b010204033501f901e0030702fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b020032dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e78040201f90109019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e0502039b37090804020187339f3801a70811071f0a0900,477) else (0x1c020020501c31d1e030432ce01c01d150c0109070201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0136e60c2414210501048632a93702200e07121c090101b401b5019d32df01022e07131b0a0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d01060398300c030918060130e60180400719100602542b030608030904140c0a00,448))) else (if page<16 then (0x2eef02ea4003032eef038a200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002021e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070133a16a060e060502018060100e01053c0701018060100e0109060202b770040a0103060702018060100f04040180700e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b0e0700,433) else (if page<17 then (0x2f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18060806012d02bc2f8a132d280401c40e010908260a070e03110707180702380503071b0101bd12111f040332ac22019e251a0a07100109050b0101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d901091f05052f8502d90a18071917070330a302cb0e0130181007032f8502d901210719100712090230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b05011b0f0869062a060104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c0350a09040201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c060131e110019908100500,570) else (0x1f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b0303040418030101e331d001af10310e0109191f08170c0136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030130a303cb0759040201b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e090b0332bd61020c09085a061f0504380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f090202ff2d2eac02cf0c10601f07201a0b0230a1028b01c03f070218070202e932ee3f03020401071713063f0a170e026e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172808110800,529)))) else (if page<21 then (if page<19 then (0x28e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201ef382801980721171110070a024028170505180605080101be1d021c010207070201c02018070302140700018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b0130fe02ca10304818074908011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f301b820081949060231f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235ad01850809191f1f110800,494) else (if page<20 then (0x2401011e0101100101380802013288018302023c0102432eac03cb0721170a0704432eac028b01c03f090117070902040415030001872d0187019e2d5b2fce01af490722730c01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a40106039c01060399010603950106039018040311050236e3130903080930070101b5019d2f8502cb0f39080711070a0e1809200f023585064d2d3c0424070136ee042a030123060136e4010534d4010503a10105039637020432fc7d0334040407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206022d2e32b141028d0a79030e360a030390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a0905070202e9019d2eea03f33307020f0203100b0101b430a302b3019807180938080232ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f08020711070903110c1b080202a4601f06031c1c070301bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c030306140700,520) else (0x80102024002011030020104a82802012d32867501c03106080e1407071130210e014331d9066104024040020238082003010180010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030102e94330fb3c47100c050314210b0201ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a201060397010603920106038f180601113006014331c7018040380606070201804d022f0404018040380601051c07014201b60711012906010e130a010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc1d030417050336fc010701be1d030912050301bd12110f0f0109070101c0201e030403aa1d030912010504080134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c027204016001010801020440020128150200,428))) else (if page<22 then (0x2ed702f4407f04013394170a0e1805022eef038a2010040230a3038a1019040330a3039a08110705022f8501b301c0170922057908012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030130a303cb0761040101b52eef02f2106905022eef6b01e001021c09083008380b025b028d2eef02e30e111907180a27480c0102ea20204604022eef03b30203039023020303ad02043d04022ef002ae1c460307100404070901260d03028f31c80109080817181012111506430e015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e01807030301f8050211040201e01f020501f807020512060103020c300701019d2f86276401c30b0128120e11580c0233cd1051030202d32f8502d91a2f09190703019d2f8602da09073107111001470b0232a73831030230a302db771908182807012eef03b3020302f0435d230401019d2f86028b01a808103f09200901019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0130a303a317086110060130fa01a20204183f0a0710090203f12ef002ca3f040607100807090149020103060e040814015b32ef0d010908220e0711080907071806132912025b5b2d2d30a402ca010d12220e071108090707110d2a110107170131e120018503023288010431db047c030231df40037a02040601329f035d200402329f010631dc037a020103180700019d5a30f83e0227018107010180010103f060170300,635) else (if page<23 then (0x348818103060050334ab08701f2a05022d328901e201803607180a20090201a0070a0720050331b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040201872d31bc03a6483818070202e902a531b108282e11070210010230a402db01c0030335bc03072a040330fe03d241080710060133b20901890f040132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703019d3191018022021c3f09080903107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b3502070131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c04022eef039023030230a3018b01c03f0908100808022eef01052eac03ad02040180180600,540) else (0x2b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18050201c007160a1701051a080033ac01a702010180010130ff02d208106067060101fb0411074805010232cf01f807110e06025a33d77908100741070134af13018703022f33f10273040332f94d450303180802020233cf019e030334d8010432d4516e030333e7671f030335bf010434e8010433cf0197020433a567070140050108023e030101f80711030301ff030e13040220010308043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a0402590e20182805012f6e2f861f08018a01b907202918390c0201b4019d2f8602da174a09060818071a0c0201b4019d2f8602da103120090e2118270c012ef003a33737210501329118020333ae0612030333b80e6f03024001020820190300,448)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x31b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f030608330702600103201e02023c01031c0402027c01033c01031c02021b0400,441) else (if page<26 then (0x34ab02130d04010180403f090b040a0701328c084f030320200203010180601f0909062907022d5b31bd7601ff21101030071011170a170f02019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f0301039023084f20031e07000180010135af7c0606084f060134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c71820111306011010020101cf102003150c06012020040301018061021c03063807022d2d01cb309372026c100f09012c1a0a1703100104ac01020180601f060b310602338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d0601308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f0915060103980105038d3c0311101c0600,504) else (0x18a34a5040187040635b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c57382006042e01b633c90c7207110f180a0a0335aa08380180040534a30608783705060434a30e77111215030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a0e07022c5c2d31d7018a483840201f050c102007202907091301308501f601f1182711070504200a000180010135d81e384704031e0240030102043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff02160626050301061e1d030418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d0602400103021002020808101f0400,529))) else (if page<28 then (0x3d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b080101b543319742021c300708020180601f0a08062907010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f050202eb308502e73f1107101101073f090c02432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f07021808012d35ab021c600718090803160b0234eb3f080801b0050334881b023c7f0503018041023c04035b5a5b32ef0c0109081f1137180702170a1002018040013e050517070135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050235af3c473804032d31bc03a7470805042d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b3f070435af3c4f300404338a02b0042c02085620080402a532860408400f09070334b8757c3f03060810200900,643) else (if page<29 then (0x32b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c03032eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b1261909080503019d309101c046030770070233862d0b0721481f07010180021e0301018001034004020202021c0301018a01020180010340100202020e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070130a402ca1f204859060132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f4011072008025a025930a402ca201f190f120707110f0e025b5c30fd1a02b0020c121f053c0b065b5c30fd02ca0e121f03020c0710120d075c30fd02ca0e121f28080a0707110d0d035c2d01b530a201d2780f111f190f12070711070602391301018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f090137090102bd30a202ca200817190f080a0707180605023411010180601f03020c060201eb01e01f060b30200700,553) else (0x4042503002d3298029c2020390c240802028e31d901f00f21203c0c02220a0236da0c09030434e04d0190030536e3010603a40106039d0106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060202cd3e050330050401b70a260a0e050231c2027701051c1d11080334ec3707073b050401af12020501b70a300707050234c90f053408010605080102e9019d2eea048e041407020f02030b0101c0300807030224070001c03f0307040302ca430607018f05010180010132b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01270414180a66060132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b10104102802022f8602ca204712050331f0054a0a040340031518030726070203c40103254002010404380301020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef0390235720210600,463)))) else (if page<33 then (if page<31 then (0x33977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780810030104b4010240010308040c0301041ad00202041acf020240010210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f050230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c0102380804250400,371) else (if page<32 then (0x35b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f0205060903021c20060132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa107613040137092051040302b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d160a080b0132cf3010018306280600,505) else (0x8023e030110010308043c030132ee103060040202eb30a202ca20430412071f380a0133e76710093705012ef003bb0a0d1e050202eb32ec204712071f0632090133ef0711030433cf08701008070731080135a307070c0e2f06012d35b8020301e334de020334860103358c010433d70187020335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee08300402308803ee081020050234b377211718050135a301020c082b02130801319c435f0302400102081002015c2d33f8281030484208022d33a901f80721050301f807120f21050235a307071a170a060202010234af027007091820010e090133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e707084105022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e07070701400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a00,445))) else (if page<34 then (0x32c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060235d3010334d0010333f6010334dd7a020334b3010433d70104037710030231d908780f040234b3010401e333d5027e040335aa070903022d35b0020334d8010333fe010331d9018702030134a93057040308010335b1010434a901860108040201e334ce090740050110023e290400,399) else (if page<35 then (0x35ad023c7f040430e201a404183f050434a50c6f2020030607020180403f03020408070131f32071030232840f28074205022d34a2404807012119080235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe01091820050131d76b3f030232c2132c0c0401338a01044532c70878082e060031bc3e02019204010180010131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e2d0200,419) else (0x31fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c6373007090501400808030134a220204838050301b532eb0f31192f110d1a0a06310c0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f0302043806015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e090231fc01f00f09180102130a09012f86028a019f08191f29070232f37c070809181808300900,559))))) else (if page<42 then (if page<39 then (if page<37 then (0x36d70107038c030919040436f8010503ad04020436fa021d030336fc100d0309050101804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b01018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b310800,431) else (if page<38 then (0x31b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e10050331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0102ed2fd81b01a201ac072d2013050a0902460e01018733d0050c310707220610102b0c0131f006030f2907392a0801018771329b0e2807051c22090101f807020401fe011110200501338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a02071127030205070722470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50802014040020201c1370721210502780802020404020103da010303d6010303d3010303cb040333040036d703041e1d0309320800,556) else (0x348821780e011906035c2d33a901807818060435a3010633ab01072d33a901f807110504019907070a10050334a57e07130e050333cd0183180904035c33c90c7904075c328701c00e121f0504081027100806030f0301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c140a0801400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e04035d2d34a02020410f161d090201fe01110d0a19060201fe0111170811060231d901ff211a0630071008091703070d0135aa1030481e1d0205080135901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c01370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b1060360900,526))) else (if page<40 then (0x40010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b3171030040332ac245b20081949070101b633c906067b0502060240030135ad020183030335aa1030030435aa202048113106010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b0721060235a3071110040208105a0620050334ce10111f48190807025b33cf0f2020292607035b32cf01f807110e06035b5b33c90c720718020502210b01080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039807051a040401f807070a070702041d090132f95506570402338c42061f3805025b01870233c90185080927080232f3018308102005020233c9067806050401b632c9018006067201051c090301fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d06022d35a4060816050301ff0e0a0c040333ef01021f02011a07022d33a901ff0819170a370800,512) else (if page<41 then (0x1fc02012120050131ba081870091816070132c208022015050132ca02022013050103f02ed51b03cd0203080223120a0131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101019d32910a7d040171329b0e2f040202f033101f4005013c010108103003010820200301329b0e67030202f03310570402380802010439020031bf0450280a3e060134b10969070938060132c401800f10021f060235af7c07030e050201f80703020c050231d9780d030301f807060b30050133ef0703150722060130a102b30180083805022d328202af010b19042029280a0234a50a0108690721070201f80703021c050201f807061b040234b370071011050202b1180188030434a24048030435a30106110403339e3111710e050301f80705030401ff03020c040335af0183080910050201f807050d0f0502038d0713020c05022d5b32b301ff0918203007090535a406110709050233d970071f04035a34c902065b32cf7a027c07060534ca0611030433d7700709080e06030188018731cb018478030c092c040807220707150a0220130131b8018008391f050101f807030e13050201f80711070c050201e36f2fb402ab0a0e010c071607180a07071809031d130132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37281a080201930601f80106030e07121106380c00018733c82020018a050103af010238080180370400,568) else (0x5a3291041040050138010103ad2d3284241008500702404002023c040201018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e0121203a0600,497)))) else (if page<45 then (if page<43 then (0x2e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30911801c02e1106046e2f85018b01c03f09080709090331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e480801019e2f8502cc020c111720080402d22f8502cb370811071808032f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091801470b011f071909082a060232ee0e01291f1112460801019d2fd502023801c003041f021e020711263a100132a7102831040134a3013e0504010e2217090201ff0302040830060103da2ed702b21901020b012808070a0719092610022ed44302b3482820060202e8019d2f8627018401ae0150110f0818210d010110071108032d07041f090f08030e1f0a27090201ff03020418200601056502144005000180010102043c030103f001020404380301040c300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c0530050135aa083847040401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e010182050101803d0200,605) else (if page<44 then (0x1ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e0602085d01c00102110403180408070a0d022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12013302d8272304023c0e020232fd400803022f2ff42702b3100908200803019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f0902041e1a18040301fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd081851400500,545) else (0x35b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f0303028f33cd0910050132180a060a0335b9011110202a0508080202060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa03020330060102e930a303a310121e27070103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202318a018008170403081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070210670709091f060101fc03030618050201fc0309081005020389030b06060a060201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133e967110e19050134cc0c0c0c040235af7d0c120818060133d40104318a0180083804023384500828122e060234a7040182030301fb04031e040235af010501b533a97c0183040435a4061110040234a77c07070e0c060201e32ed302cf190e09081f18110a0701e32ed302cf2709081f180809110e180603171001318a0180082f040334cc03190c040201ff110b050714060103880c11030d13060135af01891203035d2d32a901ff21175b05080335af0197020401ff1804140c410600,511))) else (if page<47 then (if page<46 then (0x612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a4632080220010208010204100201700103101008030110100202100c020218080202080103040404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030101e301f631d9183867060140200202021e0202041c0202101060030101b534a504770402028f33c90e030301e333cf086f040201895a33cf185f40410700,391) else (0x30fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060108020e03010804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07013384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703020c480700,434)) else (if page<48 then (0x32ad1802e5083875060101db150c03031d060301e7090c0309171c0702031107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d040533080318010b090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d1030218038666030230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b07012d32c31b5b01ef1005040117031d37020e0419110101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104010202100201602004030101f00c0303010c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040232f50878030335b250300f040233cf06027e0905022d35b0020333fe010333cf010432f50187020334bd02730303368237020335b101040393010434a9060180030401e3339836010820060108021e030108041c490400,528) else (0x4b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a4e0c0003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c04200301100103040818030135af7c0609101406011010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f41011620080210100202100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c0606784c0900,451))))))) else (if page<73 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then (0x2f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030102040c03012001030208080301601e020210100202020e024f0400,372) else (if page<51 then (0x34f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401411f2203011c01010810100301180741370a05011801021e020803010401011e0102180802020602570300349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e02540600,365) else (0x180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c0901020220030132c443280201fa0f30180907120e1e0d011801012eac03a3102716050135af7c0f0c0a050131b41c2047080a260608011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f0701300a0e03050a070709071206020a0e10080a2e060108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a18070159060032e102c9107804022d018930a60299020b0121160a07220c0302d22f8602da09081f070a0711070a0e210e0101f807030e1005012ef01b018801a70f31181020180a0201ff0305090709580700,441))) else (if page<53 then (0x5b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08035b33d617110f0a1507045b33d6100711200e070418070612190709050a0903011e0a073705045b01f731de01102127080a090201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0131d702db10200641060201e131bd01e1020d0f09083027190b0130fc02d3186804023395016118040134c2010333e76d020234f0066703025a13130301319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135b20612383f050233d71067030313382f1009050101e130ed5046019a100f0702080a0731995046019a1f0702010304161a052211081001045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e080001800101040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f05b0400,554) else (if page<54 then (0x5b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c09080f210902030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005030199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040201e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108016b4001bf060308102808300a01011e09080f2106051f03020c121e0109082e0a0103110b090b042903112c0a011f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c05071118080302b00f0907090f19101909021f0908010e0a181827600a00,596) else (0x41002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd0180030135a406021304012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030101b534a5047720050102021c030101cd2ed803b21f040235ab027b08040202060202040418030102e9019d329118370502280102020e0202040c02020808106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180600400,349)))) else (if page<58 then (if page<56 then (0x33cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d1010301e333cf08018704010180010102bd32fd0203019c31d908285f050135b208480302019d31d93003032e01e033ac03040328203f040133d702770302019d31de4b2f040201892d34821801310f2010090135b2082850040235b23020300f050108020e03010804020202020c030131d908483609050133cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa0104039407010804011004020202020469040002e979020102e92059030130a303d2020201b730a202ca201f190f120707110b0130a201d17920380f120707070a680c0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de40311305010810650300,422) else (if page<57 then (0x34ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060132ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040130ff01f001132319013f080135b1010433ce104003025d34b8202004025c31d701f00e061c200739090135ba602003010216111907090712080201e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d80810030507410804019d2fb42134043404018c0303080203110804070f0a070d060509011502701c00,445) else (0x1cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a06000180010101e133ad0f04085c06014f010130a303a32f030130a303b220030101a201b802092e45102810019e0111051b10180c042f8502da0927110711070a0e0a011c03c9020232e1038b3e030232e102ca0e0109180f0908101f080c0130a302db70030230a303c40707040102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b000180770200018001010402060301040475030035db010135ad730200,480))) else (if page<59 then (0x39b0101039701012eef02f055030133c707110e022032070135aa01020c09182007022eef02cb0e01210304192a09012eef039d0226040102bc32ee01020c21161108022eef02da40080402338627040607070602010202350b0423070101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0702013a07071005032eef02d91a2f0907080b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072107020e012120071a07020186090001800181020001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b080202d32f8502cb030b0121031d100f090109027c10000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a20467b0600,518) else (if page<60 then (0x7901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f0208072107020804030d090204251c09020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401b70a020501c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f080708300803018d01c003130a07021608035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080301c8070a160a15060402ca01090287010901ff010901e70a160a1005050a01b60a20030d050a080302ca2117190404029f3807050418080704020720060307050908020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f01860200,522) else (0x1af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f0807190703132d280401c40e0109140407040b0d045b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901c02e020807210101870900,473))))) else (if page<67 then (if page<64 then (if page<62 then (0x1902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a1608070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f0304180217030409100f08110504281703070717060302ac2237030402d9082003050708090729050609100f110810060402e12002060c011d040708070a0709070b0302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050332fb11060a16110e070402b423020b131a060501830201be140c030e0905020a031a1f05010805021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f060332fa29080a0e100807032f8502d9220315080a060806200b0507030503070801019f1031030501c020100f050501870700,496) else (if page<63 then (0x1d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e060201b5019d2f8502ea090f0604081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f19050407090f081105042f8602cb0f171108070a08045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201c31a020501bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c0a01870a00,523) else (0x19801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804052d34b10a0e111906051001db0d03050a0e111108050502fa010602ee010602e501063e010601ff030e0b2a05063012020601d80a02063801073f0307030606070709040301c0330507040201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907050d01870700,417))) else (if page<65 then (0x117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a13160c0101c020020501d7091e010513060101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c0708043006022f852602b32908280602029e1e0a0e121e06022f8502d90a18071b021308022f8502d90109073806031a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c03804042f8502d9011031050402c9070829040432a101df19030431d802cb0e1811081107042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401b718022f09071201870800,504) else (if page<66 then (0x1cf10190601052b070102b00f09030d080707032d2801c80e01091009080402b00e01091008010619290a0102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d60208050402c81003050720060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f02080903070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807035b32e001d03304020f07032d32f901df030501af3002050a0e0208071907031f090101c0300807051d01870700,494) else (0x2e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f03350602216c04018c030c09030913040b0a1f0e0230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e0702018d0401bc04120a04100b0902018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a090231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f3001870800,545)))) else (if page<70 then (if page<68 then (0x2001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b4102807090711070102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d01880900,520) else (if page<69 then (0x420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040302c510200c030d03070201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c030108380801890400,403) else (0x199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030110043c03014001021001020220020101c01f110f051d06010818020101fe01091b040220010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021020018d0300,431))) else (if page<71 then (0x2001031010020202a40f05042c0f090310090102bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e0301030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c017180907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b37040201ab01c0051b1f11060101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030601900a00,488) else (if page<72 then (0x1ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd40020220200202018731fa020330a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c9270303080403210318060201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d32970908040233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a030320201001910400,374) else (0x2c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d060201b70c1d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721070501940600,425)))))) else (if page<85 then (if page<79 then (if page<76 then (if page<74 then (0x2bc1d020301e107070119050301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e0180711040202bf020407030e060201e01f020501f80703020c30060101d7101811072906015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b5180803012001030204040301201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07070302aa350601111001960700,455) else (if page<75 then (0x2b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b33e6020402ab11070140050120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b53393020402be010502af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e030801990900,408) else (0x202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b73c02010918019a0700,427))) else (if page<77 then (0x1c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041802019d0800,423) else (if page<78 then (0x400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c0301200838030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff0603081001a00700,438) else (0x2d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e0807060201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c0901a50500,401)))) else (if page<82 then (if page<80 then (0x31d101f807110e022f070131d101f80721012e060134e301032d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e3070908040131f302b1020b01212007022e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f04190802028918070514050201e130be02e8030401cf290204030c1804110503080403210404150318090c080701a90800,424) else (if page<81 then (0x40010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b1010402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f022f01a90800,397) else (0x1f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d070101f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080132ef0f050718040c0d0801030c0903090c140702030c090304141107025b34a1030c0c090c070d0c0a0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f0306182306011001030420020208182001ad0400,467))) else (if page<83 then (0x204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb3007090401020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b3020730ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a05030c090304060b060206080a0f080502020b01090e0402042001b00a00,428) else (if page<84 then (0x2501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b050301fe010e0a0905030501050c070320070201fe01061c021d060201fe01051c0719060201fe0105012a1107070101c40408090c200501b70800,491) else (0x2070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101f8010611102001b80800,499))))) else (if page<91 then (if page<88 then (if page<86 then (0x1e010080704012002060301100c020208080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff030608102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be0900,401) else (if page<87 then (0x34b1010402be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e007110701c50500,327) else (0x3a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308082001c90400,374))) else (if page<89 then (0x30f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d109101001d10600,336) else (if page<90 then (0x8080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e10202338901022d358b020334b1010302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c02020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc02012101da0600,337) else (0x1ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c03010208020204040801ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b70701080401100206030110040401e9040006021003010c01010801020e020803010e0201e70300,305)))) else (if page<94 then (if page<92 then (0x3596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101d9010101d6010101d1010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f102970200,280) else (if page<93 then (0x19602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c402c50200,284) else (0x18f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200,282))) else (if page<96 then (if page<95 then (0x6401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b020001980101019403990200,245) else (0x3501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016803c50200,220)) else (if page<97 then (0x2b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a03ef0200,247) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d34ef0200,113)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6233 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6233, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3044,0x37adb22cdd099849620907a03c41ce0d006682c014808603c81dc0d206503081600ac014,27,0x579c5f20e96193a30482760b681d7439c86f88ec3300e3b08c2698452d3a6150c231858194431f0680182f1d886108c1f0ec6⟩,
⟨1231,0x6c8b4dc24b07002000f2020,72,0x21dc55fc5f213ad2cea36b86e30a1e142832886520c7c0b7a6150c2317512de66160b6516c92d8c5b14b6584cf09f22638a5c15122708438c7508ce32d3a170476197bc2f883af8c22184515825e14760983130605ee875e952823d4437487f842c08be60c87390df11bac3adc7348e712f483b082f18d00305e3b10c1a9842307c3b187340575⟩,
⟨1273,0xd37092c1c008003c8180040014,59,0x523c4dc852e142826382788ca21c62438c1010d801ce03b0cc038eb721fe47a87348b52158210b022f98321ce25e9073917851d8260c4c180df11bac5ee87610ebd2a502874ba984b800d0000012d0360055e5b2cc2c1850099e17042f18d00305e3b10c1a9842307c3b187340575⟩,
⟨1326,0xd37092c1e40e004001e40c2020,55,0x3a7436e148f0cb20cac2ff067a131c52e071890e306c017e49628ec3300e3adc87f91ea1cd22d48560842c08be60c873897a41ce45e147609831306037c46eb17ba1d843af4a9416ff143a5d4cc2c1850099e178c680182f1d8860d4c21183e1d8c39a02e08575⟩,
⟨1469,0xd37674436c1a807983a01740b00548258110036,4,0x21ca26089ec098e⟩,
⟨1273,0x69b84960e004001e4040014,52,0x22817f864105230b3e16f429704f90a82000025c025a06c017e496285c12f5e33ac75b8e6921fe2b04216045f306439c4bd20e722f0a3b04c1898301be23758bdd0ec21d7a54a02f18d00305e3b10c1a9842307c3b1873405752d966160c2804cf⟩,
⟨1231,0x34dc24b07002000f2020,42,0x9d10895131c1a8427c050009f25bfcc2c1850099e17042ba8a4514c860dc86e90ff1d6e39a45a90ac10858117cc190e712f4839c8bc28ec1306260c06f88dd62f743b0875e98352a5060bc7620e68⟩,
⟨1119,0x1a6e12582000f2020,48,0xcb2192835016ff225e2234c2c0eb930a045d0698909a215246b86cc04cf16a443748f50ac121fe10b022f8e7230644b146f88dd60b8215d475e97a42f743b08bb90ebe2f0a3b04a941831306060bc7620eb71cd239a07389835⟩,
⟨1119,0xd37092c100079,23,0x2b043b185a708be60c4a9418302f0a5ee8bd2182f1d7a3b047610ec41cd015d473918351ce039c46f88dd6⟩,
⟨1231,0x67401e009804801e40e0058,9,0x18582d963830109800c1d8860bcc181831⟩,
⟨1272,0xd3767404960f007001e4080020,47,0x256887214d51fb626444c9960e0252329074b8e9d30b0081870b8df2308a61086c70d8f307c34b457a8af8155c133c70d8e741be23a7c6ef8d012a52592479c0e721ce205100060ec4305e60c066c845f1bac1620c188e70⟩,
⟨1273,0x6f5b753b21d7a69b84962180d403c41c00ba058021c0f2040,28,0x19882bd4ad68e9c27ca364c6c790601b065a74b3714b83084412c825183e21ba4fc873a0df119b2117c6eb0f381ce439c4c281858⟩,
⟨1214,0x6f5b753b21cd1092c43020910287f02000f207883801b409803c81d00c005a02c0134018008,23,0x4c606d98e960c9605dc6088d100084004c25f01e2192c35fc694820301f80030762182f30601620c281858⟩,
⟨1214,0x1ac6ce8092c46021d0fe07c03800f107403801600a904c024010207903a0160080008,43,0x52e0ad694c8291c2ba874e0d930432363c25f0082180e51a09ae8ab50be029109f3983e308439d074f8d012a522994b2485881e7039c88ca1193085a5b14b6316ca30b05b2c109800c1d8860bcc181831⟩,
⟨1214,0xd3767404960e004801e4080020,76,0x86a21f031f07b207b20f9861e027805040208ad30c6f180a3310c1f0af515f02a9074e0d931b1e51a0c230d832d3a12f8c0297b930385e94bd117a32f425e8027c8cea30906140b7896bb2da6616018096ca2d905b18b65842d0426464c8ca0e741ce40d8042f8e711be23a7c6f20ddf1a0254a4b2480fc02880030762182f3060336422f8dd60b1060c473804f8⟩,
⟨1273,0x1b22d3767404960e003c810006e020,32,0x155e3a706c98d8f025234ec73a0e72258a54a4b24984d308a6108c1f0af81cda12f827c01440018336422f85881d8860bcc1818311be237587388e70⟩,
⟨1326,0x6c8f53624b08003c41cc0e006d02c015209803c81800b40580220074028005,12,0x180a19749e384f12cd608086c00d841ce46108c2c1850⟩,
⟨1326,0xd3767404961a807001e4080020,43,0x2abc74b8e9d1b1c363c297063e0a4601a025c029c2d966160c2804f913223eb47d60e721d3e28bc680964901f82bd4c1f0af81cda12f827c01440018336422f85881d8860bcc1818311be237587388e70⟩,
⟨1257,0xd9169bb3a024b07001e4080020,32,0x27b0264427484f91a7639c89628e9f145e54a4b2480fc15ea6108c1f0af81cda12f827c01440018336422f85881d8860bcc1818311be237587388e70⟩,
⟨1273,0x358e24b11808743e01c80e204602000f107403801b40d006482e8160098044021c0c005a,9,0x10ee1e264228652021e040433906c0000c⟩,
⟨1214,0x69bb3a024b07001e4080020,45,0xaaf1d2e3a746c70d8f09f25b2cc2c185009d26014be417bd2f4a5e88bd217a12f4014b8c21183e15f039b48f504be09f0051079c000c1d8860bc2c418302c9254a468098311ce439c07388df11d3e336422f8dd6⟩,
⟨324,0x34dd9d112582c40f2040,14,0x601441d72160c9dd93b927a060d47380e7119b2117c6eb0af4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1257,0x6f5f645ac8d4de9b84960fd07803a01700b005682a413c09803a01840b0018,14,0x602930303f45e841031040001816042c305700aec60d4c21137a⟩,
⟨1257,0x69b84960f007001e4080020,57,0xc7c03f433f060291b2238e04a009117a100184394750831c04d013a4a0e898e28ba5320a32932a15c64d0c9e1953b1d2e3a74b658d8e1b1e6160b4e8d1f1be4386c6f98e741ce460d41b00e701be23a7c5178cd91bc8377c22f8dd627ca2bd07389842307c60e00a204be⟩,
⟨1272,0x1a6ece8892c1e20e003c8180080018,68,0x47c45dc92b104b26363cacb3595ad2a6452e09950ae31a201584a9d84f11d2e13e484501e203f65b2cb040c0530b00400652146730a008086c00d841b063a7c66c845f308460f8c1c05700b0c3c046f88dd6001e0030bd117a52f625e80bde981c2f425f20bd217b92f463bec79c057627ca2bd00a20e710b0660d47380e72⟩,
⟨270,0xd3767444960f107001e4080018,48,0x279c4b44ad6858129704ca8553153b1d2e3a74c28010e1b1c363c27c17b930385e94bd117a32f425e8077d8aab1e7000302c305830aec39c8c1a92c51ce037c474f8cd91bbe117c6eb13e515e839c4c269845308460f8c1c0144⟩,
⟨1272,0xd37092c1c008703c8180080020,68,0x47c312ca2c104a187842284c715a6043c048827c8ce426542ba8b238d0006f0150402d842d180a12e001d809d198651a0c0297c82f7a5db8b6594652f4a5e88bd217a12f4061609e18f0430a036006c20d83306460d47380df11d3e28bc66c845f1bac4f9457a1842307c60e00a20f381ce439c400780fc0018043827484be⟩,
⟨1273,0x69bb3a21a808003c41d00e006482c015209b04381f808001b,26,0x98f18212fd258b0b0e8e9d2f6e5ed8571966e20962b2c97006340c6c4b78832906621ba3bec9f28af4308460f8c1c0f38⟩,
⟨1326,0x6c8b4dd9d112588903400f106d028412008703c8184080019,18,0xb65811215441840331969d0b8e60d42fc92c519b2117c6eb0af4308460f8c1c000c⟩,
⟨1326,0x34dd9d112588903801a0078836810e0790308100040019,30,0x2a1042d15d412e004e953b2d963a5c74e985830a014b856a8fa81ce439c05178cd91bac03f00060d8f1b1c51949f28e7115e8051074f845f⟩,
⟨1272,0x69b84960e004381e4080020,50,0x56d91821b2047a8ab1107e1e56498c97712f226704c5cb2296262c3414b8bdc97e22f306070bd297a22f465e90bd084f91b1e13e079c0e741ce417e49628e701be2375874f845f27ca2bd0738984d308a6108c1f18380288043827484be⟩,
⟨270,0x34dc24b07001e4080020,33,0xaa21a664d74c2818582d960abc180842c23825e50c178eb11d7a3b0075f0ec409f00438274814427ca2bd025f0360306460d47388e9f145e336422f8dd6⟩,
⟨1214,0x33a024b07883a01c00a904c02040f207602c0104070020,50,0x85c16671f5834409e2980530065db4bd2981e09e252309e7148d1e1201a08f511cd0076084cb658e9d30b02c3c1010d80168035e807e18420b963ce0006183e1d8817c0c17858830605924a948d01306239d07390e9f16a42cd86c38b25⟩,
⟨1257,0x34dc24b07002c40f2020,24,0x2d800308e68eb7306a360cc21183e307012f857d0bd41ce4377c6f28cd9145e37c46eb0e711ce02c94087045f⟩,
⟨1272,0x37afb50d91e9bb4819d10d404001fe0fd07903c41d00c905d02c01520870300104060011,17,0xc3f1af611a49e388a11b8e59ac4c714b80f7c412c3d893d821ba3bec42f8f38⟩,
⟨1272,0xdebed43647ac8d37674449610007f83f41e40f1074035c1920b005482601200870300104040018,30,0x11f0fdb20940fc8a5c0362010456b46378c05279c51a0bd297a009f01540216983e30705af879c000f0018161cc190a450ab6160cc1a908a⟩,
⟨1272,0x69b84960e004381e4040018,63,0x344027890b816d2599c7d613c5300a600cbb697a5303c52309e7148d1e1247a827c021e0200339010105860b0615c0c1a8e9f1b08360c74e8b361d2e2cd4b6598581680361c73a18551c6234a06c01842307c60e025f0afa17a8377c6f28cd9145e37c46eb0e70164a043822f84e900183ce07390e71⟩,
⟨1273,0xd91e7444961a808003fc1fa0f207883a01b80c905d02c0152087,10,0xa3715ad2cd652e082593d821ba419877d8f38⟩,
⟨1326,0xdebe9bb3a397712583fc1fa0f107002c010e0790300110032017,36,0xa4617f84c9865d2b5a30149e714682f4a5e8027c8d1009e20808b238d002a5039c8c1a85f9258a39c07388df11d3e336422f8dd61b08360c6c01842307c60e007e000c⟩,
⟨1272,0x34dc24b070021c0f2020,72,0x25f44b40a370e6e2150562cac5157b2b0c599cbe30f531f5841989e2980530064e4cbd297772fce5f84bcb981e29184f38a4691ea085a14b803404b80076027407e05cb09f03ce000612c51d3e2d486c18d801d3a2cd874b8b352d9661605a01842307c60e025f0afa17a839c86ef8de519b228bc6f88dd61ce239c06c38b2508be39d008704e9⟩,
⟨270,0x1a6e12583800f2020,37,0x30108580abc8f5182f166e15d876204f809d25b2cc2c0d8016806108c1f1838097c2be86c38b25021c39d05ea0e7206c060c8c1a8e701ce237c45178cd91bca377c22f8dd6⟩,
⟨1214,0xce866e84960f007402c415209803c81c00c0058,17,0xd3d30843ae421a183e2390471825b85ac0b10133cb249529306239c842f8e1b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨266,0x3645ac8d37674449611c08c04402000ff07e83a01c20c905882a413008702080e8040018,34,0x85086507b20f6861e008f180a56946378d4421e40264b13908a085a56c863e056b0af616182b80587306460d42fc92c51b3024dc65e9842307c60e00060f38⟩,
⟨1257,0xdebec8b591a9bcdd092c2000ff07e83a01c20a9048021c0f205802b011008202000c805c02000c,30,0x29185fe132619746bc8c0521e43510b13908a09e232ac63e15b219d40ddc680012d085a60c82fc92c51b306108b6596d81e7039c807e000c⟩,
⟨266,0x69b84960f0058821c0f2020,62,0x87916272114344065584f119d431f067e15b20c6818c88f491cc239413a4034005b097000ec04e80fc02143ce00060e72258a3a7c65e8df31c362ce4c228e97166a5af8b6596d80c225bfcc2c0df2308460f8c1c0e7416a417e449b8a2f028812f86cc010e1bbe336422f8df11bac39c47381835⟩,
⟨266,0x34dc24b07802c40f2020,30,0x216030123940abca94182f0aec3b1008516cb30b037c8c21183e307012f873a0360306460d47380e711be228bc66c8ddf08be37586cc010e⟩,
⟨1214,0x1b22ce8092c1e20e106482c4152087,9,0x10762b644f54b2495aa308460f83ff085f⟩,
⟨266,0x1a6e12582c40f2020,55,0x35c8bf896272f8e460474e10f32f325b2c8450f20013a5838ad905830c6818d831913d3097c329063e169d308405b0c1f11941e70003059b07fe19fc10cc8e68eb72b544f50572810a197a39c8c1a85f9258a39c042f8e711be23a7c5178cd908be37586cc010e⟩,
⟨364,0x33a024b07803a01c20a904c01e40e0058,19,0x56c8c210fb2307c3b103ef982f238a47a487f9830099e5924a9498311ce44b1442f8e1b⟩,
⟨1272,0xd37092c1e009004381e4040018,59,0x151032e83d909e230f004781e22b4a31bc60290f21a88589c080009921141b5859c8b522b64081821685500ad615702c305700ab6161cc1918350bf24b1474f8d981be6386cc2296be2d965b60c2c0df2308460f8c1c016c021c377c66c845f1be239c073a0dd600183ce07390e71⟩,
⟨1326,0x1a6ece8e5dc49610007403841b40b0054822010e040,5,0x135515562bd0c1a9528⟩,
⟨301,0x69b84960f0048021c0f2020,43,0x13a474b8b39166a14b864b02061a0012e0034005b085a03f001d809d025a13e0c1a8e9f145e04286f98e1b308a5b2cc2c0df2308460f8c1c016c021c377c66c845f1be239c073a0dd600183ce07390e71⟩,
⟨1257,0x1b22d63e6e84960e806482c0152098048821c0c0018,2,0x2b90586⟩,
⟨1272,0x69b84960f006d021c0f2020,49,0x113b2a5a3a5ca1d8e0321302cd483311ae303a412c7a98af423665db4bd297872eee4f248208fa91f1c34f4ad912c51d3e36600850df21ce85a7471e1842307c60e00b60cd91be239c070d8ddf08be375879c0e7123d204b4739010e⟩,
⟨1372,0x69b84961a8078021c0f2020,68,0x180a19742788ee12eee17f4648981b3040148c8791535131c413ca8910e421ba3e988330df33096611470b969d1e7047a4034003b097003f00060a2f2d9661602748e1b306a4bc897786360bf24bb874b8b3515e8470069c84f81d3e04286cc12c51ce404b46f91842307c60e00b6010e1bbe336422f8df11ce239c073a0dd6⟩,
⟨301,0x34dc24b078021c0f2020,57,0xe002c985f20bbb181c2f7a5da8bd217a12f40157074b8b3515e8470069c92ee0c6c4bc898b961a09f0150425c00fc09d247a40968f38001839c8c1a85f9258a3a7c5178d9802145a7471e0e1b2d9661606f91842307c60e00b6010e1bbe336422f8df11ce239c073a0dd6⟩,
⟨301,0x1a6e12583c00f2020,39,0x42a469891c423d210b0180831c055e5dc8c1785761d7a3af8762012d2d9661606f91842307c60e00b60e1b1ce839c81b01832306a39c07388df1145e33646ef845f1bac3660087010a⟩,
⟨1272,0xd3667401e20e807082e81600a904c0240110058,8,0x2f442bb087305f016244f9c2c41831⟩,
⟨1272,0x19d012584001e20e807082c0152098048021c0f2058,27,0x5114b37941920964124a45185420824f209e498462b645a74c21183e09f06140c2c16cb04265924a9495aa00183ce07391193⟩,
⟨1372,0xd9169b84960da048021c0f2020,46,0x4f8583085a5b2ca0e1420168650c8b3c96652f8843cc825904f20925228572104127904f2483515b22d3a39d0c1a95aa00183ce07391193307260dcc21183e307013e0096810a021c336474f845f1be237587388e70⟩,
⟨1273,0xd91e74449610007f83f41e40f107403701a00c905d02c0152087,3,0x5e9427c93ce⟩,
⟨1377,0x6a02000fd07d03d01d00e406e03501a00cc06482c0152087,7,0x419cabf97c62f7c6074a9a9066⟩,
⟨1273,0x6c8f3a224b08003fc1fa0f107403701a00c905d02c0152087,16,0x28325190a24948b2c986014c0e17a22f421584a3d169b2d3259ecb0e84f9⟩,
⟨1374,0xd91e9b849609004381e4040018,31,0x13e474e8099161e2cd8216855e0b06161c73a1832306a3794ad5000c1e7039c827c012d0214043866c8e9f08be37c46eb0e711ce05b60c2c1850⟩,
⟨1326,0x69b84960da048021c0f2020,38,0x27c83771d3a2c3c59b052e2a50016c21680fc007602742af16d82d966160c28055c1ce860c8c1a8a2f1bca56a80060f381ce413e0096810a021c336474f845f1be237587388e70⟩,
⟨1272,0x34dc24b048021c0f2020,43,0x46046ae17972fe2523474e0320166c2d482e3185030b05b2c051042d14c6591c2c31338262e591429704f8232839d0c1a8360258a39c07388df11d3e28bc66c845f1bac366008515aa025a0438739000c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1326,0x674049610007883a01c20c905802a4122087,22,0xa0d977628823d1cabf8f5320925f047d18f961eee3b7cb3d961d1daa47147d596492a524b14ad50f38⟩,
⟨1257,0xdbe6c8b4dc24b0d4021c0f2020,55,0x197427885fd180a324429193c721e42638b38104f1f5a3eb07d185f92b543ce0c22984b30904bbc25c00fc00d000ecb658b3815e8470069c92f225dc34e896284e9308460f8c1c052e09f004b474f810a1b3004386f88e711ce060d47390cd9145e117c6eb000c⟩,
⟨1372,0x6a432010007903c41d00e106a03241740b004e0244110087,13,0x14321e3642d0c0297c82f7a5da8a3597a22f485e84bd015aa⟩,
⟨1257,0x3645a6e125821c0f2020,38,0x8d78e97283a38c082484e91f46157059a8af423803c2469c8636262e586869d0e3c2d3a17e49628d982b543ce0c21183e307014b827c012d0214043874f845f1be237587388e72⟩,
⟨1374,0x69b84960da05d021c0f2020,34,0xc031785291246b8a248f781d3a50745878b3620922bd07d18fa81daa39d09628cd91bca56a879c052e09f004b4085010e1d3e117c6f88dd61ce239c8c2804e9⟩,
⟨1377,0x69bb3a224b08003c41d00e106d03401600a9048822010e040,8,0x1f463d4cbd10ec915b247009f28af4⟩,
⟨1334,0x34dc24b06d021c0f2020,47,0x14d835b04da0cb22d482b0863d0a4625842a084b8065a13ec2c1863225b84b7848d855e17a80d80c1918350bf24b147380a2f19b23790ad50f380a5c13e0096810a021c3a7c22f8df11bac39c473916cb2dfe6160c2804e9⟩,
⟨1257,0x1a6e125821c0f2020,34,0xa41166b161e3eb057a055c23803c2469c8636262e5914b0d053609d214b827c0f381ce817e49628e711be23a7c66c8de508be37586cc010a2b5404b40870e72⟩,
⟨800,0x69b849610007c03c41a00a904301f80b004101c0080032011,19,0x3ae074e185806405b2c157830106c054a0532182f1d8860d45a9184d308a6108c1f0ec6⟩,
⟨266,0xd37092c0f2020,45,0xeb922824ea484d10dd238843fc2160320166c522ca450aca2f0a5dc8c0397ba2f4860bc2bb0ebd1d8a3b007608ebe1d843b1027495aa025a04280870e741ce460c8c1a92c51ce039c46f88e9f145e336422f8dd6⟩,
⟨270,0x1a6e12582c4120079,6,0xa207640e6c60d4738010a⟩,
⟨270,0xd37092c162079,11,0x50743a0074323904718560010e306a39c0738810a⟩,
⟨301,0x69b849610007402c0152098048022010e021,7,0x2aac3b107610ec81cd8c1a8765⟩,
⟨324,0x33a024b08003c01d00b0054826012208703c81c00b0021,8,0x155c34b43ae816c0e8654a47390e1b⟩,
⟨800,0x34dd9d1125821c0f2061,16,0x15561d64592875b306a39c06f88dd61d3e117c3b2810a021c3ce07390e71⟩,
⟨324,0x1a6e12583c010e079,25,0x15b21a723e3868f8320308460f8c1c0144025a3ce073912c51ce039c46f88e9f19b21d94085010e1c36377c22f8dd6⟩,
⟨324,0xd37092c1e0079,27,0x17200b605a72a5034ccbc28763305e1d242bb0ebd1d8a3b007608ec21d88051070d98351ce039c46f88cd91bbe117c6eb010a⟩,
⟨301,0x34dc24b08003a01920b00548260120021,5,0x12d1e703b103b19835⟩,
⟨364,0xce8092c2000f107403241600a904c024410e021,20,0x1b0059a8c21158a307c4f307bb87df1da83b7c3ae852e2c9254a4962885f21fe47a87cb0765⟩,
⟨1257,0x69bb3a210007403681600a9044021c080021,3,0x2aac3910765⟩,
⟨1272,0x34dc24b070036810e079,34,0xb3393cc2cf23b50587874009d239d0c1a92c519b2379487f91ea1f2c1d946c18d80308460f8c1c032002d804b40a2010e02143a7c22f8df11bac39c47380e72⟩,
⟨1272,0x1a6e125838010e079,26,0x57a0cc30e8418d827c0d83306a17e49628cd906406108c1f183802d804b40a2010e02143a7c22f8df11bac39c47380e72⟩,
⟨324,0xd37092c10e079,32,0x1ef02c3c3a015b20ac234e427c1842307c0c80c1c016c1f2a39d0c1a92c519b237943b290ff23d404b4087010a1d3e117c6f88dd61ce239c07390144⟩,
⟨266,0x69b8496079,25,0x1831156c169ca9418302f745e90c1785761d843b100a210ff025a04383b2810a1d3e117c6f88dd61ce239c07391835⟩,
⟨270,0xd9169bb3440f007483681740b1054026412008704001e40b2020,66,0x909161c2afa4ed868811541d941c041f90c45011e30f03ea903a25aa4600913064b015c1aa066592b5308460f83fc00c82e665bb8b6c16be30b038647060d8c1640612073a1193126e2d245a58b4c132600306f8842d30603f5879a977d2ff049e4bc717822ef840106710e722970597838a14a416882be4aaa810a⟩,
⟨270,0x69bb3440f007483681740b1054026412008704001e40b2020,49,0x16081fa63f2061e046b180a29143540d80144602e435980d530843610ba997462dfe5bb8b5f183e1b1861606ea8e1b30a0613c0870a2b126e2d244c9800c1be210b4c180fd62ef840106710e722970597838a14a416882be4aaa810a⟩,
⟨301,0xf007002040f2041,6,0x70d8afb165c2c945ea0e72⟩,
⟨324,0x99c1e00e004c82400f206802c0104060020,11,0x1b4cba996ff30b038306c60b2013b639c84c9812d⟩,
⟨364,0x3600f005d82c4150099,3,0x4a1ca1d945b⟩,
⟨800,0x1b22078038015009904801e40d005a02c8104022005,11,0x344b7707f830b060f870618421b18332c5900e72⟩,
⟨213,0x69bb3440f007482c4150099048021c0f2020,62,0xb35167e2b1230ec87695f02b9456888448c3c08d6301452286a8144602e435980d530845d4cba316ff2ddc5af8c1f18581baa386cc28184f06402c54b228cff021c05b0bd417d92f925dfc93c900419c4051079a8e72145624dc5a20993297059780060df1085a60c009687142948555457c810a⟩,
⟨213,0x34dd9d007803a41620a8048021c0f2020,20,0x164012604ed84cf0b92162006a812d1ce42be44c9965e0e285290aaa810a1be210b4c181831⟩,
⟨212,0x69b81e20e906482e815c0ac0540104022005,5,0x1842307c0350a0f07f1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨270,0xdbee9bb3440f107483601620a804c821c0f2020,47,0x1e30c1f006d30842cfcc23064b0d601ec491315382a8a4900906969b2d345a64adf182630405e00bbe1279200839d07390360145624dc5a48b4b16982d1057c8993001837c4a1a949f29403f58a5c165e0e285290aaa810a⟩,
⟨1119,0x26706d036415009904001e40d00410180080022005,12,0xda65d40b7d96eb2dd403443fc129d13b639c84c98ce2⟩,
⟨1272,0x24a07883a41c00da06c82a01320790180080022005,19,0x60f8c2101a91b0038e4c2c15bf30a0354453e0b2508be39c857c9555132652e0b2f0df1⟩,
⟨212,0xdbee9bb3440f107482c415009904381e4040011,31,0x54e091a15251f862c34c0d97812cd85994adf164509f03388087093716962d1038a14a41be256f0add149f01a85158a1a955500182be40850e72⟩,
⟨212,0x1a6ece803a41620a8048021c0f2020,26,0x136185830845b2cc1f021316240c042e4858801a8570c06a842d306060c4739036015f2464c38a14a42aaa04280060df1⟩,
⟨212,0xd3703a41620a8048021c0f2020,36,0x1b062c946d206b51b7e29f871984d20f5001803b6076805ba5bfcb771858169061080b8983e0fec60e006a0df11ce828ac57c8937132652e0b2f071429485554085000c⟩,
⟨213,0xd9166884940f007403801b40b1054026412008703c81a00b2020,64,0x24244c30b0e0e1322a855c884583f2232442b4047903a18de1aa079012b530844b54c1f1180244c1fe032580c8015c5bb8b6c16be30b038647060d8c06402c808c9893716922d2c5a60993001810b4c18012d1fac3cd4bbe97c92fba49e4bc717822ef805b0bd4177f2008338873914b82cbc2d1057c9555⟩,
⟨185,0x1b23d3703c01d00d805882a013208703c81a0040011,41,0xc3c1e3a11ac6028a45144602e435980c81b085d4cba316ff2ddc5af8c1f0d8c30b0375470d9850145624dc006012d1e6a5f2493c816c2f505dfc8020e722970597838a14a416882be4aaa810a⟩,
⟨185,0xd3766881e00b1054026412008703c81a00b2020,14,0x67f80d5064002e457c871429485554085000c01a810b4c180ce2⟩,
⟨213,0x37afa6c13382a01000410100044014005,5,0x31f02e21fe04c994b8⟩,
⟨270,0x6eaf64224a07903c01d00e006d03601920be05d028013609904382000ec06102d80c0040011,32,0x2666271094c8cee1a201c0468c8f491c264b5476503f2011e31bc7900af9132600307eb0f3524f25df4bc717822ef84010a5c165e2d7c5cccc2c0d8c⟩,
⟨270,0x3757b2112503c81e00e807003601920be05d028013609904382000ec06102d80c0040011,2,0x67f810e⟩,
⟨185,0x69bb3440f005882a013209004381e40b2020,44,0x21c460032580ae18f632b864c12b51a3e6108c1f00d52db0616066c0dee017205b0bd4177f2008338873a0e7206c0464c49b8b4916962d305a2000c01a810b4c18012d15f23f58a5c165e0e285290aaa810a⟩,
⟨270,0x6d3b645a6dce805e02c014008803c81d00e006d02f81700b7050026412008704001e40c205802080dc060020,25,0xa1414fc37184580eca22aa0fc868c978e011e1bf8bbe0c6f2008402494e8a2b23260030216983030623f5879a8e72⟩,
⟨800,0x3757a9bce809281e00e807003601a80a004c824010e07902d0160060020,39,0x40e874e845b135e31ec45806b5194429f850a0dae2f1c3708bbe0f2a200828ac8c994b8085a60c0c188f352dfe5cccba99858256a385cc210d8c1640278873a012d1326597857c8e72⟩,
⟨1272,0x33fd9d012505002380db06482dc1620a804d826412008704000dc050020,22,0x89f87bc221e2204bc488b02efa4b347f012260c96029431b893716962d1057c9555001810b4c181831⟩,
⟨1326,0xdd5edf758e0fe07902000f205802080dc060020,11,0x1ad453f09af143c3a744f68e7414565bfcba99858⟩,
⟨1334,0x11202f01620a004e8268132090,2,0x8be1226⟩,
⟨1372,0xce806642800ff06d82f81780b105002681320900438200082037,11,0x4cdc81988b00cb2192c29b178e2efc5df049b9831⟩,
⟨898,0xdebe9bb4819d007f836c1b20b1054026412008704001f00f206101900a0048020,45,0x7b907042f8c4508dbf2d985cf035a84da01220d8c0ae84460cb2020032585071dd83f0c2ae04f830742d2c5a60b44132652e0b2f000c085a60c0c188f351ce43630b6c06b32dfe24dc5158af90e285290aaa810a⟩,
⟨185,0x34dd9d007802c4150099048021c0f2020,59,0x1964458064b206c3bac52283820a5c0c800e40cff2c3404380bb0e17256a213cc21183e128e1acc70c80d52ea65cccb7f96be1b1861605900dee13c4051005c8f351ce839c81b00a2b232624dc5a48b4b16982d104c994b82cbc003006a042d306060c409687142948555457c810a⟩,
⟨185,0x1a6ece803c01620a8048021c0f2020,20,0x164012604f104cf0b92162005c812d1ce839c857c89932cbc1c50a521555021410b4c181831⟩,
⟨800,0x1b22cbb08c01e20e006d0324150099048021c0d006002080c004000a,17,0x16bc05045bb018100d101041fe0603983e2b4831bcc21102e1b063604006042d⟩,
⟨898,0x34dd9d006d02c4150099048021c10007903401800b2020,52,0x1d2e54840e31671180a3f44c2a95a4293a1aa0718902e1b00288cc211753307c61606ea9850309e0c801b00a2b126e2d2c4c9800c306060c47eb182024f25eaca5614172ef840106710e7216882be4a2b1435017252e0b2f0d840e285290aaa810a⟩,
⟨1231,0x1a6ece8036c1b00b1054026412008704001e40d0020,53,0x9e61c84367874b16f914461118458036c0cee196404000fd2c88370881c064b1e54529477596452c3428ac8ca093716962d304c9800c01a810b4c1818311e6a608093c978e2958505cbbe10041ce42d1057c9456286a02e4a5c165e0e285290aaa810a⟩,
⟨1272,0x34dda6cce808b01e20b1054026412c09004001e40d005902b0150040005,35,0x19dc21b12cb18ee4600511852d0c965d40b7d96d900da5bacb7516e801a21fe01b00a2b126e2d245a58b4415f2264cb2f071429485554085042d306060c467117ba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1372,0xd916a6f3a024a07883801b40b104c824010e08003c81840b2020,43,0x4b2c33b86480c9602cc0ae96bb2da630f0602912c2e605cb8ad315a40e2431bc8170ccb2d3a612049b94a4169600302169830306249e4bb517892efa5ee8bc0100419c439c8a5c165e16882be4aaa9842⟩,
⟨1374,0x1b23d646a6c4940f2078836816e0b104c821c100079034016406e020,32,0x1d2e54840e3166a180a3f44ad2149d0d5040b849b94a4169600307eb182024f25eaca5614172ef840106710e7216882be4a2b14352aaa6108c279850⟩,
⟨1394,0x10e87203880f307403601920be05c02dc132087,5,0x104f248043d87eb0f35⟩,
⟨898,0xd3767401620a804c824010e08003c81a00b2020,34,0x2af070f0ab86108c1f04f8195c32601c104cf1326003005c8fd62f0015c8be497c124f25df08020b4419c40350a5c165e0e2852905a60b492aaa2be40850e72⟩,
⟨1231,0x19d012506781f00f2070033817c0bb054028012c08003481800a00300100044014005,20,0x14a18dc325914d22a219dc0598c3c07e460f804780d52db05af8c2c0d201b082be4b2f1831⟩,
⟨1272,0x34dda6ccbb03301620a804802000f20700348140040005,30,0x19087a82dd40ae0b5d02820104301c4141858107c2100181017101aa1fe05ea0e7206c028ac57c8937132652e0b2f071429485554085042d⟩,
⟨1397,0xdd589283f819907883941c00d8068833816209d04c8258120020,21,0x15360d604b808bf9180244c24dca520b4916962d1057c899329705978a0b977c28ac50d4aaa949d⟩,
⟨1372,0xd3767401b40b1054026412008704001e40b2020,57,0xa802be196432585752cd43b281f9008f2db05af8c2c18500ab860f827c04cf2b4c5690637902e1ce80d8049b800c085a60c0c188e2a1fac3cd4c10178e282e5158a1a80b90ae45f24be092792ef840105a20ce201a852e0b2f071429482d305a4955515f204287390382⟩,
⟨898,0x69bb3a00b1054026412008704001e40b2020,55,0x85869016d31d2c6160b7d0446116019dc32c96442070192c79514a51dd658682ae03820ae452b0a0b978e30405f24be0977c24f240106710e74232824dc5a48b4b16982d1057c89932970597838a14a4001803502169830306250d4a2b00b92aaa042879a8e72⟩,
⟨1372,0x26709482000f206802c0104060020,5,0x6d32ea05becb7596ea⟩,
⟨1397,0x99c1e20e8070036817c0b8054028013208704001e40d005802080c0040011,23,0x1b4cb7f174f2e645cbc385183e0ff003202ae102e0ae45f24be0977c24f2401022f89db1ce4264ca5c000c⟩,
⟨1272,0x1a6ed3667401e40da05882a013209004382000f2020,38,0x27c15a418de31e867a0cb5194238c0c2a18501b5c616041f084001aa1fe07390360232600307150575070402e4216983030620350b2f071429482d105a60b492aaa24dc57c810a⟩,
⟨1231,0x34dd9d007903c41d00da06c02ec1620a804c821c1000790348180040011,23,0x133cbc715a618de5df080490041ce839c81b0093716922d305a20af900183f58a5c165e0e285290aaa810a⟩,
⟨1231,0x1a6ed36e7401e40f107403681620a804c821c1000790348180040011,21,0xc9c19c832005c112a025304a6826787f1107436185ea0e720e285290a1a94562aaa0428c21183e⟩,
⟨1447,0xd916a6f3a019e07883801a20c905f02ec14009604001840b00410180080022005,18,0x33b915107e402cc32583622d7605500411730187830143851848306231bcad215a6⟩,
⟨1452,0x35379d012503c81e20e807003681b00b104c821c1000790308160040011,40,0x161454846e10a1d2cd45d4c7e898580a5c6140c2785a72958505cbd5978e293a6080bbe100924f240107390a2b126e52905a48b4b16982d1057c8993001850d4a2b15551fac52e0b2f1842⟩,
⟨1231,0xd3767401e40da05882a013209004382000f2020,45,0x63725720294b6c02180c9661602970eec30a0613cbbe929c253a4a6c2d604cf308460f827c0b4b132652e0006143528ac3cd47390575070402e4216983030620350b2f071429482d105a60b492aaa24dc57c810a⟩,
⟨1272,0x69bb4d826707982a01000790348080022005,9,0x185730aa616042880d50ff00d8057c810a⟩,
⟨1231,0x69bb3a00da05882a013209004382000f2020,52,0x25763a4431b80ab014a3a6cb6c07f104306160064966e2d3a6108c1f04f80cb2192c91310bb1a3c52c0b4d96832cf638e42678575126e2d245a58b4c16882be400600d4085a60c0c18943528ac02e47eb14b82cbc1c50a52155502143cd47390382⟩,
⟨200,0x69bb3440db05882b81580a804c821c1000790340160040011,28,0x6d8020007e89d70c966108775983e0fe21fe0064055c13b624dc5a58b4415f2264ca5c165e0e285290aaa810a00183cd47390cff⟩,
⟨1397,0xd90e9bb4d99a206d82c415c0ac054026410e08003c8160040011,31,0x1384718065901fa61503258dae1dd6616041f084002e2507806a87f806c028ac5a58b4415f252e0b2f071429485554085000c1e6a39c8b2280c8⟩,
⟨1452,0x69bb3a00b1054026412008704001e40c0020,41,0x6591160192c81b0eeb0a5c5bfc3f8984f30b020e86c18d201ce824dc5a58b4415f2264ca5c165e0e28529079a8e722c8a0320c21183e0aea133c1c11456286a02e4aaa810a085a60c0c189193⟩,
⟨200,0x69bb3a00ba05882a013209004382000f2020,48,0x1221acc22316ce2da85bec325850730b0284c77610bc108220f842017800fe25254515893716922d1057c8993001838a87eb14b82cbc1c50a520f351ce40320c21183e0aea133c1c11456286a02e4aaa810a085a60c0c189193⟩,
⟨1469,0x4001fa0f1074036c1b00c905b8280132087,8,0x2c886080795127920083cd4b0d1645⟩,
⟨1447,0x3645a9bce806642000fd07883a01c00db06482f81780bb059028012c08804382000c205802080c0040011,17,0x15e11e364bc097705a72f8e6070bde92bb2f1c5dfcbbe977c00185868b229525⟩,
⟨1478,0xce8092843a0fd06d82f81780bb059024010e08001b80c004001d,14,0xb6996fa014a22c031b903c2576003021698303062196457c9525⟩,
⟨1447,0xdbe6c8b5379d012503f41e20e8070036c1920bb058826412008704001840b0020,37,0x149d21dc422cac015e72ce048cca9c164430365f10bde05c6246842f02d39525232624dca520b491698264c21698301fac52b03258eeb2970597879a8b4416962be4aaa9831⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1447,0x6df3645a9bce809281e20e8070036c1760b104c824010e08003c81840b0020,38,0x74789af24761ad445816ff1d2c169c1b5817630a828ac8ca119316983f58a560659128e0db0040042d306003f4006064b1dd63cd47390b4416962be4aaa9831126e52e04c9965e⟩,
⟨1447,0x6c8b4dd9d005882a013209004382000f2020,39,0x19dc223103630b014b871805a71c7824dc4c980d42c8a6108c1f057507045158a1a80b9085a60c08c985ac0c963bac06414b82cbc1c50a520f351ce4133c5a20b4b15f255540851831⟩,
⟨200,0x34dd9d005882a013209004382000f2020,37,0x677088c40d8c2c052e30a0613c2d3864b1dd60320c21183e0aea59142678382232624dc5a58b4415f2264ca5c165e0e2852902169830306250d4a2b00b92aaa042879a8e72⟩,
⟨898,0x3c81e20da06483041740b70588280132087,5,0x10042f004a70a4a9496⟩,
⟨1231,0xdd569bb3a00f206d02c4150099048021c0f2020,22,0x93c83201aa23480c280e741ce40d8049b8b442970597838a14a42aaa60c0c1880b9164a032057c810a⟩,
⟨1397,0x4001fe0fd07d03c81e20e806d03601920be05e02e016e0b20588280132087,12,0x2cd23f3ca9b17ab293a6080bc0177c201249e48020fd6⟩,
⟨1231,0x69bb3a00f206d02c4150099048021c0f2020,35,0x59a0a9b8fcf303a5eb0b05960a25364a6094d05752a4e3a5c74e84cf29580e087390b4916962d305a200d401723f58a5c165e0e285290aaa8b36166a032057c810a⟩,
⟨1397,0x3e01e60e00540180022005,6,0xc1f184201da36006c08e39⟩,
⟨1447,0x69b81c00ba05702b015007903000c0022005,7,0x3246940d83308460f8a0f07f1⟩,
⟨1452,0xd9109281c00a8038018009003c01d00e006002000e8044014005,23,0x25c4330c0d07ae2df0048827704fa02a013f171e2d9c5ae8b6a030208921fe0c1f18421a52360c07e8080⟩,
⟨200,0x1a6ece802c4150099048021c0f2020,55,0x48cc85e181b2ef84ae8688063701500294a9316d81d2e3a74c2c18500b58192c77594ac14c4169c267857514f82cd459b0b2501903cd47eb0e7417a839c81b00a2b126e2d245a58b4c16882be4a5c165e0e285290006042d306060c4715143528ac02e4aaa810a⟩,
⟨185,0xd3767401620a8048021c0f2020,69,0x154530465a04a9394cd1d38422c4f60e451b8c0a7c50a0e9614fc1ae435a985400601fc46c186b3308c21041360b4030a05d44b7e96bb2d646160c2116c92d905b14b65983e04262c4818080fc0b9216200641456286a38a805c842d306060c473a0e7206c028ac8ca1193126e2d3057c89932970597838a14a42aaa042800600d4⟩,
⟨200,0x1bd7ce889281e00e004c82400f20300148090040014,15,0x1b3c3d404d20ed0051042c8e742aaa28ac57c899329705978b7716ff⟩,
⟨671,0x6a6c49417807903c41c00da058826410e08003c8180052020,11,0x15784de083a1b062be4c21080a132652e0b2f0937⟩,
⟨1231,0x1b22d6469b42c00f207883a01c00da05c028013208704001e40c2020,8,0x19961c483851009253a39c8c21183e⟩,
⟨671,0x1babd3769b72ee0f107403681760b104c824010e08003c80a4040014,48,0x1e544c4ca9b92e030401af48c01279200829e83250ce209ca056050e876d099e0a7cc19183514562d245a58b4415f25cccba98fd61e6a39c84050daa100e52e03b616ee30b0264cb2f071429485554085093702e20030c21183e⟩,
⟨671,0xdd5e9bb3a20e8058826412008704001e4052020,45,0xda206d0056032c92d80d36192845b0eeb053e5260064042d00c0016c18106b30578201c1b01832306a28ac5a58b4415f252e0c21183e30705bfc3b616ee30b0264cb2f071429485554085093702e2003079a8e72⟩,
⟨1374,0x1bd7d6389281c007903000c0052005,17,0x4d200c036fc1670da4107434a06c1955514562be4a5c076c2ddc264cb2f0171⟩,
⟨185,0x69b81620a8048021c0f2020,28,0xcc0a7c15e0b250abc5bfcb77185816906108c1f07f6307002e406a000c1ce860c8c1a8af9126e264ca5c165e0e285290aaa810a⟩,
⟨185,0x34dc0b105402400f2020,33,0xb2510740af019196ee30b02d2016e183130840c08c18183e085860bc3ee0ec61d8802e4a5c09932cbc1c50a5209371ce80d80c1918352aaa28ac57c810a⟩,
⟨212,0x1bab133892817a08003c81a0060020,12,0x1362289835a953b150055545158af9132652e0b7f9858⟩,
⟨671,0x3643a6ece803c01600a804c821c10007903000c0040011,39,0x1afcab789ae268603503540d1f2f746108bc0183e038822cc06a96ff2db027bc70d89e2309e616057d871317a80d805158af9132652eca5c165e1e6a39c82ba800c210c55540850e74⟩,
⟨734,0x6eab643a6ecd103c41600a804c821c10007903000c0040011,37,0x69d24d44c20671064b0a925d40b7d855c00da2080b7582de06460c0806a87f8307c61086c18d7f1a4061401b00a2b15f2264ca5d94b82cbc17bc2ba800c210c55540850e74⟩,
⟨1478,0xdd5eb23537a6ece8092838010007883441920b0054028010e03a01800a0040011,23,0x54ec74b9341034a4cb83da067707b402cc61e0c05011e5698ad20c6f001852eca5c165e210c5554b5f1858⟩,
⟨1479,0x3757a6ed36e74049410007903c41d00da06482c01500a004c821c0c003a01800a0040011,20,0x1938339064012a017044a6094d10090b8c40145ea14bb297059786c30d84210c5554c21183e⟩,
⟨1480,0x3757ac8d37674049410007903c41d00d806a03241600a804c821c10003a01800a0040011,22,0x2e3107e2f743ca8bc01279116652e079a81c42dfe264cb6c183e01aa6160006165e210c555457c8360⟩,
⟨1658,0x33a024a0cf05002380ff06d828012008704000c004001d,17,0x1033266e18dc45800a50cb22be40060993085a60c0c1894c8297059788431555⟩,
⟨1479,0xd3767402000a804c824010e08003c8180060020,52,0x2f745e009a18fe02610192c33d178e218453202970ce20b9058682e394bb1fac52e079a8e721b0807104c996d80d665bfc2af184f1450360cc21183e01aa616016f165e06c028ac57c8e2a053e02e48c98575085a60c0c18800c210c55540850e74⟩,
⟨671,0x69bb3a00a804c824010e08003c8180060020,17,0x6b02ad855ac2e382de053e2be48c980b9132659788431555021410b4c181831⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨734,0x3757b7dd3767402000f006d02f01600a804c821c10007903080c0040011,42,0x5a0c6f112a1fdc8048a450cee213c6f89458297e4cb8354052e26824d0c94e90051ce452eca5c0e1b1b185af80e209932db01accb7f8a2b256a6108c1f00d530b00030b2f0af906c04218aaa810a⟩,
⟨734,0xd3767402000f0054026412008704001e4060020,45,0x64b1dd819e8bbf178e2f7043089a194c80a5c332067f82de017252ec7eb14b81e6a39c870d8e19232608680e216ff13265b6095a9842307c0354c2c0e0c1b180a7c216983030620030b2f0af906c04218aaa810a⟩,
⟨389,0x3757ac712504041e008703c81c0060029,9,0x85a030a39d057c800c2cbc4218aaa8e1b⟩,
⟨1479,0x3757b7dd63899c49410107902000f20680308164060020,9,0x6bd2ade26b8354155514562be44c994b8⟩,
⟨1480,0x17e04001fc0ec06e030816c082037,2,0x54509af⟩,
⟨1693,0x3757b7dda76c8b643ac712508742020f206d036014009904382000f206102c80c0040011,36,0x19e01c0458c8ced1d2e55bc74e85c81b94371876503f2011e31bc8048cd719b037c42e38ccb15f200304c994bb1fac52e0b2f10862aaa3cd473916be2e665d70bb11858⟩,
⟨324,0x69b73a024a08083c01b40a004c824010e08003c8184060020,34,0x6f8810e02881a74bbe08b3253a264ca5d94b82cbc10b4c1818311e6a39c870d8e1923265af8b7f97332ea661607060e14256a6108c1f10861b182d44aaa8af9⟩,
⟨324,0x69bb3a00f0054026412008704001e4060020,35,0x55bc74b852e0390332067f814405bc385095a9842307c071006a97532dfe5b60c2c0e191c18386c1b00af9232600304c9965e210c5554085042d306060c46c6029f⟩,
⟨734,0xd36099c22208002080e0060029012008002200a,8,0x6421ea0b7502b82d74264ca5c0302⟩,
⟨1693,0x358d9d012504402000f207883601920b0050026412008703080c0040008,31,0x4534965932e0c9619dc04003f201660a080478c3e18cc5ee883e978e2b7c6020be497802ef849e4802000c085a60c0c188fd6297059788431555⟩,
⟨1807,0x69b33a024a050826410006101c00c0052011,9,0x4490cb25bec2a488c115f25554c1885ef⟩,
⟨1826,0xdd56c844ce0f206d036415009904001e40820300148080022005,9,0xcf41c6033a8c2a0de810bc117c73a1850⟩,
⟨1372,0x99c10007903401600820300148080022005,2,0x2ae00d1⟩,
⟨1901,0x34d824a0a0038010003e01c00c005c020,5,0x6b5110221983598af9⟩,
⟨1693,0x3755ac6d3767402000f2054026412008704001e4060020,46,0xb7d876d0f500c8416296ed139e38cc6508e301426615041f084010bc157067f872219c41a7473a0e72232602e44c994b802880c0816f017100185978843155506c01c3c3fc183e30840a7c2169830306228ac57c810a⟩,
⟨1078,0x1baad6369bb3a0100054026412008704001e4060020,45,0x132e0cee4d0421b126a261014b432596fb2db231e403696ed2dd45ba04e90a080ab8117c0688dd409f0591471c869d0e1e1fe0c1f184206c028ac57c80b90018264ca5d94b82cbc4218aaa810a085a60c0c18829f⟩,
⟨1119,0xdd56c8758fa6c12504001e20a804c821c10007903080c0040011,16,0xe16332c6ea055c10821fe057c800c2cbc4218aaa8d8c30a038f4c2a1846⟩,
⟨1272,0x3645a6d07903c41d00e006c02e014009904382000f206102d80c0040011,19,0x1a01cd027e01045aecb898c052e605cb8ad315a418de133c8048e7200186120c1f0cff⟩,
⟨1693,0x1b22d63e9b73a024a07883a013208704001e40e406102c80c0040011,22,0x1b68659010003f42a488c109f0332c6570c9819c428ac57c800c297652e0b2f10862aaa60c42f7969d⟩,
⟨1372,0x1baad63899c10007903801600820300148080022005,2,0x2ae0841⟩,
⟨1803,0x33a024a0cf05e414008704001840b005002780c0040011,17,0xf49265c346433b83f20dfc02cc04797312d765d44ba8000c297059788431555⟩,
⟨1807,0x3645a6dce809282000f207883a01b40d8050026410e08003c81840b005002780c0040011,32,0x25964534997064b0cee0fc80aa00b3011e3014b5d95a42e6040242678af9001852ecc188fd6309060f8bc7177c2f745e008020e72297059788431555⟩,
⟨1272,0xda76c8b58fa6ed36e7402000e806c02a0140099048021c10007902c00c0050020,45,0xe96161c5ccc6e5870a1b5c41f86e10f2a0b7a586838789d70e1630f03ea907d2f1c6020be4977c09f049e48020af92328464c05c8993297652e0b2f10862aaa0428216983030623cd4739029f02886120b4e983e⟩,
⟨1803,0x3755ba9d63e9bb4db9a20bc84001e20e806d83401920c105b82c015009904382000c204101d00e006e0300140080022008,24,0x22245e241dc977d04fe4c587f0104e0c9659b832c94830d6a1af0018000c30906140b59174d2d765d40b7f1752⟩,
⟨1803,0x3755ba9d63e9bb4db9a212505e42000f1074036c1920b0054028013208704001840b003801800a0040011,35,0x50948a093412914443cbdd18062f125e00bbf977d1fc04898984064b06d8018002d870b0d661c28b7f17312ea45d4457c800c132652eca5c165e210c5554c28183e⟩,
⟨639,0x6b234da110080036c1920c105b82c014009d04c821c0c20370180080022008,13,0x27f13f60ee49a0910f2f745e24bc0177d1fc0489898414bb⟩,
⟨48,0x6b234dda6dce80928280110080036c1920b0054028013209004382000c203801800a0040008,20,0x2d6a0298018069b0d6a22c032c864b04fe2be4006099329705978216983030621acc8431555⟩,
⟨639,0xd646a6f4dd9fdce8092822010007903c41920b0050027413208703080e8060011,23,0x129005a0c05112a51a0522867728b052fc99713412f745e04bc0177c1fc04c2000614bb297059788431555⟩,
⟨48,0x3591a6ed36e7402f014008804001e40db054028013209004382000f205801800a0048020,42,0xaa04a417c636fc1c2973c143c1ed005309b111421a6c35a88b006d61964325827f00c0016c0180e720172003021698303062363014f8144307c1fdc4a394b8132659783598a2b15f24218aaa810a⟩,
⟨639,0x10007883a01b60d0064830416e0b00500274132087,15,0x50948a093412914443cbdd18062f125e00bbf977d1fc0489898414bb⟩,
⟨48,0x3645a6ed36e7402f014008003c81d00db054028013209004382000f205801800a0048020,28,0xd3622c005306590c9609fc38517302d7600c03598e7214562be405c800c132652e0b2f10862aaa0428216983030620510c24183e⟩,
⟨48,0x1baad3767402000a8050026412008704001e4060020,56,0x18f81c1072206600156135474b00a80cb203f410b064b04fe1c28b9896d32dfa5be8b7f803002ec251c3858cff253a13e051591940172264ca5c169d30a860f82ae069d08be570cc2311931ce438f4c280144086c363014f842d306060c4b2f10862aaa003057c810a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨48,0xdd569bb3a0100054026412008704001e4060020,55,0x31f03820e440cc03a582668176128e075c10b80ab0d140544b98974f2da6196407e86772dfa5becb7d16ff0a9249c046080300d3a60f822f95c330a838f4c2304361ce428ac57c9194232602e40060993297059788431555021410b4c1818310bde0a7c0a21850⟩,
⟨734,0x3753a6ed3603f81f80a804382000f207003080c0040011,37,0x89304fa2a4c0420da0058a0a9441f16ea2e7e5d7451286bc2df65be415d09ec135e1aa87210a7b05bc3a7074b030202e203543fc036014562be400609932cbc4218aaa810a⟩,
⟨1078,0x3753b4ed916b1c2f014007f03f010007903081680b004101b80c0040005,9,0xa7e143c1ad44f609af1d1e07204ef0a2b⟩,
⟨1119,0x375217907f03f00c204101c00dc060020,4,0x135e3a7035e1753⟩,
⟨48,0x6eab4dd9d0054026412008704001e4060020,41,0x16ff086c277822f8cff099e265c34e95c330a85a7471e9846308460f816f0b472ad855ac018184830a039c85158af92328464c0060993297652e0b2f10862aaa042821698303062363014f8144⟩,
⟨734,0xdd5e74049410007882f01600a004c821c1000790308164060020,35,0x37eca490a8f1be21a6451286770d9e27b0361132e153a3a749a093432f746020bc0177d24f240106710e7214562be44c994bb2970597884315552dfe5d4cbb11858⟩,
⟨1272,0x3757b22d36e68849410007882c0140099048021c1000790308160060020,37,0x16461d3a51e84d78d100d6a02ac05406590430192c13f870a099e5a74c240e72145600304c994bb297010b4c1816d82e666108c1f0df10da65978843155515f25d4cb7f9858⟩,
⟨1372,0x1babdbeeb1c49410007903681780b0050026410e08003c8160060020,11,0x4d0c802852e1ce42be44c994bb297059788431555⟩,
⟨1478,0x3757a9bd37674049410007983c41d00c905e02c01500a004e826410e03a01800a0040011,19,0x52282e313782f74601890397802efe5df47f01226297652e0b2f10862aaa5a64a58169f⟩,
⟨1478,0x1babd4de9bb3a024a08003cc1e20e806482c01500a004c824010e06101d00c0050020,19,0x51e8ad20d10015602a032c82180c961718b4d8af9085a60c010d183100185554b6c1858⟩,
⟨213,0x69bb3a0100054026412008704001e4060020,50,0x3258eec0cf45df8bc717b821844d0ca64055c0a5c1718425184f09f037c43698a1d05bc02e4a5d8fd629703cd4739014404340a7cba981c413265b6035996ff14566108c1f00d530b000c0216983030620030b2f10862aaa2be40850360⟩,
⟨48,0x34dd9d0054026412008704001e4060020,12,0xd6055b0ab580d50060051057c89932cbc4218aaa810a⟩,
⟨213,0x3757b22d6389282000bc058028013208704001e40b203b,7,0x295c6658ce2210c555479a8e72⟩,
⟨324,0x69bb3a010007802a013209004382000f2020,62,0x81d045b01e2588063d8eec1ba4589867f977e1b5c4014bdc18092f1c36fc65105032682430850f0a001c8a241806a81c404345d4cb9996ff2db02c80c2c0e14256a386c48a8e741456464c05c800c132652ec7eb14b82cbc4218aaa8f351ce423e04850af902146108c1f0496006010b4c181831⟩,
⟨671,0x3755a6dcd109282000f105d02c0140099048021c10007902c80f8076020,43,0x3a708bf9226133c192c622815d18785b4cbae8c052b4c5cb8b96973328d05df080484cf24f2401057c91940018264ca5d94b82cbc61206c1969d2b8661188c98e7219c433fc6659850210c5554c21183e⟩,
⟨671,0xdd569b73a024a08003c4160099048021c10007902c80ec062020,30,0x32803dc2e5c0eec34c16d30cc4181407e867702181524938029f199600302169830306217bc48c890512062be46c19850210c5554c21183e⟩,
⟨734,0x3645a6dcd109282000f107403681600a004c821c10007902c00c4040011,28,0x14004d0448313080c9602acb6995a42e5c402480284cf253a39c80060993297652e0b2f090315f261206c190862aaa5a74c21183e⟩,
⟨1272,0x6c8849410006482c014009d04c821c0b0031,14,0x9a097ba14005e004830fe026102be44c994bb297059788431555⟩,
⟨1372,0x3645a9bce8092823810007883241740b0050027013209004380f0076020,27,0x48c09a090bc2f765e04a3410c2265c03c40558af9297610b4c180fd62970597879a8d83210c5554b4e984201fa192cc18800c⟩,
⟨734,0xdd569b73a024a08003c41600a004c824010e08003c80ec062020,43,0x36cca418dbf1d2c13581b5870a02ec5cb8ba796d32da85b602ae008001fa192c27c02de14564650006042d306060c448c890315f225144c9965e1b066140843155530a8570cc231842307c464c739029f⟩,
⟨671,0x6eab4db9d012504001e20b004c824010e08003c80ec062020,40,0x1944135863a01760be45d3cb6c96d42da418000a8036a010003f433b854924e00b7814f98541b0638f4c2318501456464c006042d306060c42f7890315f225144c9965e210c5554c21183e⟩,
⟨734,0x1babce80928380100058028013808702680ec040011,19,0x4d04a9d932e1d2e0dd805680fd0c962be4a5d94b82cbc4218aaa98312db06160041000c⟩,
⟨734,0x3757b7dd646a6f3a024a08003c81e20e806c02e81600a004c821c10007901f00ec040011,36,0xc4a0f044e403d90d2a19dc74e932e26864d0498402de1878301483e97ba28d06020be497802ef849e48020e741ce42be44c994bb29705978843155530845b74bb11858⟩,
⟨1478,0x35eba6d07003681b20d606a02640c0048,7,0x32706400ce417046108c1f0d86⟩,
⟨1693,0x1a9b12504001e40f1074036c1600a004e826412008704001e40c0058,25,0x166b1ba459104dc81c7303845fcad315a42efa09fc7f012261ce42be40060993297652e0b2f0d83210c5554c210cff⟩,
⟨1693,0xdd5e9b73a024a08003c41740b0054028013209004382000f207003000f8076020,52,0x266e40cc74e978e0c3a37288610da4265c18dc2738376014a020007e864b0d3a17184de12a025304a6867102de1450613c6940d830aea361073a0bd414562be40060993085a60c0c188fd62970597884315551e6a39c8c21183e2db05d4cbb11858⟩,
⟨734,0x1babd4de74049410007882f01740b0050026410e08003c81c00c205901f00ec040011,16,0x14500b78663184f1910295c06a8c9819c428ac57c90862aaa3cd47391842⟩,
⟨1372,0x1b22d4de74049411c08003c41920b0050026412008702c00ec062020,7,0x13e02ae0919210c240caaa8af9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1803,0x1babd91eb1f3a024a0e004001e40e005e02c014008003c81840b003e,22,0x54786991b9419dc4f689b91d3a4cb89a193411ce852eca5c15552ec4613c4de09932cbc5d4cc2c0af9⟩,
⟨1807,0x1babd91ea6f3a024a08003c81e20bc05d02c014009904382000f206102c00f8078011,21,0x64b01563bb0a34177e2f765ee0bdb070b15f20030a5c165e210c5554c188f351ce46108b6c1858⟩,
⟨1826,0x67404940f306482f01500a004e826410e031,25,0x1114265c44f448b12072f125e08bc0977d2ef842ec7f0122629763f58a5c165e1e6a246457c90862aaa5a64b4d14b0⟩,
⟨324,0x34dd9d008002a013209004382000f2020,43,0x51e8ad20d10015602a010c064b0e445a6c3878df11378157016f021a0d3a0710ba996ff2db0616014f81441ce402e400609932cbc23e048c908612142414481955515f20428c1f0496006010b4c181831⟩,
⟨452,0x1ac712504041e00a804c824010e08003c81c0076031,37,0xdca1b5c2a3c6df89d61d3a2878ab78e451d2e24180e40a0c19905d88ba98b201346616070a12b51c32386c48a8e721456464c006099329705978843090516a02d1caaa8af9⟩,
⟨671,0x1b23d6384041e20e006081c0076037,2,0x4f189a0⟩,
⟨734,0x1b22d4de7404940fe07882f81780a004c821c10007902c80c4040011,33,0x39a2e2602085b4972e180a43bc38915a62b485670adf0916205c6038be48cff24f2332c6710e7415f20030a5c165e1e6a39c8c240d83210c5554b4e9842⟩,
⟨1372,0xdeb6ea4494101078821c10007903b01c80c205a02c00f807803b,21,0xa8818e85d740dd8a5c2ea45d38ba68e9c1d2c27805158af9001825144c9965e210c55acab61555⟩,
⟨48,0x1a6ece802a013209004382000f2020,58,0x6e509aa1b5c31f06df8ca21d1e287850701c82ec45d4c2ae0cff30a8133c7229846143e24184cb8cc505bc38f0b4e8d8330900a7cab6156b03882d1c5a80b5102886108c1f0903120a242847c0496006028ac57c9194232600304c994bb297059788431555021410b4c181831⟩,
⟨324,0x1b22cbb04001fa0f107403801b00c905b82a0140099048021c0d006002080c004000a,3,0xc802de9279⟩,
⟨324,0x3755b22d3765d82000f1054028013209004381f80f807903000c0052020,37,0x14cd2cde5640a9b948d30385918bdc97b72f7035449a181442a763a7074b16ee2b8403446bf8d201ce40d8057c9194232602e4a5d94b82cbc15d4216800c210c55540850e74⟩,
⟨324,0xd9169bb2ec0a8050026412008704081e4052020,39,0x141c85e02a62efc3790bdc0323268654ecb770e9d1d2e61600a20a2b0172264ca5d8fd62970597879a8e721d3e2c944890b36166a29f009690862aaa2be4085017100180c081b0042d⟩,
⟨324,0x3645a6ed366740150099048021c0f2020,29,0x16d406d416b0224808001fa19dc2a4927002882f50739036014560030843042d306060c42f78b2512242cb853e003015f2555408507f8⟩,
⟨324,0x1a6ed366740150099048021c0f2020,40,0x1cd431bc2a4827e01fa0210b5f04e630b056fc065185002880c080b887f81ce40d8051580b9297652e0b2f05ef1d3e244853e012d0aea2c940180af9085a60c0c18800c210c55540850e74⟩,
⟨734,0x1babd4de7404940f2058028013208704081e4040011,41,0x67722a802cc1f9161a1878023cbc710052f6e569863790c2268639a800614bb1fac52e0b2f0f351d3e24486c20e9d166c39acadf8d8330842c9409690861ce45af8c2c153b1d2e2cd457c9555⟩,
⟨800,0x6b235361100788344192030010007c022005,4,0x187802ccad30c6f⟩,
⟨48,0xd376740150099048021c0f2020,49,0x14cd211659acc02946e291e0c80688067703ae49c016f153b2db05af871895bf1d3a3a5cc2c0d281b062d00c21183e028815d46c2012d166a2cd84890b251d3e00c073a0e7215f2464c05c800c297059788431555021410b4c181831⟩,
⟨324,0x1bd6da705e02000f1074034016e0b0048021c10007903a0160070037,13,0x180529165334b40908b1d3837184f60a14143c39c88ca1193⟩,
⟨48,0x69bb3a00a8048021c0f2020,64,0x180a4c40252064b30381bf005418041a205228a3616791d2c36cc7210dbf14fc05102df82190e1461506f70df11b0661205a0184604d86140c21172f2ea25b4cc2c183e2d8e5b24b6316cb162409a018085c90b1000c02169830306239d0739036014562be48ca1193017200304c994b82cbc4218aaa810a⟩,
⟨200,0xdebe9bb3a20f0070024010007901800a4040005,21,0x60057803200b896ff0b0e04dc4c994b82cbc5554b659832306a10b406888591ce82be408516ee⟩,
⟨734,0x1a6e08003c015009004382000f2020,52,0xc9401ec936005b14ae0b4c5260ce21b5c332c6c1881b1c2e386c482890a11f4032095a8587085a0fe809b80d110b239c8c1918351456464c05c8993297005c4b6596d82ddc065cb2f185816906108c1f183815f2421873a07f600600030aaa810a⟩,
⟨873,0x3375977125085428011c04e0200074037018008002800c,7,0xda432c869b0c9422d8c190af9⟩,
⟨639,0x6c8b643ac8d3769b72ee1600a004702000f1058026410e08003c81980c8061018008002800c,27,0x1c28664027f19fe133c93603691b4e61547188da21c7839c8c1a8993297652e0b2f06b314562be48431555021436a8c21183e⟩,
⟨639,0x3757a6ece884001e20b004c824010e08003c80c0052020,50,0x68b09c426824d0c935126c1500192867104e502b0287471a8e341b4809fcc18042d00c0016c181080a0ed80af02af0360306460d45159193132652eca5c0171308460f8c1c16d82ddc5bfcb999753032e2be4b2f108630b00030aaa810a⟩,
⟨1231,0x6eaf58fa6ecbb840016009904382000f206001f00ec052020,42,0x936064a14ae0dc42b1053e00b654ec28c02d30a063a5c6710da4133226684de87711a5020e86c18bd4306460d4515899302e25b60b7716f72ea6065c57c965e210c61600061555021417bc79a8e72⟩,
⟨213,0x6eaf645ac7d3765dc2000b0050026410e08003c816407c03b,8,0x149803546659832306a4218aaa810a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨213,0x3757b22d90e9bb4db97708003c41600a004c821c10007901d80c4052020,45,0x7041c883a5c60284df18f826500ae84cc01fa05bc3250da71b4613e040f00d51ce460c8c1a8a2b02e25b60b999753032e61600060903128a264cb2f1086099e241457c955502146120c2a8e311c785a74c21183e⟩,
⟨213,0x1babd916c874dda6dcbb84001e20b004c821c10007901d80c4052020,37,0xc7805d019802f9005b09be130c300036a099203f433a864a24e049b006a8e3c306460d451589932cbc42180b8800c2db05b74c2c09033060133c4828af92aaa0428c21183e⟩,
⟨744,0x3757a6ecbb84001b00b0050026410e08003c816c07c03b,9,0xa57149860c8c1a90862aaa042879a8e72⟩,
⟨744,0x6eaf647a9bd3765dc2000f105d02c014009904382000f2064030816407c03b,49,0xe351b48271c5428d1613da3a749a09343261019280ae8c3c180a41f4a340a281992331817417ba2f005df0c0417c9200849e46710e741ce460c8c1a8a2b15f200304c994bb29705978843155502146108b6c176230b038a8c18184f⟩,
⟨1272,0xd9185e010007902c010406e029,3,0x287440e8a2b⟩,
⟨185,0x1a6e08002a013209004382000f2020,48,0x550016c268836a02b003f433a864a24e049b017404f801aa133cc18042d128a240c482891908e623e813f9832306a28ac8c980b9132605c4b6c1753032e5978c2c0b48308460f8c1c0af9210c39d03fb00300018555408502de⟩,
⟨213,0xd37674428012808c026012008704001e4052020,18,0x13405c90b0e10b423982bc00cc0d80c19183515f200304c994b82cbc4218aaa810a⟩,
⟨200,0xdd5e9bb3a2101070024010007901800a4040005,10,0x358156c2ad6032057c9555132659780851858⟩,
⟨185,0x69b815009004382000f2020,28,0x1996331414f81c41346242847d00c80172035400609932cbc1fd8b6596ee2dfe61605a41842307c60e057c90862aaa04280180e74⟩,
⟨48,0x34dc0a8048021c0f2020,17,0x55e12242c9405c985816906108c1f07f6307000c0843000c1ce82be4aaa810a⟩,
⟨185,0x69b84940f807002a010c08001c00c0040008,17,0x2bc2ddc0b70c2c14b813262d20b2f0af90fb86108c1f0ec6306260c0c178ec4⟩,
⟨200,0x34dd9d107081e4052020,7,0x559842c87141bb039d0aaa810a⟩,
⟨48,0x1a6e05402400f2020,29,0x32310745bb85929858132602e45a4165e019060c4c210302306060f8216182f12261f707630ec4006039d01b01832306a28ac57c810a⟩,
⟨200,0xdd509281e00e00648264120020,3,0x36307060713⟩,
⟨213,0x1ac610e87c039015808f04001e40f1074032416008703001740b203e010007c030011,8,0x7b230f81e2107d0ac6325c6710bd4⟩,
⟨213,0x6f5b755ba9d90eb1849410007882a410e08003c818006002000f8074030011,45,0x105b2a7636cc74b0dbf02ae13340bb094701aa35fc6c093e530a05e8083717c930104e4c9fb104a29704f50739036c010003f4b6c96f92e465bec68800a82da65be835a8a2b0d14264cb2f10862aaa003032c8af9⟩,
⟨213,0x1baad636740494100054826412008704001e4060020,45,0x148a2b48579c6038e9602ba085806a96d32df41ad432c864b1dd81a28bc018080cee5e9037313931fc441b89ea13f6019017bc5158af92328464c0060f381ce4264c82514b82cbc4218aaa842d306060c4c1f1842⟩,
⟨213,0xdd56b1b3a024a08002a412008704001e4060020,10,0x2e48b120b100354c1f184215f24218aaa9831⟩,
⟨343,0xdd56740494100054826412008704001e4060020,54,0x6df8a0b139e3a586658660042c0dcc05700a82da65bf8b7d16ff0d6a0db032c808001fa192c776068a2f00608033b97a427263f8883713d4256c28ac57c919427ca003079c0993209452e0b2f042d306060c46c190862aaa61409fe1854308c03547391193⟩,
⟨213,0x6eab3a024a08002a412008704001e4060020,44,0x2cf23a586d9948a1c8436fcc04014427261c289ea183e2e5e5d446f905d12d8e5b24b6585bc0b922c982c4015727f861506c18e3d308c035473a0e7214562be48ca119313264128a5c165e210c5554c189850⟩,
⟨343,0xdd56688494101054826412008704001e4060020,38,0x4d786b51d1e5bfc58709e006d8196404005070c9642f07760e452ad855ac66f8fe91fd003207eb0a2b23284f940060f381ce4264ca5c165e210c10b4c1814a416a22d1caaa8af9⟩,
⟨213,0x37559d012502a412008704001e4060020,21,0xdf23084286c4cb183e04262c482e4858802ae035473a0a2b15f2464c00609932cbc4218aaa9831⟩,
⟨343,0x11006c032417c0b805b82a414009904380c0040011,20,0x11e31bc1f910f3049041c89fc17a324805f24bc0177f2ef849d47fe0f38001e00308250fd6⟩,
⟨452,0x3757a6ccd109282000a9050026410e08003c80c0040011,37,0x637014a4af432589dc1dd64a70b4d10201ffc3ff46f886d319c4055ca5607fb16982d2c3730a2b15f2217c9f2800c1e7039c84c994b82cbc4218aaa96be2db05bfcba99858⟩,
⟨639,0x9282200c9054828013208702c80c0040011,10,0x5a6015719bc338857c93e5297059788431555⟩,
⟨270,0xce809282000f0054826412008704001e4060020,48,0xc9619e8775810e279e532081f852e1c3238746c604b51c622c744f112b51ce8464c9f28f382db05ccc50e8a2b2f203ff46f886d304fe5af8739175329706108c1f01c4116a264cb2f10862aaa5bfcc2c0af901aa10b4c181831⟩,
⟨270,0x6740494100054826412008704001e4060020,21,0x64b0cb23bb04580fe91fc44f500870f381ce452e0c1888b51326597884315552dfe616006a8af9⟩,
⟨270,0x33a024a054826412008704001e4060020,35,0x26bc74e86b52ade196410c064b1dd83fa458e94a4198a043850e86d304fe22d45158af900183ce07390993297059788431555085a60c0c1896be2dfe5d4cc2c00d5⟩,
⟨213,0x19d012502a412008704001e4060020,12,0xb92084c2c4010e2d96616006a983115f200308431555⟩,
⟨270,0x3755a9bcd103801820b7054826412008704001e40b2020,21,0x172e0e245b4c82b010c19fe332c66f0ce2001817bcc240d832d3a61409fb0e7227a84ad88c99842⟩,
⟨452,0x1c0080030816009a0410100074022005,2,0xaa04a4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨732,0x24a08003c81e20cd06482a4132087,18,0x81014ac297e59d0a34147e278e5e80837180827264f5082514b82cbc4218aaa93f6⟩,
⟨426,0x6eab4dc10004c824010e08003c8164060020,55,0x416c35d92fa1e560c80345042d20ac48a433a81aa19fe2d1485e810e19963378671183514562be48ca13e50018264c7eb18481b065fa09c993d420944fd877617802f4841b879c14b82cbc3f8816e169d30a04ad8843155523266108c1f183801aa00c00850e72⟩,
⟨734,0x66881c009c04802000c20580268104040005,4,0x38810b43259830⟩,
⟨744,0x1bd6da76c8b4dc14008003c412008704001e40b0050018008003e011,31,0x1c280a217302e9e5aecb5d00b410ca220453f06b50d6628ac00614b81b066108c1f183801aa4fd873913d400601a2857c89932cbc4218aaa810a⟩,
⟨1231,0x3645ac70b00380100058028013404001f,5,0xc120d2c1bf037a8d83⟩,
⟨744,0x6d3b645a6e08003c412008704001e40b004d018008003e011,15,0x5bf817417322e66133c2520d83210c5554c21183e30700354018010a⟩,
⟨426,0x3755a6e080026412008704001e4060020,42,0xb69815d2df4192845b042d05d019d416f01aa180a0b707f11832306a2be400609933090360cb4e985030a8611877617802f4841b895b1193308460f8c1c00d51e7039c801814b82cbc4218aaa810a⟩,
⟨426,0x1baad37026412008704001e4060020,37,0x4362dfe33fc4ef045f1fe0337cab6156b168e06a89ea13f630a85a746c192b6308c61407390a2b15f246508c993e50018264ca5c165e210c5554c21183e30700354018010a⟩,
⟨1233,0x1babcd109283f810007f82a413209004382000f20710340164060020,36,0x2c8c48cc5130fc513623f2c688044a202a43140eb8549168809fc216983014562be49f2800c1e7039c84c9904a0bde3f58b5f16d82dfe616067114c8297059788431555⟩,
⟨1452,0xd91e9bb34614007f83c81520a104c821c1000790340164060020,27,0x26646e106cf1e561a28b0d0675202a4a189380b44306a28ac57c93e51e70264c8250ce227f239c8a6414b82cbc4218aaa810a⟩,
⟨1233,0xd3704001e0099048021c1000790300164060020,40,0x21b45e8c7e5977f2ef840102d604d13040532086386a827f2386cc278afb1a3e2f5057c93e51e7039c84c9904a1fac52e0b2f16ff30b006a867112b5210c5554c21183e30700354018010a⟩,
⟨1452,0x19a212504702200c9054826412008702d8164060020,7,0x9fc216810c3060555400605ef⟩,
⟨639,0x1bd7d37674734624a06482a413208704001840b205001d00c0040011,12,0xcea49c0058827f306a2be400609932cbc4218aaa96be⟩,
⟨1469,0x33759a30b004781e40f007403801b00c905c02dc1520a004c824010e080030816c082037,21,0x675078a3d481f910ad049041c8bbf90002008003c00617c92fba31bc7900cff218e3f588250f38⟩,
⟨639,0x69b81e0099048021c1000790308164060020,47,0x22d8938126c0b7a10b413f85ac18de3c808638cff27f831ec70b8cae19303630c1a919327ca3ce0739099320943f58a5c165e2d7c5b60b6e97330d665bfcc2c01aa14562be467112b5210c5554c21183e30700354018010a⟩,
⟨1452,0x494101054826410e059,8,0x19bc2d1ca520af9297059788431555⟩,
⟨639,0x34dc0f004c824010e08003c8164060020,5,0x4d104fe16b0018010a⟩,
⟨639,0x1a6e04c824010e08003c8164060020,61,0x86f0d6a035c53d8df71d2e4f04b221572247e09084f883f2011e31bc83f0f2b218048a491a042d217a22d8bc0124030402d1893617a4218a431c7f10cdf20dc4f509fb027f0b583388c1a8a2b15f24f9479c0e72001e00304c9904a01aa00c07eb14b82cbc4218aaa810a2d7c5bfcc2c01aa⟩,
⟨1233,0x3757b22d36e68849410005f02f01520a004c821c10007902c00c0040011,29,0xa50c6e192c95e8eeb13b852b094e93cf02ae3f9c7fe93e500183ce0739099329705af8b6c0df10da65978843155515f25bfcba99858⟩,
⟨1233,0x37579a212504001e00a904c824010e08003c8160060020,54,0x6d98dbf278c1368c10015f1a20196407e93930430075c2a48b4424d81344216821a306039c882505ef2db0251c6f889e21ce805d870e8e31001853202970e191b182c7436996ff143a5d4cc2c0a2b23264ad4c21183e307003544c98af9297059788431555⟩,
⟨343,0xdd5ec874da24a08003c01520a004c821c10007902c00c0040011,47,0x55887098e9725dc53740e412bd204033fc4ee14ac253a4f3c5a5981d02ae3f9c7fe8e7227ca0030b5f0df113c439d070e8e31299014b870c8d8c163a1b4cb7f8a1d2ea6616051592b5308460f84c98af9297059788431555⟩,
⟨343,0x69b82000f004c824010e08003c80c0040011,49,0xdc6272e28508448a7e095a1ad4058868a0cea4e4c9380b4402ae39c8c1a800c209452e03598df11c3a38c42970e191b182c7436996ff143a5d4cc2c0a2b23264ad4c21183e307003544c9965e210c555457c84d104fe06a8018010a⟩,
⟨1233,0xdd5ec8449410007f83c81e00e8054828013208704001e40e0058,39,0x48ac965128424204af4af317a12a6a549ca908f0f26f8391074b8e13143c2c38a6e8e45204052b09e78b4b303a5f987f38ffd14562be49f28f381ce45d4cc2c14c8297059788431555⟩,
⟨343,0x34dc100078026412008704001e4060020,33,0x8b624e049b0268842d02ae60d46f8852e1c32363058e86d32dfe2874ba998581456464c13f81aa256a6108c1f183801aa00c04c9965e210c555457c810a⟩,
⟨343,0x1a6e078026412008704001e4060020,41,0x1c819fe3a5c7f8156f168e52900ab852e1c3238746c60e31163a4ad44f10e741ce4464c9f2800c13266108c1f183801aa00c050e8a2b1be21b4c13f965e210c555457c810a2dfe5d4cc2c01aa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1233,0x34dd9a204c824010e08003c8180060020,60,0x110a035c6da086f20b61ad468801c70cb2075c086064b27ca00302f796d827a810b445b0eec2f005e908370f382dfe60d47f10c0505b839c86c218551c622874ba9985814562d147fd94c80a5c613c6c18d80308460f8c1c00d5132600c0a5c165e210c33140ab81aa04fe2be4aaa810a⟩,
⟨1233,0x1a6e04c824010e08003c8180060020,50,0x74b8a7b279c1ad4190068a0cea1344297184f1b0636006c20a2b00186108c1f183801aa5af89c993d4209437c43699753085a22d877617802f4841b879c0e7229705bfcc2c09932cbc60d457c8fe2198a06a813f803002ae4218aaa810a⟩,
⟨1469,0x1bab08003c41d00c906082dc1520a004c824010e06102080e0060020,24,0x2254569088e948a245a1b08a1290bc1fcc3fec9f28fd62f4460209c993d420945da8bd08eec2f005e908370f38⟩,
⟨1658,0x1a9bcd1038019809c04802000c20580208080022005,4,0x15e301432582de⟩,
⟨343,0xd37026412008704001e4060020,56,0x1e365868a41902e18de1af4058868a0cea19e816e1240168c16f4268842d116c3bb0bc017c92f823f88bd217a02726331483713d402ae37c4369827f0d665d4cb7f985803543f58c1a8a2b15f24f940060f381ce4264c82514b82cbc4218aaa983e30700354018010a⟩,
⟨426,0xdebed43647a6ece883a01620a6044021c10007903881a00b2030014008003e011,34,0xbe4139e21e637ec637908b07980f5c05e8dc70f6039143dc09e6165a220436786b50d1439c8c1e8a2b15f200304c9965e210c55540850ce22d7c5bfcba31753⟩,
⟨639,0xd646a6c49411007f83a01780bb05602a414009f04e824011008703880c0040011,17,0x4a7011e30f01f9103a229a42b096613e500184128a640fd8297059788431555⟩,
⟨426,0x1bd7d91e9b82000ff05e028012008704001e40e20680300164060020,57,0xbe12e4e0e280b901a62d98325c4378091015002b832c844a010004042a4027f0cea06a89e813b9207e217c0060f3813264128a5c165e0b1010b42c385c9306460d40ab8d8427f239c8c2a8e311b0034a0c21183e3070035401816be2db01accb7f8a2b15f24218aaa810a⟩,
⟨639,0x1babd91eb234dc0f2050827412008704001e40e40710340164060020,54,0x81a8c6f20f2301405e8dc2036821944cc8b2d1102411836786b50d7e1a2833a92ff1ce8464c0060993307c60e006a8ce20b1010b42c385c9306460d40ab98551c625af8ba306b32dfe616051590dd16882be482514b82cbc4218aaa810a27f23ce07390030⟩,
⟨145,0x69b82000f0048021c1000790300164060020,55,0x5cacb688be1071405c80d30091192e21bc34d80a8015c196422500800a9a04042a4027f03541accb7f96d80d506160c2780d41a501c4c57d8d1f1b002be86c20bd41ce428ac00609932cbc6108c1f183801aa00c021685870b924218aaa8af9021460c8c1a8157⟩,
⟨426,0x690b3a2140070030416208003881840b604101c00dc060028010007c022005,12,0x78a5cc0b6c96bb2d700f5c05a87b811021ad434504a9⟩,
⟨639,0x1ac8d4d83a01c00be05e02ec1700ac054829814009f04e825812008804382000e2068030816c0ac04802080c0040011,25,0x3d004762f686240701118c5cc0ba217022e305aecb5e16b81878023c68c8f5207e440cc8a690ac2598003c00604a9⟩,
⟨269,0x369dac8d3705001620a0048021c10007903881a00c205b02b00c0040018,53,0x22a1b5c023c463010d2d6a5aecba196d6128c0298057044a0a9009fc7ec067503542f50c1e8a2b10be4f9479c000f0018264c82514b82cbc4218c1f18380b1012a42168587306460d40ab93fc1ce4464c5a58b4c15f24ee453113d02aaa0354018010a⟩,
⟨269,0xda76b234dc0b1050024010e08003c81c40d006102d8164060020,44,0x27b841186d98c051d2c2220443088b0f7037dc05e88e02d765d0cb7e16ff021a60f48ca085f00184128a5c165e307c60e006a8ce2195c12a421685870b924218aaa8af9021460c8c1a815727f839c80181193⟩,
⟨426,0x34dc14008003a01600a004f024010e08003c81c80e20680308164060020,33,0xb2213d80d4474e06cf207e02c434513080cea15341b011940018264ca5c165e01aa00c02c404a9085a161c2e49832306a055c3598a2b15f24218aaa810a⟩,
⟨639,0x69bb3a224a10e87002000b8058028013e087,12,0x1ea2453ca27152226104d047ec132e297059788431555⟩,
⟨269,0x369dac8d3704001e40a0048021c10007903901c40d006102d8164060020,41,0x103f26103a702a409b3015c5d3cb6996fb2df45be4b7f81aa04fe5e809e190e4021a46509f2800c1e70264ca5c165e01aa10b42c385c9210c555457c810a306460d40ab8cae27f839c80181193⟩,
⟨426,0x1a6ece885001c008003881840b604101d00e006e030010007c022005,12,0x78a5cc0b6c96bb2d700f5c05a886511021ad434504a9⟩,
⟨849,0x6d3b643a6ece889282800a104c021c10007103401840b60380180080030011,31,0x8a86d7008f118c22201c281722d6a5aecba1886f014c196422500800a904bfc33a81aa0d6660c8c1a8af9001e00304c9965e210c55542c404a9⟩,
⟨269,0x6eab4dc100078024010e08003c8164060020,60,0x180a3050ad1070118781a601f0067525fe152004780ae2e625aecb6996fd2df85be81a89041168804349fe0cff09526150665969d309038306f90e3d308c614073a0e721456464c006104a29705978c21183e307003540180ce20b1010b42c385c9210c555457c810a306460d40ab8091⟩,
⟨849,0x6eaf643ac8d3767441e40f007003601920c105b82a413a08704001c80c205b02080e8070037018008003e011,33,0x107f2c105f1070994ac206a3c749ef17b027a02d306028f2020ac41185c304ad094831bc35e81aa01621a285ea13e500183ce0825183e30705bfcc2c0cff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨965,0x6eaf645a6e07482f817609a048021c1000790308164060020,43,0x549c74b86a825800300b380b9b1c1c4fd09fa8df117a839c88c989931c625a7471e13080a9002b86659842307c60e006a8030085a161c00616d830b060c8c1a85c915f2055ca5614b82cbc4218aaa810a⟩,
⟨1233,0x3536110078027c11e08703080c0040011,5,0x4ad011e3d481f9000c⟩,
⟨965,0x6eaf645a6e058828013e090047021c1000790308164060020,36,0x21580f148a892cc27a04ee49f28f381ce441289840548015c332cc21183e30700354018042d0b0e0030b6c1858306460d42e48af902ae4cb87ec14b82cbc4218aaa810a⟩,
⟨849,0xd9169b82000f0050024010e08003c8164060020,46,0x9a093c3078a1344997067506a24c202a400ae19965a7471e18481ce4464c9f2800c132652e0b2f1842307c60e006a803019c4162021685870b9260c8c1a815701225af8b6c06b32dfe61600868a2b15f24218aaa810a⟩,
⟨965,0x2000fd078032417c0bc05d82e01580a9053028013e09d04b024011c088,7,0x4fe0a1490ac2f245e3c8a892cc⟩,
⟨1469,0x358f9a4125047022009c04c01580a805001d00e006002000f0060022005,9,0x6402b009f81b38659010004042a40af9⟩,
⟨965,0x34dd9d108003f41e00c906082f81620a9053028013e09d04b024011c088,5,0x3c527a04ee49f2953b⟩,
⟨849,0x69b82000f0050024010e08003c8164060020,52,0x2d344f0c77c1341078a16f47ec132e2a7619d41f90e970162023c06004a91c360d449f2800c1e7039c84c9904a29705978c21183e307003540180588085a161c2e49832306a055c64c0cae01225af8b6c06b32dfe61600868a2b15f24218aaa810a⟩,
⟨1658,0xd90ea6c1e00d806482dc1600a904381840a2011,12,0x21d243909fe169d2112385c70d84ad095231bc79c1842⟩,
⟨145,0x34dc100078024010e08003c8164060020,40,0x25fe16f433a80b10cf42d101a886b32dfe5b60b5f1858021a32b864c00911ce428ac8c9800c132652e0b2f1842307c60e006a803019c4162021685870b924218aaa8af9021460c8c1a8157⟩,
⟨269,0x1b21d6389282020f007002601000790300164060020,19,0x55bc35406bf309e26b83898afb1a3e360057d0e7417a839c8aaa8a2b15f2264ca5c165e⟩,
⟨839,0x1bd6d9169b8220101078034412008704001e40e2068030816c0ac050018008003e011,35,0xd1c44086882e5a1a9474e07012ade304835c0c052b4430f005a00b31ce40d80515919423260030c21183e3070035401818480d142be44c9965e210c55540850698⟩,
⟨426,0x34dd9d1125050010e08003881840b6038018008003e011,8,0x3541acc57c800c132659788431555⟩,
⟨426,0x6c8b4dc101078034412008704001e40e2068030816c0ac050018008003e011,10,0xb5d83472df85bfc0d50a2b15f20354018010a⟩,
⟨839,0x3755ac7118088443a1d008083c01c00da06c03441920be05b82c01520a004f824011c087,30,0xaec921221804dc0b0e165a26f85834af411922cdc55c884510891d9408f87a48f38001e0030825169d30a04ff0c2a184623265e38bf48fd8⟩,
⟨426,0x3755a6e078024010e08003c8164060020,53,0x10ad1ea43d581a3867503545f70be410762f4a5e90bd097a027f833fc8319854199638306f9184630a039d09f28f380b102d445a38cae0cf40434c2114a4012210b42c385c915f260c8c1a815719c460f8c1c00d5297059788431555021400c08c98e72⟩,
⟨839,0xbf05801c008003f81e40c205b028010406e020,5,0xcee0e02271c67789ec⟩,
⟨849,0x375624a0808380100079030816c0a0020,17,0xcf00e022c646768e421d2e55bc74e834715f255544c9965e2e665d70bb11858⟩,
⟨145,0x1a6e078024010e08003c8164060020,60,0x1a323d244e2178e2ade38d4bd00e971bb8336086e80c00b8e4fe470d984f198c332c1a8867501620fc8359808f2dfe5af8c2c01aa0cf404345a38b5129480244515919300183ce07390993209452e0b2f1842307c60e006a803019c4162021685870b924218aaa8af9021460c8c1a8157⟩,
⟨269,0x46010007903c41b00d006482c0152087,7,0x3ca483a907e29143ce09fb1808⟩,
⟨426,0x1b23d6469bb3a39a310e84001e40f106c03241700b705802a410e04101d00c0040011,37,0x13c12cfa3a5c6fb966b2ae4221c06b8eca047c21947ec03da07e419d4602808f06405690637810d187841f4c1a8f38001e0030c1f18382f9260209c993f620945af8c2c1850⟩,
⟨1469,0x69bb3a39a312503c41b00c9054821c10006001c00c0040011,24,0xd6055b0ab581aa0d665bfcc2c18501b0636006c20af927ca264cc21183e30704f50bd0106e297059788431555⟩,
⟨1693,0x1b22d4d88c043a10007883801600a904382000f206102c80c0040011,24,0xd00e6813f16bb2e260208b98172e180a1c48ad20c6f021a41f4665969d30900030c210ce227ec39c8be49808⟩,
⟨1701,0x1babd37674446010007883601920b0054821c10006102080e8070037018008003e011,16,0x2afe579c843907520fc522863786bd01621a2800613f62f825f24c041858⟩,
⟨1693,0x1a6e080024010e08003c8164060020,47,0x43c0d512ff248009fc7ec132e0cea1a9435996ff30b0614034e93e50018264cc1f183827264fd882513d42f405ee4bd1906e297059782de8091085a161cc1918350b101724843155502ae338806a803014562be40850e72⟩,
⟨145,0xd37024010e08003c8164060020,43,0x1aa8b7f0e9c1d2c5cc8b998712208a33fc665969d30906140358156c2ad61a742de8091085a16202c385c919c439c8c19183514562be48ca0993209452e0b2f10862aaa6108c1f183801aa00c00850157⟩,
⟨1007,0x1a6ece885c02c014008804381c008003881a00c205802080e80700370180080022005,12,0xd141ad4114888107de219404788c60dfc02f4254800f⟩,
⟨1693,0x6b2353621904f823c10e07101f00c005e026,5,0x8a918780f2c7a903f2⟩,
⟨873,0x3755a6e08003c012008704001e4060020,72,0x26824f0c1e2869d10ca220497f93080d6a1af01b4853c0a6a016c25c026801f83f60997058702d010b41f786b32dfc5cc4b5d97432da65ac8ba917512ea05d38ba689c0137461507060df2308c0d80c191835145646508c993e500183ce082514b802ae61205900af91ce438f0b4e89e21ce8264cb2f10862aaa0244c21183e30700354018010a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨956,0x1babd90e9bb3a20f005f02f01760a604382000f2058018008003e011,48,0x258018dc9cb83bc2a4e0f5c6e305400a5c219450a0a1e2112385c70c888114fc12b425486b50d7a02c4345000c164039c8b4e89e21ce8264cc21183e30705b743598a2b1be21b4cba98af92dfe6160a5614b82cbc4218aaa810a⟩,
⟨965,0x1babd90ea6c4940f0053028013e08804382000f205802880c0040011,26,0xbc8903a048214b88448e19095a12a4007800c2d3a61087ec14b809a25af8c2c0b2013c439d04c9965e15f24218aaa8e72⟩,
⟨956,0x6eaf4dc0f0058824010e08003c80c0040011,48,0x20e40900bd1179008aa3d2468c86fe078a13447ec067507784f405a20b4c169660d48c993e51e70003c006104a29702c80739169d13c439d04c9965e210c5554c21183e3070035401816be2e662c44b65985802ae2be40850091⟩,
⟨1693,0x6eaf643a6ece888c01e00a604382000f2058018008003e011,36,0x272e37182970a142112385c70c8a7e095a12a435a80b10d140030a5c0b201ce45a744f10e7413266108c1f18380d6628ac6f886d32ea65978843155515f20428b7f9858⟩,
⟨956,0x34dc100078024010e08003c80c0040011,63,0x19801b380a80cb2020022d81010a90422497f823e04fe13447ec06750d3a5e809c990dd27860ef004f9832306a464c9f28f38001e003082514b8164039c871e169d13c439d04c99842307c60e006a80302d7c5b60b998b112d96055c3598a2b1be21b4cba9965e210c555457c810a2dfe61601b48091⟩,
⟨873,0x1a6e08003c012008704001e4060020,20,0x97603f02c3842d07785d4cb7f96cb30b00da4c19183515f20030b2f10862aaa04280ab8091⟩,
⟨956,0x1baad3703c012008704001e4060020,71,0xf2c11308ad150c219474e08812ade1ad426e05370a7814d42a004b8065a03f034d858702d010b41f786b32dfc5cc4b5d97432d645d74ba917512ea05d38ba697531380286cc2a0e0c1be461181b01832306a28ac8ca18513098464c007800c2970055c5900af91ce45a744f10e7413265978843155501226108c1f183801aa00c00850369⟩,
⟨965,0x6eaf643a6ece8e68c46019e07802f814c0a0044021c10007902c00c0040011,24,0x1a321bf87a483c509a219d434e9835297060f8c1c0b2013c439d04c9965e15f24218aaa810a1ce45af8b999858⟩,
⟨873,0xd3703c012008704001e4060020,38,0x25d80fc0b0e10b41e2978e2f404e4c86e8df10da62c44ba996ff2d9661601de0b4716a252901b49832306a2be48c9800c1e7039c882514b82cbc4218aaa80d5006004280ab8091⟩,
⟨956,0x6eab4dd9a2080024010e08003c80c0040011,51,0x28c35a95f514fc30f00a2148b05161c28359972f2ea25bf4b5d96c72d925b20b65830103ac16201b00a2b15f24650006099302ae0244c04139327ec4128a5c165e27a80da473918481b066140843155530a86118c21183e30700354018010a⟩,
⟨744,0x6eab4dc10004f024010e08003c80c0040011,46,0x4786bb07c010e425315e718785228a3c95a4180a0ba03450675306a28ac57c91940018264c0ab809130104e4c9fb104a297059789ea03691ce461206c190862aaa5a74c281854308c6108c1f183801aa00c008503bc⟩,
⟨956,0x2000f207883341920c105b82a413e087,14,0x81d94ac2ce851a0a3f13c730104e4c9fb104a27a85eacbd0106e⟩,
⟨744,0x3755a6e080024010e08003c80c0040011,45,0x16bb2d900a0804e83010c9415200e20082094830141de12ff04fe0ba01b01832306a28ac57c93e50018055c04893d42f405ee4bd1906e06d252e0b2f0e723090360c84315552d3a6140c21183e30700354018010a⟩,
⟨965,0x3755a6e080027812008704001e4060020,44,0x2881c2853f172f2ea203bcb6396c92d961a2829d01680cea28ac57c899329705978843009127ec39c89ea03692aaa614071e9854308c6108c1f183801aa00c0085183001f8161c21682e8306460d40ab800c⟩,
⟨744,0x1baad37040012008704001e4060020,47,0x12ecb7e96c72dac5b501b6015d0110301420203bc04fe1a6c1e280fc0b0e10b41741832306a2be49f2800c1326055c04893d42f405ee4bd1906e06d252e0b2f0e723090360c84315552d3a6140c21183e30700354018010a⟩,
⟨876,0x4ce1780a00478100079030816c0b0041018008003e01a,9,0xa1e0a8029f828506b50d301a285158993⟩,
⟨965,0x10e833c1920a604f8258110087,5,0x23e1ea44224007800c⟩,
⟨744,0xdd569b812008704001e4060020,55,0x271c4f60e8f19da33b83828c4518780f147ec067506d8186021b17622dfe5b7458889de08be26584cb956c2ad60ba0c2a0d8330906118c28183514562be48ca119300183ce04c9904a308460f8c1c00d502ae0244bd0106e06d252e0b2f10862aaa04280180e72⟩,
⟨971,0xdd5edfb647ac8d4d87c01fe0f1074032416008002080e006e030010007c022005,9,0xe9714f6523c35a83200d145af8b7f9858⟩,
⟨971,0x6eaf4dd9d1cd183c415209804382000f206002c00c0040011,54,0x1b381530cb202082a40101180a4bfc1de027f0cea0f2c65b009f0b7a60c8c1a93e500185e80c04139327ec41289ea17b92f4641b8a5c0e72198a5b2cb6c06b32dfe36107188a1d2ea66160515852e309e360c6c01842307c60e04c9965e210c555457c810a⟩,
⟨1007,0x13385e028011804001e40b00410180080032005,2,0x25d80fc⟩,
⟨177,0x1bd7d3767443e010007883a016008704001e40c2058018008003e011,24,0x7980f5c3d80dfb10ca2878a45888114fc31bc35a80b10d1400304c9965e2ea61accb7f8a2b15f24218aaa810a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨145,0x69b812008704001e4060020,50,0xe20c050a90043c1de12ff248009fc7ec132e0cea02c41e5842d0b0e0fbc58897532dfe5b2c662985805d05ee4c0417a32f404e4c83713d427ec0da40488157307c60e006a8e72306460d457c93e500184128a5c165e210c55540850030⟩,
⟨177,0x37559a412503c01c00c904800c4040018,6,0x216848e0b0e38300640af9⟩,
⟨213,0x6eaf643a9b078038017c0b805b82a413208704001e40b204101b80c4040011,16,0x1d3a40541a38cff0cf4332c5900e1b091c39c849b8ce22e665d88c2c1842⟩,
⟨343,0x1ac7d3767442f011e07802a413208704001e40c0059018808003e01d,40,0xbe232b463d86000e1a23dc7188e1b141234a057d8d1f17a828ac4c985ac168a391486010bd1dfc4fdc92010c512324f946710f381ce43f588250b4619bc52e0b2f10862aaa2be40850937⟩,
⟨213,0x1a6e078026412008704001e40b2020,42,0x63d814f195c32600ab86750c9460c0216843101aa6108c1f09ee24e02d189360cde23264f94018000c132652e0b2f093712065b60b6e96ff2ea6616005885c915f202448431555021460c8c1a8e72⟩,
⟨213,0xd3703c012008704001e40b2020,41,0x701127624f463e18420cf432b864c183e15f4386cc1c048e128a60c421685500b10161c06a973330b002c45ea0e72306460d48c98030132652e0b2f0937120a024467105c9210c555457c810a⟩,
⟨343,0x6c884940ce066028413c09c048021c0c005902801200700310100060028011,40,0x9b6339c03206950ac63a2013c056507820f102fa16bb2e465d50b6c86002daa5b50b6903d90a9203c44a2867730621218c1c0082307c30f860398421b0600304c9965e210c241457c9555⟩,
⟨452,0x1a6c125028413c09c048021c10006102b01500a00310100060028011,22,0x63a0e350ca017d0b9706002da65b482a480f1128a19dcc188486307000304c9965e210c241457c9555⟩,
⟨270,0x3755a6e04c824010e08003c8164040011,67,0x1a2074e1733090a535437a0675306232006658c3c180a0438c21183e038832b864c015717a860d45159194132624142e4984b30906140776127005b8141c91490c0217a3be87eb0b4620fa5f247808f3812322be49f297a020dc31bc08685ac26ba3378671139327ec035482514b82cbc4218aaa810a126e02440180e72⟩,
⟨270,0x1baad37026412008704001e40b2020,49,0x17322dae1bd00ae8d83199630f06029842307c1928c1c042d0862043883e82dc26ba3bb02d60cde306460d40060ce21df43c0479c091915f24f94bd0106e2f924e4c9fb00d5209452e0b2f10862aaa04280180937012239c8c241850⟩,
⟨270,0xdd569b812008704001e40b2020,52,0x10ec07901cd839a14a85ce8b89975717ae3050041172e1878301438915a62b4831bc8228cff1b06332cb4e9842307c60e04401831085a15402c40587021c6120c280e72306460d4006104a29705978018009119c41724843155515f2042871500d5⟩,
⟨343,0x33a011e08e030414209e04e02400e4059027813407c03c01700b004001800a0044014005,11,0x31dc1e2015306980f642a4810c06ec19dcc188082⟩,
⟨452,0x37579a212504001e20e505802a41420990438134030011,13,0x105b1d2e344005681d70a924f9400616d830b02d1457c9555⟩,
⟨343,0x34dc099048021c1000790300164040011,84,0xe1a335c63804da0ee601901e2027807b219d40e20945090a055c0410e31187830146940d831b0860d41b00a2b0018241448185c92d7c5b745a292700a0e41f4be48f01308460f84f709932dfe5b60c2c010e18de04349c988ae282e448889502dc0b583bb0bb517a11e5648a485e8efa27ec49005a30cde126e4f948250fd619c43ce0bd0106e01aa52e0b2f00301ce42464843155508f0024457c810a⟩,
⟨744,0x6c8b53616007883801a208003c81840b2020,5,0x712199661207391842⟩,
⟨873,0xdd5eb235361fc08003c41ca0e00670330178080030814004001f,7,0x1c0434a0c1718783014b999858⟩,
⟨343,0x1a6e04c824010e08003c8164040011,59,0x15b064403690cea15240558c9802ae60d400609030b9260805a29270307c27b84c996ff2db061600870f2b2452391486010bd1df40b7083e97c91e023ce048c8c6f021a49005a30cde15f24f94bd0106e1fac16b0671139327ec035482514b82cbc4218aaa810a126e02440180e72⟩,
⟨956,0x6eaf53624a0fe04001e20e506a033010e060018808003a014,19,0x3a5cb22065f19c8324c1ba837102a602206028d8400184218481955515f25b60c2c1842⟩,
⟨343,0xd37026412008704001e40b2020,59,0x33241b48650077819d43251830085a055c637907d021a0b70795983e248048a428389ee24e02d185a290bd1dd816b066f0fd6306460d44c98ce21df43c0479c091915f24f94bd0106e2f9260809c993f601aa4128a5c165e210c55540850030126e024473916d82dfe5cccc2c010e⟩,
⟨956,0x1a6e050024010e08003c81800b2020,76,0xe1c335c638134309b41dcc984006000c815201e20278088a0f8033a827f1456241448197b92f465af8b6e9858021c25147188d2818de043461e107d2f924e4c8250ce201043014a338d802f4041b8a5c09a01b06154071518421326597878093f601aa3ce048c893701224f940180e721b0860f8c1c18310b100030216858702ae60c8c1a85c9210c555457c810a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨971,0x1a6e04f024010e08003c81800b2020,73,0x54a0e1c335c63804da0ee6018003203c404f00f8033a8a2b120a240cb5f16dd30b004384a28e311a5031bc0868c3c20fa5f249c9904a19c4020860294671b005e8083714b81340360c2a80e2a3084264cb2f0f0127ec035479c0919126e02449f280301ce43610c1f183830621620006042d0b0e055cc1918350b9242185a28b460778555457c810a⟩,
⟨511,0xd37024010e08003c81800b2020,67,0x7fc2738dbf1b68416c8230e971a2002b4054054802024bfc1e58b45077861546028e3128ce26806940d831b003610515800c1326240c6710e2a1e023ce048c93e52f4041b8c10139327ec035482514b82cbc00c049b8e722db061600870550012210b42c39832306a6108c1f1838306216200ab85c9210c555457c810a⟩,
⟨744,0x69b82000f2050027812008704001e40b2020,72,0x263059ac74b8d101d9429704e4070122cc3a7468b145813ea4d0c9a08e7413266080bb717b92f465d882a8184220fa5f247808f3827ca31bcc2782e8021a3388b9993080a9002aca34091927264fd882509372f4041b8a5c165e006039c806a81ff2db06160087183e307060c42c40903012200302168587306460d42e4908615f2055caaa810a⟩,
⟨873,0x1babd6466e84ce2300d484001e40f107003601a20ce066032417c0bc054827813009004382000c204101f00ec040018,35,0x2710a628625263e0f042a0161a07c010dc34a0f2820f259a861e03691e70264ca5c13f62f825f24bf69820304c5b74c2c042d0b0e60c8c1f1838306231bc33a8588⟩,
⟨744,0x34dc100079027812008704001e40b2020,57,0xe9d1344152c6440369168c0ba033a8bd4132624142a80c98021a41f4be48ce21e023ce09f293080a9002aca34091927264fd882509372f4041b8a5c165e006039c806a81ff2db06160087183e307060c42c40903012200302168587306460d42e4908615f2055caaa810a⟩,
⟨744,0x1a6e08003c812008704001e40b2020,42,0x97f827f05d01520055946827ca003048c890327264fd8825093701225e80bdc97a320dc0354a5c165e006039c8b6c1858021c10b42c39832306a60f8c1c18310b10055c2e490862aaa2be408501ff⟩,
⟨873,0x37afa9b0e407101e60e8070022010e08003c81840b203e01d80c8040011,13,0x4a618781c04844893b127a43d8663169f1ce43388b999842⟩,
⟨213,0x69b812008704001e40b2020,42,0x66589a0134e0ba01b481ff308460f8c1c0945306210b42a805880b0e055cc2c010e2f925f049c993f61c5403542e49832306a3ce07390993209452e0b2f1086006024dc48289030122555457c810a⟩,
⟨270,0x7803801000790300160082037,5,0xafb13c439d05ea0e72⟩,
⟨343,0x6d3b4d824a08003c4152099048021c10007902c00c4040011,48,0x2a6e3a586d98e421b7e3a2026b05f402ec5b50b69060009322d1407886770dcc24cc7f10a2b2328464c482890330404e4c9fb104a128a12184c980fd0c9660c4c1c0eec1df424dc48c8af927ca3ce073914b82cbc4218aaa800c⟩,
⟨511,0x1baa12502a413209004382000f206002c00c4040011,50,0xba904d9143c05dc6df8db32cea5880722900a1fd055b05a38b5102ae03f4325894530621218c1c183e1afe61086c08d8330a039d051591930018240cc07139327ec41287760efa021c264c49b891915f24f9479c0e72297059788431555⟩,
⟨744,0x6eaf5362670cc04001e20e006603041600a9050026411808704001e40c0058,24,0x223a51249169425038e42f07f30ffb19ea4f940060f3813265e84bd1106e303460809c993f6209439c87eb14b8⟩,
⟨452,0x37579a212502c01520a104e026412008704001e40c005802680f0040011,32,0x143c27506df8c701b68054c0e2010c0c9600302f796d81b0661547188d80308460f83730cc5021c264cb2f0f381ce44218aaa8a1d2ea661605158af9⟩,
⟨873,0xfe077035219808003f41e40f107003601980c905e02e01600a904e026412c087,8,0x25f4416cb220f2b245242f479c13f6⟩,
⟨956,0x1b230f806a433010007e83c81e20e006602f01700b705802a413c09c04c824010e08003c8160082037,23,0x5168b2314dd22cc26e476514751ba459a8b22129c06d23ce0bf41820304c4e4c9fb104a1ce45db8bd00fd6⟩,
⟨452,0x1a6e04c824010e08003c8180040011,56,0xd0e071c74b83bc090a19d4c1881c4168a0ba08950c0528d0360c6c01842307c251c3730fe22ea63314c2c01ff306a28ac0060905120636109c9904a1e024fd8bd0176a2f4241b87760efa021c03544c989371232024457c93e51e7039c801814b82cbc4218aaa810a⟩,
⟨452,0xd37026412008704001e40c0020,49,0x3bc038e0de01b880882db030147f1185828ce278cc280d831b006108c1f183801fa60c43251830085a07107761832306a00306c20efa1e024fd879c0919126e02449f297a020dc043806a899315f252e0b2f10862aaa04280180e72⟩,
⟨511,0x1b23d63e9bb3a39a3112088443a1fc0e003c81e20ba05c02c014009804382000f207202c00ec040011,37,0x16442a2836d06d88b0f161c36dca1289ed13724d049a193080a90111433a827f1ce860c8c1a8af92970613c4f189932cbc4218aaa810a30aa38c4ba9809f00185b2cc2c1850⟩,
⟨744,0x1ac707002000f206503001680b003c01c00dc064005,9,0x9d418e028780de8dbf2ea66160c280d83⟩,
⟨888,0x1a9b0fe04001e20e006602f01700b0054827410e08003c81800b405801e00e006e032,21,0xc9319444c486720a1420b659106d20db405d0071c00618551c623600694175330b061406c19842⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨888,0x1a9bd37668c1980b0054828413a08704001e40c005801f00f0076020,41,0xdbf1b682878a9b85401d103a5c287068e13420de033a92ff306a28ac9f2982027264fd88250e7213c60438c2a8e311b0034a04a3975330b061406c198422970264cb2f1086168a2be4aaa810a⟩,
⟨455,0x3537a6ece8e68c15209804382000f206002c00c4040011,60,0x20b634406da01c706ea139c03b854802020de05a281ff090a020804f9832306a28ac006090512065e84bd1182027264128bdc97a313b661547188d28180a519c6c017a020dc52e04f18f0127ec04384c9965e1e70246457c893727ca39c86c216cb2db06160c280d8330844218aaa810a⟩,
⟨296,0x69b812008704001e40c0020,51,0xdc42020c7000b609fc34d812102500a7007e01680b0e10b40e389471622084cba996d82d9661604f198501b066108c1f0b1203885ee4bd197a020dc04387391832306a28ac9f280300018264ca5c165e210c24dc48180912aaa2be408500d5⟩,
⟨452,0x1a6c12503c0152099048021c1000790308160062020,51,0x37486d7162009ce55bc70e8cc2090c08607188e45085a141c8050eec301c49007f4183021783fb47f48fef16a260c44f706e6307039d08c993e500183ce04c9904a126e3f58a5c165e1b185b60b7f8a1d2ea6616006410862aaa39c85158af9⟩,
⟨455,0x1b2212504001520a004c821c0b0031,11,0x24185000fe61fce2be44c994b82cbc4218aaa8937⟩,
⟨888,0x1bd7d916b1c10007903281680b003c01c00dc064005,6,0x4ea0c7c143c06f46df9753⟩,
⟨971,0x7e83a01ca0cd06482e01600a9,2,0xabd93c0⟩,
⟨1177,0x12508c02c00f20740324132087030816c0b0031,6,0x637902d123833fc8431555⟩,
⟨200,0x12503c0152099048021c1000790308160062020,51,0x14fc63e06f50a26328860287ad1428372c1e58dae1b663a5c1bc01c8093226ec70b92b5272661085c3183e0388251c50e97532e665bdcc2c00c81b182f507390a2b23264f94006104a297024dc482890315f261204f10e74132659788431555⟩,
⟨177,0xdd569b81e009004382000f2020,55,0x24706208c7c187805bcb9883c52ea45d4429b97a013803f6025c106330a8049c196812201f826fcc2300b11c180d80c1918351456464c9f2800c1e7039c882514b8126e240cc240e3c308460f858900c8025002440180af913c439d04c9965e210c555408500d5⟩,
⟨452,0x1babda76c8b643a9b07002e01600a904001e40c806102d016007c03801b80c8040005,24,0xa7e31f037a8513194430143d68a141b960f2c74b8dae1b660720c2416f72e66275cba9985813b039d07391842⟩,
⟨1211,0xd3703c012008704001e40b4020,40,0x18f804840938587085a123870b81c406f060c8c1a8a2b23264f940060937120a240c4f10e74308460f858900c8025002440180af92d96251cba9985801620354a5c09932cbc4218aaa810a⟩,
⟨1233,0x37ae0e004001840b605801f00ec064020,4,0xe0a24ec49e9733⟩,
⟨177,0x69b81e009004382000f2020,62,0x1e5839a1d2e36cc1e28e421b7e5e80034005b1fb01368872032d0538048807e0b861c2e154047b84d10976251c10997532e2e5b2cc2c00b11c786108c1f0b12019061204f10e7417a860d41b00a2b23264f940060f381ce4264c82514b82cbc42180180937120a240c048955515f2042806a8128⟩,
⟨200,0x6ea849410007883341920a904c821c0b0031,16,0x26ba071ca34091915f24e4c9fb104a126e5e8083714b82cbc4218aaa9850⟩,
⟨1211,0xdeb66882020f10608270120079030816006e005,7,0x5b4c10b174e1d2c27808ca156b⟩,
⟨200,0x3755a6c12503c419a0a904c824010e0790308160062020,44,0x282e3d44a2080f129105b60b3a04bb278427c87f609062ad82d1c5a800c82b4839d04c98f0127ec5e80837185001fa192c7760efa126e24649f28f381ce452e0b2f10862aaa0030243042d306060c4c1c0af9⟩,
⟨200,0x3755a6c12503c4152099048021c1000790308160062020,48,0x1b5c0de024c8dd22c40402848304bb132e55b05a38b5002ae6150c23169d180e03204a28486085a0b78c181831307039d051591930018264c481980e27264fd88250eec1df424dc48c8af927ca3ce073914b82cbc4218aaa9850⟩,
⟨343,0x1baad63e9bb3a209004382000f205a026808003e011,41,0xb7804661470295869613a831f00b78176136a5d3cb99172f2e5a133c4a284a4090a11e873a0a2b2326217c018000f0018264cb2f1086120a240c048955515f2042806a81281c786140c2a1846⟩,
⟨324,0x6f5b755a6e080026412008704001e40b4020,61,0x4e00d2c328837a817602885cb8ba78c6f2da65b500aa015d01fa192821681570cea60c416f0c0528d03f88c1918351456464c006099312064e4c9fb104a2f4041b87760efa126e246457c93e51e7039c8a5c165e210c5554c24169d30a06150c231842307c0320058812801aa0244018010a⟩,
⟨324,0x37adbaad37026412008704001e40b4020,63,0x196c3250df7085a522024296821ba41570b100e452e9c60c43850e96201424184f004bb132e55b0ab58b4716a0051073a1832306a28ac8ca11930018264c48289031e0260389c993f620943bb077d093712322be49f28f381ce452e0b2f10862aaa38f0c21183e019002c409400d5012200c00851850⟩,
⟨324,0x1bd6dd569b813209004382000f2020,50,0x370901506d230145a30b452b4831bc4cb8ff0205c4a7424c8cff028828ac8ca1193132641b8bf4182027264fd88250fd61dd83be849b891915f24f9479c0e7229705978843155530905a74c21183e019002c409400d5012200c00851850⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨200,0xdd569b813209004382000f2020,53,0x6f50a7e301463e13c20a26328872207ad1428372c6d70db306f026d44a384992ea65cccb7b814430a86118b4e9842307c0320c2418501ce828ac8c993e50018264c482890315f20354094139327ec02c482514b82cbc4218aaa810a006024dc0488e72⟩,
⟨324,0x1babd9109281e20a904c821c1000790308160062020,45,0xe4214e03a5c60b96791bee3c6c602961a291451a88170b452d3a1c280e3984812063c0448c93e52f4041b8be097c930404e4c9fb104a29705cccbae1842307c1b986629858126e5978843155514562be479c0e72⟩,
⟨367,0xd91888443a1f008003c41d00cd06483041740b805b82c014c096,6,0xa12944124805228a3395a4⟩,
⟨563,0x6eaf647a9b07e03301000790308160082037,8,0x1602301458509b8143a5d4cc2c0a2b⟩,
⟨200,0x69b813209004382000f2020,47,0x54d497d169b2d325914b0e83bc2a7608cc0b78144307c1b987f10cc530b003207760fd61456264c06a81281df43c0479c091915f24f94bd017a120dc5fa0c10139327ec02c482514b82cbc4218aaa810a006024dc0488e72⟩,
⟨324,0x364426712507002000bc05c02800b0031,8,0x140024189a08af92aaa264ca5c0937⟩,
⟨367,0x37adb4e13389283fc1fa0bc03f01e20ba04802000f2058,12,0x1b8c52f450a09de14562be48c989932970390874b1194⟩,
⟨734,0xdeb6eab53624a0ff07e83e010007e03c41d00e004802000f206102c0134062020,23,0x52286fb870a120e5cc4bab97512e9c05bc60b0e421d2c39c88ca165e126e2464aaa8af930a06150c231842⟩,
⟨956,0x1bd6dd56ea758e21d0bc04001fa0f105e02e01600a9053021c10007902d0160070037,19,0x5a0474e139a13d839148458a1e2cdc36fc6e10a0b30404e4c9fb0e722d3a6140c2a1846⟩,
⟨343,0x6f5b755a6e080027412008704001e40b4020,53,0x157085a19d40b40b1104265b24ba883bc25fe051098418351456465000609932f725e8c16f0c0528d05a74c2117a020dc6120c28183e16240320c13181a27264128a5c165e1e023ce048c8af9126e4f949fb0e72006002c409400d501224218aaa810a⟩,
⟨343,0x37adbaad37040012008704001e40b4020,53,0x6f2181430f0b9883c51fb05d448c103bc02ae28ac8ca09932f305e900a2153b05bc3014a34169d30845e80c24183e16240320c13181a272641287808f3812322be449b93f602506140bdc97a320dc02c4a5c0e7201aa0244b2f108627ca00c0aaa810a⟩,
⟨956,0x19ba12505801c00a104001840b605802680c404001c,6,0x20204a40d30247037a9555⟩,
⟨1177,0xdd56c8449420508003f41e40f106482c015208e04381c80b603e01d80c804001f,18,0x7650e2f1d1015042fa050927ca3ce082513f62f4041b8a5c165e210c54ecaaa860c⟩,
⟨956,0x6eab4dc24a08003f41e20c9054827413009004382000c205b02c00e0062020,48,0x128a12641f903c10c181a602a8067502442c44b6396d92e5e5cb41de12ff0cce60d48c9800c1326241471e8c0528d02464b4e984227264fd882509372f406120c1f0b1215f20510a9d98502f725e8c83714b82cbc42189f29555⟩,
⟨343,0x1bd6dd569b820009004382000f2020,58,0x8905482d8e0550b978c0a0de830f01e28fd80d3646081de0157028854ec16f1832306a28ac00601281e023ce09f2981a304c5e60bd217b92f463014a3409192d3a61089c993f6209424dc04897a020dc52e0b2f10862aaa00c073900b130906140c1f0b1201902be408500d5⟩,
⟨343,0xdd569b820009004382000f2020,54,0x34d8112207205a02c38c3c085a302825206fc182432d868c810d0dea1c280ae97332db05b2c0ab8c0528d060c8c1a800c13262464094139327ec412849b80912f1c5e8083700b1297059788431555006039c8c24169d30a06108c1f0b1201902be408500d5⟩,
⟨343,0x6eab4dc09004382000f2020,40,0x24c65618b1290ee21e61c28ace0906132e55b05a38b5002ae614073a0a2b23263ce04c997c92fc660389c993f601624128a5c165e210c55540180937012239c8c1f0b1201902be408500d5⟩,
⟨734,0x6c8b4dc09004382000f2020,55,0x1a6c089103902d0161c61e042d1814129037e0d1902ba304837a8cb6180a0434a34070a2d3a6120c1918350018264c48c812827264fd8825093701225e38bd0106e297059788431555006039c8c21183e1624032057c8cc50162035408516cb2db05cccc2c0157⟩,
⟨511,0x69b814009004382000f2020,73,0xa8513d830f04dc8e9d211240fc87b130824c61520b4f962c2c3a029c0ff8550085a19d4091016804fe39d0c19183527ca3ce04c98919120a04a0bd017a12f445f04be497e330404e4c9fb104a126e0244bdc97a320dc52e0b2f10862aaa00c07391842307c2c4866280b12db05d88109800c16225b2c0640a1d2ea661600ab80d514562be408502de⟩,
⟨956,0x37afb2304001e40b005501e00e0064005,6,0x6d20a14037a328850e9753⟩,
⟨1177,0xd91eb1c4942300b003f41e40f107002a40f2069030816c0b0031,8,0x18de4f3848e09b715f2264cb2f0937⟩,
⟨1211,0x3757b7ed91ea6c3e00fd07883a01c00cc05801e40e406102f816803e005,7,0x523c74e95a60d32058073a0e72⟩,
⟨563,0x1babd91ea6f4dd9a307903c41520a104c021c1000790308160062020,47,0x152097f81120cea12ec0ae86f5180a322024c823328ce38c4c1918352726412878093f61e70246449b93e52f4041b87391842198a5b2cb6c1733143a276c1de09472ea652e04c9965e210c61604819555001828ac57c810a⟩,
⟨145,0x34dc09004382000f2020,41,0x10f61fb8498c920162c2c3a08cc5a301ff05bc2c44b65985802ae60f858900c82fc65f24be097a0272641b89fb00b10250035449b80911ce82be49f28f381ce44128a5c165e210c55540850030⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨177,0x1baad90892815208704081e40b2020,50,0xb5f00b3168610c433b836930702d1461f0c6f307c3f887760cde1fac41f408682dc3084076059f8b4030a039d09f2800c1e703a7c59289122f405f24bf4180830404e4c9fb104a27a85e00bd2106e025a2be4a5c165e210c55547390ce2⟩,
⟨200,0x49410007e83c41b00c905f02a4132087,24,0x5b80da42b90eec1fac4f9479c17a02f825f24bf4182027264fd882513d42f005e9083714b82cbc4218a9d9555⟩,
⟨177,0x34dc09004381e40b2020,65,0x4da00c8040413f12ff010419d460289450640569063781aa021a3600c21183e307060c421685880b0e076006413412a765af874b8e6b30b002c466d85c919c460c8c1a8a2b23264f9400609931d3e244859a8a7c1b082c949c993f620944f50bd017b92f4641b8096809115f252e0b2f10862aaa04280180e72⟩,
⟨213,0x1bd6dd4ec882000f207883801980c906082dc15209904381f80f8060,25,0x139a29ba5a04845966a2c8835441b4953b1d383a589f297a02fd060809c993f620944f507eb0eec2f005e908370f38⟩,
⟨296,0x6f5f4d824a118088443a10007f83f01e40f107402e815208c04380e8060011,19,0x37dc83780d728c821e4a0b91222cd460e4a5e8a4415f20030a5c165e210c5554c0d1826⟩,
⟨296,0xdd4ec8b4d824a08003f01e40f106482a4134099046021c0fc07c03000e8060011,24,0x202a354495d14ac02502d147fd94c81d1e2be49f2939327ec41289ea17a02f4241b806a82dc297059788431555⟩,
⟨213,0x1baa12502a412008704081e40b0020,74,0x598c3e18de51d478d966a25301f881b4953b0250344031b836e06cc1114b6c16be01aa020007e842d0cee192c895183005b83f887760fd630622c48c1c183e30842cfc5a018501ce846508c9885f27ca003079c09931d3e2c944890b36166a29f0bd017c12f925fa0c04182027264fd882513d42ed45e84bc017a420dc04b457c94b82cbc4218aaa8e72⟩,
⟨296,0x11803fc1e20e706482dc14c087,3,0x411ca6e9681⟩,
⟨200,0x49410007e83c41cc0c905f02a4132087,18,0xb22166a253849000640fd627ca5e80837182027264fd882514b82cbc42189ea1555⟩,
⟨145,0x1a6e048021c0f2020,50,0x7ed924920be55f4ab916562d264d909e0906f2a6e59f4b3c964426f84f38b350d831b006108c1f0b12019004a0a9d8e971d3a39ac06a80b130404e4c9ea13f6025a2cd459b0b251d3e024482514b82cbc42187390af927ca00c0aaa810a⟩,
⟨177,0x6eab4dc0f007002400f2020,25,0x2680bce0c042de05761be44ad873a036015f2464c2160ec4306460d44c9965e021438f4c21183e1d8c34ccc280091⟩,
⟨213,0x37adbaada7099c4941fe0fd05f02f417807e03c81e209004001e40d8058,18,0x5208e881d3c298853c0a6c1c8429ec4ef016f1d2c39d057c919430a261308c98993⟩,
⟨177,0x6eab4dc0e004802000f2020,58,0x50f0dbf13d836cc74e16791d7603546fb948a0e145cbcba897572ea82658b6396c92d8c5b14b6582680bce15d8881831c21c64f50058985417365a74699984630a02f5073903602aaa28ac57c9194232600c076197a4300e6064c128ec2308460f87630091132652e0b2f010a⟩,
⟨213,0x6b1c49423011606601e00e006c0324152099,11,0x2d1087190c927f04ad48818af92aaa5e90a5c165e⟩,
⟨343,0x1a6e08f04601e00e004801e40b2020,31,0x9501df00000a46026c34505940bc6179c2bb00d519c439c81b00af900603b08761842c1d8860c8c1a977c1d7c6108c1f0ec60122264cb2f010a⟩,
⟨213,0x6eaf58fa6ecbb88c045819807803a01c00a904c82000f2058,30,0x45b12d825a64afca5609dc27a02d305a589372538438c06a91031ce460d457c95552f4860c4c1814b82dfe6160b4e89e21ce8264cb2f010a⟩,
⟨213,0x69b81e00e004802000f2020,32,0x4d00c042bb00d5173627880ab8e7417a839c81b000301d843b0cc17842c1d8860c8c1a977c1d7c6108c1f0ec60122264cb2f010a2d965b74c2c00b1⟩,
⟨343,0xdebe9b84ce0e806c03241820be05802a41320860400104040011,12,0x168e115c864910327ca5e90761177c1d7c264c75b14b8⟩,
⟨343,0x69b81c009004001e40b2020,40,0x4a80ef8000052301361a282ca05e30bce15d80ab8ce206c02be42160ec4306460d4c21183e1d8c264cb6596dd30b002c49ea13e12f483b089f295552cbc04289fb00d51ce400c07600091⟩,
⟨177,0x34dc0e004802000f2020,32,0x4d00c042bb0457198a055c75b13e127a84fd806a96cb30b002c4a5c09932cbc39c81b00af927ca00c0aaa810a1d8010b07621832306a5e907610091⟩,
⟨213,0x34dc0e104801e40b2020,33,0xa4a090a123847989af0d60264c6c405e715f210b0c191835306260c0c178ec40aec4a4cab40e9d2ad237c8ab307142aaa39d06ec010a308460f87630091⟩,
⟨177,0x1a6e04802000f2020,42,0x6768a6b1b1031f027d099304d2287014e09df01aa5d70b658e4214f6616074e8e971be40c04ab495682acc15d838a0dd8252602c473a03602aaa28ac57c810a08583b10c191835308460f87630091⟩,
⟨48,0xd3702400f2020,48,0x28e00002bb110a04960c70b5f1288166e438cc2c13d4168004b45c30d261a64361069994b80e282cb84890b251cd83a7c0589842307c5e902160ec61d863b08762009127ca00c08c98e7417a839c81b01832306a2be4aaa810a⟩,
⟨145,0xc803341920b00500274122088,3,0x426889811e7⟩,
⟨177,0x1c008003e81e40e406102d813c09a04101b80c0052020,7,0x2c006d008082eae5cbcb9706f4⟩,
⟨213,0x19d00c8036019a0c9058028013209104381780b805b02080f006e020,13,0x3bb0c0203f4345064b07e419dc04890a71ec800307991831⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨177,0x1ac6ce806401c00d8058028013209104382000fa07903901840b604f02080dc052020,14,0x5299757101c5cb805886f4180e03546768a7b1ce460f8c210c45⟩,
⟨213,0x33a019007e836019a0b80580280132091044021c0c205e02d810407c020,14,0x1dd86620c02196407e83f20cee192c8538f64085c12dc0061831⟩,
⟨213,0x6f5b753ac6ce809282020e006c026412208704001f00f2068030816c09e020,30,0x501974f2eba5cc0b97972d0de8301c06a89ec135e3a70ab78e9614562be44c994bb23505dd4bbf90c41fac52e0b2f0f321ce44688aaa8c45⟩,
⟨177,0x6ea84940f0070026412208704001e40b2020,48,0x1f34301c6da86f4032e5ccc06a80b1187c38703fc07021eb438c0c1f177530ac31f4b508e4030845dfcbe48dee1656388070d0e18218846a48d10cdd1b183f588d40e7415f255544c994b82cbc00307990ce2193032b83898e72⟩,
⟨177,0x1baad3703c01c008704001e40b2020,62,0xab78e96207e294c74e0f9011ee26cc08808d22e865d3cbab96d318783014b98172f2e5c5cb4b9991e823ce1c4083b17a527f833fc8319854309a38606f90ccb308c6114c2111cb307c2cacc1c18310b1002c465707131ce839c8c1a8030132652eca5c165e2aaa0030c24185019c4172457c810a⟩,
⟨343,0x6c884940f1070026412208704001e40b2020,37,0xb511eaa1c08c1f10ab19d461086570c982eea5eac66a0cd31b025a94a58169a2c8a5dfcbbe15be218846a48d10cdd1ede3f5857c94bb297059787990e72309633888f01555⟩,
⟨177,0xdd569b81c008704001e40b2020,25,0xcff208a4128665969d16906108c1f1838306216200ab91ea016217246710e741ce42be4aaa8030297059780851850⟩,
⟨343,0x19a20c8047019a0c9058028012208703e8184078020,10,0x1b7066401fa0ee43258f400122479c0060f32⟩,
⟨343,0xd6306402f20e006482c014009104382000fa06102c013c082020,14,0x37e0c161814301c0ab8a7b306260e0c1f18422da65d38b989751⟩,
⟨213,0x1ba9da66b1849410107903801b0099048821c10007903401840b0020,42,0x3128a4001aa17cc7650e881b90271c5428c4613d826bc74e156f1d2c055c61f17751eb45dfcbbe10c41e6439c88d40fd629704688aaa9838307c6108ba9975d2db25d50ba68995132659785158af9⟩,
⟨343,0x6b1832017907003241600a0048821c10007d0308160082020,3,0x30f80ab8f9e⟩,
⟨367,0x1ba9d6305e41f80e006d83241820be05b826412208704001840b004101c00dc052020,29,0x80e0986199035e05070c961a2885e0f620ce25df8bc717742ee4055c53d8e9629763cc88d40fd6234460c4c1c183e30845d4cb69974e⟩,
⟨426,0xdeb6b184941990bf05e82c011e07f03801b60c905f02a013209104382000fe07c03b01840b0020,29,0x3c10c4a290074403ee138e2a3c37f0c3e0d343e7833897752f1c5dfcbbe11a81fac52e08d11555307060f8c210cff135e264cb2f0af9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<96 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0035006800cc0190031005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210041 else 0x184030406000bf017c02f405e00bb017402e005b80b6016a02d019000b3016402c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a025004980920120023c047008d0118022c04500890110021c04300850108020c0410081)) else (if page<4 then 0x2060408080810001fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec0aea03ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c2d380da01b2036006b80d601a6034806880d0019e033806680cc0196032806480c7018c031406200c3 else (if page<5 then 0x290051c0a30145028605080a08140027e04f809e813c027604e809c8138026e04d809a8134026604c80988130025e04b8096012b025404a40938126024a0490091812202420fbc090011f023c047408e011b0234046408c0117022c045408a011302240444088010f0218042c0848108020e04180828104 else 0x31406240c40187030c06100c18182030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7016d02d605a80b4816802ce07100b30165086c05900b1816202c205800af815e02ba05700ad815a02b205600ab015502a8054c0a9015102a0053c0a7014d0298052c0a50149))) else (if page<9 then (if page<7 then 0x39207200e301c5038607080e081c0037e06f80de81bc077806ec1bc02e8037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5855e else (if page<8 then 0x41408241040207040c081410202030404080410001fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d203a207400e781ce039a07300e581ca else 0x49609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238046e08d811a8234046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b)) else (if page<10 then 0x51a0a30145828a05120a201438286050a0a10141828205020a0013f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c else (if page<11 then 0x59a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a02e415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e else 0x6200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905ce0b9817282e405c60b8817082e005be0b7416d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce)))) else (if page<18 then (if page<15 then (if page<13 then 0x6a60d481a8034f069c0d341a6034b06940d241a40346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c7c18f031d06380c6c18d031906300c5c18b031506280c4c1890311 else (if page<14 then 0x72e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e041c0037f06fc0df41be037b06f40de41bb837606ea0dd01b9837206e20dc01b7836e06da0dac1b5036806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa8354 else 0x7b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07940f241e403c7078c0f101e183c207820f001df83be077a0ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398)) else (if page<16 then 0x838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc else (if page<17 then 0x8ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8435086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d else 0x93e127824e849c0936126824c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045e))) else (if page<21 then (if page<19 then 0x9c8138c27104e109be137826e84dc09b6136826c84d809ae135826a84d409a6134826804ce099a133026584ca0992132026384c6098a131026184c20982130025f84bd097812e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0 else (if page<20 then 0xa50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505080a0e141828285040a061408280850009fe13f827e84fc09f613e827b84f609ea13d027984f209e213c027784ee09da13b027584ea09d0139c27304e5 else 0xae215c02b7856e0ada15ac2b505690ad0159c2b305650ac815882b0055f0aba156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a9815242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6a14d029985320a6214c0297852d0a5814ac2950529)) else (if page<22 then 0xb6a16d02d985b20b6216c02d785ae0b5a16ac2d505a90b5016982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba0573 else (if page<23 then 0xbf217e02fb85f60bea17d02f985f20be20db02f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e285c40b8617082e085c00b7e16f82dd85ba0b7216e02db85b6 else 0xc7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c0418002ff85fe0bfa17f02fd85fa))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xcf819ec33c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca61948328864f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b else (if page<26 then 0xd7a1af035d86ba0d721adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d5014b835386a60d48117c35186a20d421a8034f869e02de1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a1c34306850d081a0c34106810d0019fc33f067d else 0xdf61be837c86f80dee1bd837a86f40de61bc837886f00dde055c37706ed0dd81bac37506e90dd01b9c37286e40dc61b8837006df0dbc1b741a386dc09a21b6c36d06d901a8171c36c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d821b0035f86be)) else (if page<28 then 0xe761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e4613a439087200e3e1c7838e871c0e361c6838c87180e2e1c5838a871400601c4c38907110e2002c4387070c0e141c2438401aa01aa1c1c38307050e061c0438003510dfe1bf837e86fc else (if page<29 then 0xef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c else 0xf781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d))) else (if page<33 then (if page<31 then 0xffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd else (if page<32 then 0x107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042207c40f04f8103a207040d881a1032206040b8816102a2050409881210222040407880e101a20300c2880b101420244038806100a20104018802100220003ff87fe else 0x10fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c211442208431084210041f883e)) else (if page<34 then 0x118022fc45f08bd117822ec45d08b9117022dc45b08b5116822c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e22184428884110622084408880 else (if page<35 then 0x1204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c2 else 0x1282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a24904918922028824840e38920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120c24144820903)))) else (if page<42 then (if page<39 then (if page<37 then 0x130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a18942 else (if page<38 then 0x138c27144e209c3138417204e089c0137c26f44de09bb137426e44dc010e136e26d84da89b4136426c44d809af135c26b44d609ab135426a44d409a7134c269414f89a4134626884cf899d1338266c4cd09991330265c4ca8993132426444c8098f131c26344c6098b131426244c40987130c26144c20983 else 0x1420283c5068a0a141228205038a06140a28105010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c027784ee89db13b427644eb09d513a8274c4e909d113a027384e689cc139627284e489c7)) else (if page<40 then 0x14ae295852a8a5214a229405278a4e149a29305258a49149015705238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05170a2d145828ac5150a291450289c5130a251448288c5110a211440287850e8a1a1432286050b8a16142a28505090a11 else (if page<41 then 0x15302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c545070b15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229dc53b0a7514e829cc5390a7114e029bc5370a6d14d829a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a58 else 0x15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab715682acc5590ab115602ab45560aab0ac22aa85548aa8154e2a945518aa115402a7c54f0a9d15382a6c54d0a99))) else (if page<45 then (if page<43 then 0x16402c7c58f0b1d16382c6c58d0b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae315c42b845700adf else (if page<44 then 0x16c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b167404b459b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b21 else 0x17462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e145c20b830b8c2e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b63)) else (if page<46 then 0x17ca2f8c5f10be117c02f7c5ef0bdd17b82f6c5ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba4 else (if page<47 then 0x184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be6 else 0x18ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27)))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then 0x195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c921920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c68 else (if page<50 then 0x19de33b86768cec19d633a86748ce819cc33946720ce319c433846700cdf19bc337466e0cdb19b4336066b8cd619aa33486688cd0199e33386668ccc199633286648cc7198c33146618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa else 0x1a6234c06978d2e1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf419e633c86788cf0)) else (if page<52 then 0x1ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d32 else (if page<53 then 0x1b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b2836486c88d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d73 else 0x1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f38de61bc637886f08de01bbc37746ee0ddb1bb437646ec0dd71ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db5))) else (if page<57 then (if page<55 then 0x1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038b87168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008dff1bfc37f46fe0dfb else (if page<56 then 0x1d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e75021439d07398e721cde39b47360e6b1cd4399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d else 0x1d823b0075f8ebe1d7a3af075d8eba1d723adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e81)) else (if page<58 then 0x1e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c77303c51dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec2 else (if page<59 then 0x1e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f01 else 0x1f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f42)))) else (if page<66 then (if page<63 then (if page<61 then 0x1f8a3f107e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d88fb01f5e3eb87d68fac1f563ea87d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f82 else (if page<62 then 0x2008400c8010382200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc6 else 0x2082410081f903e207a40f081d903a207240e081b903604fe40d481a1033206440c4818102f205c40b4816102b205440a48140572204e409881282dc2048032081190222042407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c80510092010401c8031005)) else (if page<64 then 0x20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b025f106b20d40434834906820ce419827c906520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c0941046208a41108219042 else (if page<65 then 0x217a42f085d90ba217242dc85b10b5012242d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a421084190822102420083f907e else 0x21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432086390c6218a431086190c22182430085f90be))) else (if page<69 then (if page<67 then 0x227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a911322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff else (if page<68 then 0x230245f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140 else 0x238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c31185230814d88c19182)) else (if page<70 then 0x240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1 else (if page<71 then 0x248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201 else 0x250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then 0x25824b0095f92be257a4af095d92b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c9451289251005b09439286250a4a0c9411281 else (if page<74 then 0x26024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c2 else 0x26844d049a0133f267c4cf499e133b26744ce499c1336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c109819302)) else (if page<76 then 0x27064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a21343 else (if page<77 then 0x27884f0c1e593c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c29384 else 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c5))) else (if page<81 then (if page<79 then 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405 else (if page<80 then 0x290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca231445 else 0x298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a50949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486)) else (if page<82 then 0x2a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8 else (if page<83 then 0x2a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a849508 else 0x2b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa49548)))) else (if page<90 then (if page<87 then (if page<85 then 0x2b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac49588 else (if page<86 then 0x2c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c8 else 0x2c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b049608)) else (if page<88 then 0x2d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2a96542ca65948b2896502c9e5938b26964c2c965928b249648 else (if page<89 then 0x2d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb451689 else 0x2e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c9))) else (if page<93 then (if page<91 then 0x2e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb851709 else (if page<92 then 0x2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7174d2e985d2cba51749 else 0x2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a)) else (if page<94 then 0x30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca else (if page<95 then 0x30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a else 0x6160c2b985630aa6150c29985230a26140c27984e309a6130c25984a))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 15, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank73305]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6095) : wantedMask i=outRhs i := by
  by_cases hh48 : i<3072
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
  · by_cases hh72 : i<4608
    · by_cases hh60 : i<3840
      · by_cases hh54 : i<3456
        · by_cases hh51 : i<3264
          · by_cases hh49 : i<3136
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
      · by_cases hh66 : i<4224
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
    · by_cases hh84 : i<5376
      · by_cases hh78 : i<4992
        · by_cases hh75 : i<4800
          · by_cases hh73 : i<4672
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
      · by_cases hh90 : i<5760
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6233, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank72785) j)) : ∀ i<6095, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
