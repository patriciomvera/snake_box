import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<88 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x4862f8602d3019012011b0908100a03019c31e128561107020f08210a0401c0201807040302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c008241804033782010603c00829130403019d5b2eab02bb552b4020080501c1021d030501c3041910040401f630e601c0160a0907070402bc30b502ec2c6e062a0c040f0a03019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b080304872f8503e5162009070708090304872f8503da08280908100702060b03048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c0303060902432eac02b301c02f100c05080203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf01a20d2505053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03012eef02ea40019104022eef03aa0801890c050101c0201c030905010402040300,579) else (0x1b433fb01b629120e150808022ed41b02bb557208111f08031b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080106010102bd32a52060610607051d0f0a0333ce0637200a0e060333d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e07032c5b32ff01e007070a070431b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e050236ef03211304091c0702318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a4020070430e601802f141d1018070203b1030809270503378a042503041404081d0705032eab028b3001804f0908100804019d0c40030d03150702048631d95040130c0809070a0309130d02028d432eac02eb064238080f111f1103050e00,565)) else (if page<3 then (0x20401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060204862d31ac421b03422d0804019d30d35601a8011830070501b502d132b6360f1f0e0e0a090201fc030309040201c11628030332c202e901bd02260503028f2d33c60c0401a10604378a09200b040333b101b7071921050401c020020501c11f18030436977309030908010f07090301e118060303338d03d8380319010408080231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b0309030c060101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a24040333815001901c03110602110e050c140b0d070230a40482120e150807050800,507) else (if page<4 then (0x5b31be0395130902010839090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050334e24f01190f083007022f8502b30180402027060236e605300f040336eb2b11031c050202a3301e02221d2848080333fa482a1d31083707032c0101b432a501806707052c09032f8502a3381006241d2910170a0434e807112004035a33de200188040434a601b730030401c027020431e1213807180818070304862f86038b0a600d091708035b019d329b7c040431f12a562611050301b5019d32df38030e060301b402d22f8602db28080a4e38090432c6680a4f37050402e9019d172eef038b0a460f31090433fa721d310830060402e8019e3291060476060a080401c03008030401c1300707040336f22d0b0418050201b532f4060c01910c0f1102160a022d02a5318601830434200704018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b032f8502bb01c106190504019c2f8503a340180f111008036001900f091820060501c0011f010f050302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e180e0c050800,634) else (0x2d35b0090718081117080201b532f40801883f05032c02d12f8602832001b7090718200a032d33fb01b7030533fb420273040533f9300186013018060330a302f043082810200f080301c00120030410570a4f270a0e07035b33f93801c004042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b37041806080204872f8503ea0c38050336f60c14240403028e34e80722180304070231d95d2a09120d20070401a5130c11040a06070e090337820c2c0202140601319e5b200907300643080202a5328804082f2029070204b332880437061a0303091a0a0201b401b501b42eef03950e1027092711180c0231865b2011353b060331884f350704311b2108090201e301f731f1120d190803050703061807080811070a0611020613180101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410050300,591)))) else (if page<8 then (if page<6 then (0x33df01f8020534e951020634d43801a7030501c01f020501885b34ed0208070811080330fc019008292f050403860d010219060711080435823801a708090504048631d97b0c370208070302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33d901f0080724060220010232a96e0c0904020801020420020136da28020636fa081904060e1f0701019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060334a1082018050517300f2005050c0331850185241802021c0401170a0231e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a071008025b028d432eac02b30180370b2d0903318a018040200f091b070133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c03050201bb061a0304601f06031722060301bb061f1d040336da3f02010301050e040102180c0133d160100309062f0702019d31d3018d09010618120e0e160b0101c0201c030315060101e0130c032d050232fd28580f2005032008781f040301b7180828040232c63740492805032e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e14050800,578) else (if page<7 then (0x2e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a9303008187808025b30fc02a352022c103038090201f730cf018010313706022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060330cf02a3300818300f391f110a0231f32070082b050101805b150c030917070236e6240c14040236da301d032805015b33ae1b027c0f3a0902270a0101f72f8502d318093f06032f8502d308190f306f07025b01f72f8502b33e423738080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f07022c0101b432a5018067070505270a02019d2f8602d337070921202709032f8502d308193f050501b501e46e2f8502eb090f30301f0a0331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005025b02e72eef02a338352350080302d3083523420e1f07021f014028040401e32c01cb31a82c0c300f2a16300b0304872ee903f6102005032f8502b301804017050331d908287215050301b7010535ab7d102808180602029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f0502019d17712dfe02a301982930080301c11e020401ef010701bd2001b61a080712070332c4670a1f30270a070301b5019d32b926013007030e090201da071f0304030702021b050401d6030710080719070332c760020532c530300187040432fd28580827110724050900,633) else (0x2e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090136da15020436e303090318050236e6090310040336e3130903084806015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060101e001b43192473907082830090233d230020435c103023b113720070232f408103848050334a2200840381f060231865b20083d1b0602318a0180083817050201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a01019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114009032eef02b33d4308382033080131b87a060859050201f92f8503b337040303db31d45b09082f2a070233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f310932050900,552))) else (if page<9 then (0x31a930019030080721070231d802d10188011c0c3011080201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b07060202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301f008060141050132f32112061a10056328090101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c0380204050c2a060111060102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c30501300805130f019406012d30fc02b3423e019306012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d540450c0f5c060132f326020c67050332d47010370953060102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050236da1804090350050700,544) else (if page<10 then (0x1c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06011b02bb186027084018080230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e0702019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f080333fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201c0211707040301c01722060f0208070002a301c11e19072206013e01030e0103060220030101c0032c03041001e1070709071207013001021001021e0103060210030101c02018030401e10e0907050d06013801020801020e02080301300103101002030133fe190305074101070800,515) else (0x1c03807031e050132934030080c0502019d172eef01cf5401981003150d320b0333ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e040336a10108634f290705090603019d31e10a1e582f0a0608090301a70e231104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030533d50c06018028050534a83501aa030603018027030608018720110405180703020c080604060c062927113e0a07070a0301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f104106022f32e7185513601807090807290c02318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060201e333c620217f050533ce1107090117061f021246110c04019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c0505019d319118680a373e070a090502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d0102eb33ac0a75070a07050401170b01328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c0333d0180801a1040401f72eac02b301c02018060332f004aa0d070907060201c017240411050101b22c040e050e0e07012f854702ec40140c14070332f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e49060180221807050c080a00,644))))) else (if page<16 then (if page<13 then (if page<12 then (0x2f8602b27709404406024330df7a064f1101170c090201c12e0907040301e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f107010605050301f00807030213060202eb33b5373f0a0e05040f090201b70c1e1e08070a07000180010103ad020408474006012d31f11302b4110f121806080a5e0c0340021e03011030020220200202380810030140020e03013808020101c02010080705014002060301328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070101f81731fa181012250950090130a403cb0f1018050261480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486739060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060202d231b850303707041e0f090201b5019d31e17e38030e070201a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c03008050301c031070721050101c31c110f031e080700,500) else (0x35ea045c0305019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c03060301e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201fc0303060402048731e304253741080408090101892d31d7049a040530df03d10408071506033a03d4021a0201090305090101c020100f03020c0700100b02002c01b532c53828081847084f0a0132dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a090231f32071030334b2103838101f0a0726090103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e02052d5b2d33aa02019e08020f0f0a0201b728080a0e0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080101890133f927030c02101f19382f1111150f0133fe100711040333fe170a0730050201e0130507052b060230a403e33807100502338f180191030401b7181217040332f004b7020534a80709031d0199060536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f0a0700,512)) else (if page<14 then (0x32ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020102a432a3020208180201019d30e1042c01cf030d040d0f0a07100d02318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c0202202002023001031010040301240c0f0312050301c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070133fa0920051b150602048931e1020604872d31b6045c4106032d30db1f1c04019c210c08025b651b101409080c0800,467) else (if page<15 then (0x2eef03aa087b040303bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a22071050231db40026f04022eef03aa1b030330a302f32f090c0e6e0702019d32e1300f03020b09080201c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a0500201602002021e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f0701018060100e01053c0701018060100e0109060202b770040a0103060702018060100f050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080101c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e0109080e0700,440) else (0x2eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b03034001032008020230e36e01986a040a1068500903019d5a2eac02bb019f21161a080302e902019c2f8503f51f0e09070902120e0a18060806012eac03b357200907060101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea20200191050132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d90a18071917070330a302cb0e013018101208022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a030202ea20203004022eac03ad022b040202ea202011040303ad020c1f61050131ba1f030204211e080a27500b012eef02ea404604022eef03aa083e4b050101e01f03020438060131f008170a070722271f310a011b0f08693005012eef03aa085e2b050104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c060102bc3193018f70040231e043121e2e11190701019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c0350a09040201c03f03020418060101b402e92eef02d21806244f2e1105140c0131e1010431c320200185040231ad0c74030231f9200183020c100600,576)))) else (if page<19 then (if page<17 then (0x10021e030140010310041c0301049d31c2200121018d0602049d31e2020602ea019d31d8071901211d7009022f8502b36120105e0602048731d82001211d29470802049d31c12101211d3937080233fe10201804022f071226041d121f0826110b0202e9019d32ec2b030e060234e9010331b7018f0203400103100103019d3397020432910186020431d8724d0908050232e9018801211d1356070331922f431e111f38070302eb019c2f850395460f31070302e801b52eef02d21110013e1226200b0404861731c121011c0520361f11070c02049d31c90a0f0121097e06180a0136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030102e9019d2f8703a22860060201b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e09380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f090233e9601f03112d060230a1028b01c03f070218070202bd30a402ca0433191007092f310b036e2f8502bb685820060301cc2ed803a21008510f070302a5328604480f090810080233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e060303996e2eea1b02eb700f2a0707090f0c0132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c03090705022004020202e933c618103f0a1701020c0a012f8603a9043c1236060201d110061830050201e00718032d08110700,582) else (if page<18 then (0x36e3390314040303953804021209070701028e34cc1c07162b0602328f201030061d02051e090231a7697720100502402817050518060301c0200117010605070101c020180703021407000180010103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140021e110400,481) else (0x1c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020501c1021d1e040336fc010701be1d030912050301bd12110f0f0109070101c0201e010504060134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c01060399010603950106039018040311050236e313090308093007013585064d690424060136ee042a030123060136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0101862d30d002a32f11100807212b0903151b0908110332ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f080201bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e03080501c020011b010209140800,474))) else (if page<20 then (0x33812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d030235e2081108080f0a2608031506230d01019d2f86028b01a808103f09200901019d2f8603a307700502019d329118106705022eac03a3102740050233c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d011731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a317086110060130fa01a20204183f0a0710080a0131e120018503023288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030020104a82802014331d90661040238082003010180041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a2010603970106038f180601113006014331c7018040380606070201804d022f0404018040380601051c070101804038071110160700,472) else (if page<21 then (0x2eef03905a400402083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070203f02eef02db0f111f094e01180a0301c10e08210402338c03f301160a17060202be2e32cb437a16060202e930a403a20a060860070302d22eac02b14d3c40200703019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f0908100a022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505015b30fd02d21f417b060201b55b30fd03f03d05020180403f111305024001032004020201bb061a22040335bf200a18020406010180601f060b3502070131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c0201803166f070133d6126e03012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101f80703023c050132c6681810301f31070101e51a020301f8071130180500,532) else (0x600103201e02023c01031c0402027c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd0105038f0105038b3c030918050101bd0a160a18051a070033ac01a702010180010134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e8010433cf0197020433a567070140050108023e030108043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020234c2087803030851271f040203da32900a0708080f0a170708081107280f012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a060231b2018d0208291d0a070202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e111707012c018730d002b327190f081118080932101c0f0202e902a531b108282e11070210010231b801b70c1d0f050230a402db01c0030335bc03072a0710060132ef4008190400,456)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x38d02420418021d0700328601022d31db018003012ef102d92018077d0601308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f0915060104872f8603a911105014070103980105038d3c03111005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b02710502019d172ffa01c03f0908106022021c0c0003af0102202002021c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202601c02023e01031e02020233e961021c113001040801403e02020180601f03060833021b0900,490) else (0x2043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135b2024037031c23031c09014001030208020201ff021606260418070132ee10317f050c060235ad019d020635ab0201801b20050408080201c01f200505071107011b01cd01ff0c271d060202100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d319101804048050401c03f06030810011f080032b2010232870102173285018003012f861902b1490710040b080330b201c31d280404308f01cf190c0f020517010207050a0d022fb3018d01cf020f130c09080330c001cf111f0504016908012ef002ae7b081c1c43070101e01f020501fe0105040830060133ac067d1f040101fe0105040810060134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701018040013e0a071307011010020101cf102003150c06012020040301018061021c03063803080104ac0102338f6030072a021d0700,465)) else (if page<25 then (0x34eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7601f06031a030912090135f7630c10061d030a11090132df02a12b0201cc050232e102c91001c1040232e102c908018841050202c910019130040230a102bb01802f18050330e60180430419050230ff02ce1c01a20403019d31910180404205030180403f0304048931c71a0622030e081f20030e0c0201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af0107359815019b030634a5047720040601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c0a040334a3060801af0505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130cd0199100f300a0e07020180403f140409060130a3028b0198283f090808080901019d31d318267f0a070702070a010a760a37091520090111060b01308501f601f1182711070504200a000180010130a202d9283872050135d81e384704031e02401f0400,579) else (if page<26 then (0x32880c0204328c082f03031731a24018111126070320202003010701090e02170181070202b126190908700602019d31d1180e2a072101471f0a010180021e0301018001034004020202021c03010180010340100202020e0202040c0202080810030102d928190180040202eb33ac0604360a3806080f0a0113381070040233840847090847190721090002e9019d3291181018600701019d319101801828015f0701018730d101cc1e0192024d114e09012d32bb6f2008491f070302860180600f10063b0701018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f090133e9600f100404018732bb6719280807090f090107010f0f0910030180601f03060b06025b32e7018060011e09080309020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b08010180601f0a08062907010180400b34031e0601019d319101801828441c07012c35e307110808030c0a26060218060e0235f760031c06031a070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f070218200900,629) else (0x36d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b402e92eef02d20810062426680a0201b70a260a040302bc019d31a9380a01ac030e080231c2027701051c1d11080301b70a300707050234c90f053408010605080101c0300807030224070001c03f030707018f0601018001012f8602f24077040132b801037131b102032eef02f04303032eef039023086f050101f93f0a1701020705036d0a01270414180a66060133ac5f0202400848030232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020428082f0302102802022f8602ca204712050302d13d130a0e0a0603400315180307060332f5073208080709071101260b022540020101cc7e073042160b050a360a01020e0202040c0202080830030131d702f21e7a04022f8503b302032eef02f04303032eef039023030332b206020332860104329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c03032eef03b302040204084f040232b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb2f2020210600,462)))) else (if page<30 then (if page<28 then (0x32cf30100183040233977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff010532d13010018304037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002010207051c2105012020020101fe0118092017060140400202780810030104b4010240010308040c03014001021001023008020202080201300e0202380802022d01b530cf5f01dd09011706240f580c03380103020836044405050280080a0f01070307190f082d04360e030801f7021f0827060308060203010c21200127050036e1050a180623060136e1010603a20106038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e010108040321019b05022d34a107111020018f07023c010204042503002d3298029c2020390c24080236da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120240700,402) else (if page<29 then (0x34ab010433de4f0709080501029033cd07021048111628190a022d34a30711101a070529024f08070d01100206030101b42eef028b651b401f34080233d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911080a1e070231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013488010434aa0731192105023288380401050203190c015f0b0133c6225e030101f80105020703023c05015a33a026182f1029070101cb30a901c0032e303f070201f80721030201ff01050903021c20050132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e280b00,490) else (0x1e333e60a0e0928016e080120172f680401203e12030202ea019d2ee902e6110f30090f080a03200106160a0e31070a5e07012e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c030101b52eef02b317081e020375090202e901b42eef02d21e053e18080302eb30a202ca20430412071f0902019d172ed41b02bb01800a07021c380b012d35b8020301e334de020334860103358c010433d7018702030101b5019c2f8502db10064a27090335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f0701319c435f030208100201020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050201f81731fa28082f0828080230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f370908290600,443))) else (if page<31 then (0x36e10e0121150502301002020e010201fe011e0a200602070132d77808701804171d012f0a003390010232d301024332d102024332cf0180030101fe010918200501338a01044532c70878082e0600018001010c0440030110010304083803011001030420020231d504781a0514200701400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c080002d3010332f5010402010320010231d8010502160a01ae04010180010131d7010502203f6f290500,385) else (if page<32 then (0x1f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060235ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f04022f85028b01a818013e060231a9301010012f08071221250b0201ff030607040401ff030904110f060230e601802f140408110701028f2d01ca2f8702fe4f3e07022f8603a91140110f060104872f8603a91110420e070101f730e1019f0838110f092e090231fc01f00f09180102130a090101f72f9748585f03060f092a0550090d0235ad023c7f040430e201a404183f050434a50c6f2020030607020180403f03020408070131f32071030235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008193f0603018041023c04030e0901090e0f0a0702319001a20e103f050507300900018001010e02400301100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d022f0700,540) else (0x39073170301039001031f067a030203d931e1486704022fa002ba35030205175f080235ba48184f040230a303a3224504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070230a303a34d1a040234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070101b55b33e71f0505172102250413060a0e0133ac0104019d3291020431fb186e03023291183737040235b20816324e20060233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c0a0186060132e0010530a201052ead02d928190180050102d928190f71050104e02ead02ca0708282970080102ca0f28191868060102d928380302018702d22f8602e20f102810610901018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060102d928195030050135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b01091820300800,485))))) else (if page<38 then (if page<35 then (if page<34 then (0x19d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a080101ff11102004010a0b05020201070307060603060b06030c09012714161601338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b00018001014201014001010a010101a508020140400202780802020404020103d6010303d3010303cb040333040036d7030919040436f8010503ad04020436fa021d0309050101804f20030501805f10090601053208000180010131d802c908420e7806012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303902b030330a303a3020418181f03023291101018040233c6221540040110043c03011008020202060202040438030130a303bb1f162a050131bb1d038b1f040302d231da350505174827080110200202021e0202041c20030101ea01807f0603081f310800,497) else (0x35ad01840415031d060201ff0e0a0c040301fe0109080d06060333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe011117081107070135a4020b013605025c33c610111f513507020102070802102107020404020130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c3040878050133b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080a51360b00,535)) else (if page<36 then (0x401030220020231b2018d020826062007016a021405040103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d251d070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e67030202f03310570805010439020032c401800f10021f30070130a102b30180083820060131b8018008391f050103f17130cd3c1818103f09380a00018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140100202040c7003013801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07500a01071a210707234f070132ac245b200819490701081030030132ae651b18281f2a070133d72f0a0e390f0822080134a210306921050108200202101020030132f955065704020a1e019f1127050c0709071101460d0201fe01050418050301ff0e0a091d0a370700,521) else (if page<37 then (0x5650214040131d8074a0f122718084009000180010102043c0301040c300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c0530050135aa083847040401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a3291041040050138010103ad2d3284241008500702404002023c040201018001034002023d040035af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f2403925050101e430fd01ac01c6172101020c0a2c203b0d00,491) else (0x3302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b6509010d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f0902041e1a18040301fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f9262002180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df2907114809011f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060232ee0e01291f1112070240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b400800,595)))) else (if page<41 then (if page<39 then (0x40200202021e0202041c0202101060030131d7380505070709071101460b01028f33c90e6f040203060a0937284007015b34b60864023e060103105f04040202023c030135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070103d931d95047040235ab027b030335d80677030331cd02830816401a200702021e0202041c02021010020232f330660520050134b2101769040201b630a102db180f30391f080101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a050133d40104318a0180083804023384500828122e170701318a0180082f040334cc03190c040201ff110b050714060103880c11030d1306015d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c0101890187339a050a12140b420f17100c022f8502b30180400f08060134b21001800303018830cf02db183f390603104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b3102009050301c03f020601df200302040870400800,486) else (if page<40 then (0x34a9010533a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f06032f32fc090e22081007080a0a0201b5338c290807090f03073f0a0102db160140272a060140370228040101f80105020703021c050102d76330030201b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a4632080220010208010204100201701008030110100202100c020218080202080404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301020e0202040c70410400,427) else (0x33cf06027e0905022d35b0020333fe010333cf010432f50187020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037030433ce191f192126070110090108020e030132c6681810300f06030804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f080333c80e0109382a2507031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b020302ad12020c2105021b10116f040135c1010301b530bd02c74061050132f91b3203021b10225e0401338c08020334c6010401b501053393010432f41f020409160140040232ef07110e02083751480900,399))) else (if page<42 then (0x4020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c0702031107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c1010801f510020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205010410020101f00c0303010c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020332f5010431d90801870302019d31d9503f040234aa50221d20490600,535) else (if page<43 then (0x2060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af010210100180030120010310047c0301200103100103020878030120404003010e0220030110010302081803011e0210030102040c03012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b093503400801018633a320080711080722090231cf01e01e06013806032d339b010e090d0b031d1f0a0b0201e0100e0146050301f00e01054102390701020c090a0f0247384e090003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c04104d0400,404) else (0x1010020103db2eea02e508081150111e09022eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c010204040201018701b333ac090c04080601420a1c09030e0102550200349e01022d33f502022d33f3020233f30201800301070c0312040101e134e4110301039801040394010403910104038d01040388071110040134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040331c202c419212d050303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010110021e03011004020202021c030110080202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301200808510400,401))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x2f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050102c9025721260606011c01021e020403011e01021c04020202025b03002d31a803f10301349d01022d349b02022d34990180030101b401b432ef060107120404041a031b03080a2d110132e002c909086926070701349501042f3493067a065a06000180010138185003010a07070907122e070130a403833037080501200206030120040202020204030101b533a567070159060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104011c01010810100301180741370a05011801021e020803010401011e0102060257030001e333cf01a20301349c01022d33f101800301028f33d27926040135c838020335e818361c040102c902781610070456080001800101082002011e550200,413) else (0x1503020401070a260a360a0101e007180c040501e01f0903082d0f07020809070640020831080103b201036b4001bf060308102808300a011f03020c121e0109082e0a011f0302043807030e28090133e7010433ce07121f3a050238182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f080302d131e017110f1f06045b33d617110f0a1507045b33d6100711200e070418070612190709050a0903011e0a073705042801045b01f731de0110212707045b31e701f00f09040407090f090d02080a0f0201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234b1130617210f0b070234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0134c2010333e76d020234f0066713040132eb0e32030335a90f31510402319902be1811380a17070201ff03020c040233de096e021060060001800101040418030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e0800018001010408180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee5b0300,568)) else (if page<47 then (0x280102020e0202040c1061040034c00102349701022d3495020233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd12018004013395010333d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c10086906016b01ff0603080f6107010810170960050134a30711070302040819570a013801032117184904015832f6110e02171948080101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005035b31e746019a031c06090199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040202b0030418070208070401e0031c0c053006030c10090b2d0739070102a80e11090404300937600a00,520) else (if page<48 then (0x31d908483609050132fa2b57030231d602d30828071040070202d12f8502d3080f08402808090110040202020204690400018001010c010133d901800903010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a000180010101e333de40440401081002010e01010801020c040803010c01020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c20198020102ea0180020130fe02d208161a60060102bd019d31d33e181037070102d1070118100d14080f300a0132ba010232e102e22c0c07091f20080132ac018018281f050102021c030102e9019d3291183710610700,387) else (0x1b633cf01860301358d01022d358b02023585060180030134b10940370401338101fc0608064f210a7209000180010132f620402804012e01b42eef02bb170719490a150a0135ad027b10040102020c03012eab02f012400f09710700358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018934af0203018833d502018004015b34ba79030134af020a0274050131c21f0169040135c1010335b1010433ce1002035d31f102be094005025d34b8020434b7202003025c31d701f00e061c200739090102ff30cf091006200a070907290b0131bb1b02ca0927103021080135ba6020030101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b20848030235b20104019d31d93003032e01e033ac03040328203f690500,425)))) else (if page<52 then (if page<50 then (0x1c02018030301c030020401e010080703050132fc0a2e0208072102018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f070402372109010188018730fd02ca0708090d0b12220b090c0e0135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a204605017c02027b04001b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34bb027104012e35a2670301349e01032f33f1026104010801010401010273020001e134d5720300,444) else (if page<51 then (0x2f851a02e10f111f0603018d01c003130a07021608035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d050531d80701091b0508019d30c101c0030c070a07056a01e13f090406019d2f8602cb260a0f070208100a0401c00f120f0f05031a02b704031c0d2a07040b0f0a0710010e07030401dc010f0405019d30c10401d20a040c04080402ca4603071001030b080301c8070a160a150604309a02b31007201a0605272a1c45019808020617041c03170d0502ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca21171904041805031807090604029f38070504180807040207200603070509080212200601060b060302b61e122108050302083902051701020c03060b02550401d205051404070438050b020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103c4010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e0220060233c7070819011f32070135aa01020c0918202a08012eef039d022604012eef02da400804023386270406070723070101c038060121050102cb26190908101a070101c02018071105012ef002cb2619091806031c110803052d34da120707090f07022eef02d91a2f0907080b080101c020100f09050101c020100f0301860600,536) else (0x31a701e007090b050431a701e0020731ff01d010100803060401e0100902040503550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201990711100f050402b00109019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f02080721070202b80107190707212008022f8501b301c0172805030199070729111f060332f6080910080304121e09035b32af019f1f3a050402ac07180238050401b70a020501c00137030401cf0108019f1802201805045b32af01b7072317060401c90117180a06011106070a0301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b516a018f10300704010e0a0f0807083008031b02b2040105021a0f110225090101870e00,521))) else (if page<53 then (0x32fb11060a16110e070401830201be140c030e090502080b021001d010080a07063107090201a71a090633050301e0031b010207050a080102f5090808010e0905031f0a030a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f06030109100f080a0710010e0a032f8502d9220315080a060806200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807410101870900,476) else (if page<54 then (0x5538019e0119050638019f09100f050501c10e0109140b060501c1010610090603052f8501bb01c303063801a8100b04190604018d0401c308040d1007036001900f09073106056001900f091820060502ee03020309180f050408030d0c03190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201c31a020501bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b70711071130060332900104380104170104080104280103201d020402cb0c19052205035b319602d00702201f070331cf030e1008021e011e090301af121f17040301f72ff001f00f09010e18090f0a0302ac2237030402d9082003050708090729050609100f11081006045b34b01702200f060502e1200709070503100f39030412200703040b1d100106050302d90804200c040307030819010e0f1f02080a01870a00,501) else (0x3801073f0307030606070709040301c0330507040201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a040502030e10010e0f060402b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c20040332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f008070302130a01870800,489))))) else (if page<60 then (if page<57 then (if page<56 then (0x1e00712060403110c070804300602029e1e0a0e121e06022f8502d90109073806031a02b1061207030213080402ca0e01240420060302c910111e040333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e02080705050910010a041106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e501063e010601ff030e0b2a05063012020601d80a070709071201870800,430) else (0x2b00e0119040602bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f02080903070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e23060202b10e0a1e12110602080d100f2005035b32e001d03304020f07032d32f901df030501af3002050a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f0104170503019d2f872d5d01c048081001180a010c10030503042c1608012d31f00c08029d010f070b06010707090f090d14120101c020020501d7091e010513060101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807301201870900,493)) else (if page<58 then (0x19f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090f0c0301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d1004050401dc040c040b060301d6070d130a1506040401af2d040c050a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a001c03c3020101eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e8010302e920020234b11a17030234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060202d22f8502da10181808070201a80705020a020e28080302b00e010907090f19072201870b00,508) else (if page<59 then (0x1e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906042f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f030402b4102807090711070102c9102f030501a201b20e310e050502c42807030d050334ff0d1241040401c038020418070804290504029c3f030e1007030e0801380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f033506022fd81b2702a303050817201a0a03019101ac142803050f070201ba01c31d110403318e0d1a0a0e0a0e070201c3041910030c06025c018730fd02ca030408090d0b12220c03018d0401bc04120a04100b0902018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a09020283111e0f0109060302d7021e2103050907010801d80808080a050336090201b72c040c03030603030a0801880c00,574) else (0x40010320010302b13c060510050304020e03010206080301043c0202201c020230100202300103100c020202bf0409131112050504090101c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040302c510200c030d0311080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c030908060101c020020501c719100f0302018c0700080840030108043c030138082003010804020202021c030120100202380810030140040c03010838020220010308180202300103100808030102b30806011f2018070201c02010080705012004040189040002ca0711010f080603328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e070101e0100807053c01880700,410)))) else (if page<63 then (if page<61 then (0x2c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030110043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c0301040408030120200202201e0202319601f0080718050230010310100202300103100e02030101c020100e01018f060001b001e0100f040401b001e01e030501b001f0020601e0100e01050438070102b510290e012106014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030807020a030229080a1802070503018e0c00101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040101bb0c24060e018d0600,422) else (if page<62 then (0x432eac038a0303202002022010020202a40f05042c0f090310090102cd04070128050302d108190f29050202cb0d01090f100d1c080202bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e030101c03f03060813060202c03c03090705024001032004020201c708111c030c060102fd2f8702ca0708190f2d0b0901030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a09011018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d90818081007060202060202019f303003030404020202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d100709021e0802b3112f11010204090202e80b1103030109070101c0201f09040201c03f020501e01f0302040801900700,496) else (0x1ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c090808035b30fc6b46019a031c09040416290c0132cd0103018731ca4003022020020230a1010401f72eac038a03033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020430a31a02f0030402dc070920040101f0030c091b1d1f070140021e030140010310041c030101ff090310251b0601319802c9270303080403210318060231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d3297020402f70908030233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f85038a201001910500,395))) else (if page<64 then (0x2c3040216060111070201b706380a040401c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d060201b70c020501c0031d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040207052b29040302cd1721070501940600,420) else (if page<65 then (0x2f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202ca07111f040302bd10080729050202cd1b1d030207031e031d18060202d90f121704020f0504100807190703018b01c02602171110070202d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e0180711040202bf020407030e060201e01f020501f80703020c30060101d71018110729060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020133b5180803012001030204040301201e020238080202180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07070302aa350601111001960700,461) else (0x2b2024101041d060102b7010602b2010602aa010602a7010602a33c02010918060102b2024105090212019a080001f80703021348060101895a33d7030333cf08020333d4031047040131d101f807050c050302b007070a0e050230f701f80f0b0c41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b010533e6010402ab1107030333d710060140050101ff030e030d3f060120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b5339301100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d2005020201023801f807111f11011e080110010232ef07090f072908070202c9100f190710060101c0350a09040201c03f0302040f060102af28020602cc041904060e0b070131ef40020208380801990400,403)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x2b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030160019c0328280d03070103ac01020202019d030001e01c03030638060101e01c03030e050201e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020101e1010204110709070231e801e103041e033d07015b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e01110f24060101fc03041e1f21060140010201fc0309182105020401020220020133ca020c090d03201d08010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc030908300502019f5d020301c0201c0201019b060003b1019a0200,431) else (0x18b01c03f060318060102cd04080918031d07025b30fd02cd0408091f19080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305021a02b118270404018b01c31c2011050302cb0e092c0c070901a008001e0240030102f03c0201200103020838030102a20d130b35050120010302100202080830030101e00502170128060102ea2102023e0220030103901c02014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830019d0400,453)) else (if page<69 then (0x1cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b81138030301c0012f01070705070101b7092718040301c0300807030201a4070035b752020120023e030102023c0301200838030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301040c1001a104006b46019a01021c0908161a0a01018b01c31c2003061801a00800,387) else (if page<70 then (0x20e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f0419080201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a8070008010202400201380810030140010210010202080201300e0202380103080802020806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e08070301a60800,421) else (0x2e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010402be010840040110010308023e030110010308043c030102bf010501e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d040231d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e060135c101032d34b8020331e8010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b0601083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b04110f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090e01a90700,404)))) else (if page<74 then (if page<72 then (0xc010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c010201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d10090134a60a031817090c0701019d3290020402e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea0c0201ac0400,404) else (if page<73 then (0x19d31e0020431ca010402c0010402bb3007090401020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f020501f906050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a05030c090304060b0602070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d070101f00f0a1806050201f00f0c18041906012801c80f090304090f03160a01030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080101090503060a0e120e0901030c0903090c140c080101a90e01090714060313029d020801c107070121050413029d0e01091806042d01f00f09011703130802083901f00e0109180106090313029d0e0124050432862d01f00e01091b040f0a0a0107030509031804110802018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021001af0700,507) else (0x80103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d030801400102080202013801f807070a100f11080202b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e030102023c0301100838030110200202041c200301103010030140020e030102020c03010201fd020403053302010a01b10b00,425))) else (if page<75 then (0x5101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c050233b2010532ab010531cf01f80d1b0402319902b10608040332a601fd0c031905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d0601319702b026030502b0071f0202021c070101f80703022b050201f807062a040202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a01b70800,500) else (if page<76 then (0x1f808090e0217060103d92f8602cb0304080c0d01160a0101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c01c10600038a010101ff0302040830060101ff03020418050201ff03020c102001c0070002043c030102f0010202080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f70103432eac039003010202400301022020030102f520080e040101fc0102110729060201fc03040d111f060201fc01022107190101bb08002d2ff4039103014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f0202050117031301ba0b00,470) else (0x1f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020208080202080602030101e01002043201c607210208060101c7090001b001e0100e010504070101d709030d0b040301c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e010080704012002060301100c020208080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc030908101b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e021701c10800,345))))) else (if page<82 then (if page<79 then (if page<78 then (0x408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc0700101004030101f00c030301101002020c0202030101f00e0101cb040001895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b01042d34b00203015a33d6030331e0010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030330fc02ea070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c80700,360) else (0x80102042002011e0101101002011c040803010601011c010218080202040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e021003012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b090120080801cd0400,341)) else (if page<80 then (0x20602020404180301020e0202040c020208081001e1040031c219020101ff030204081001e0070002041c030102080202040418030103900102021002020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f0030118010101fc030c0c0a05011c040201020201db030030f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f806011110050102b7041b0401d60500,374) else (if page<81 then (0x34db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040030ff02d9020102020c03010206020204040801f1040002040c03010208020204040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110040401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010233cf12020234b10103018934af020302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c01e10400,306) else (0x1ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f9040035b00101358701012d358502012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f5040035b50101358901f30200,297)))) else (if page<85 then (if page<83 then (0x1c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c402c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101ce02b7020001e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8029f0200,286) else (if page<84 then (0x19c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb0200019d01010199010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101a8010101a402e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101af010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d90200,286) else (0x7a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a0101018501017e01017603a7020001900101018c010101870101018301017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a4038d0200,264))) else (if page<86 then (0x4701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf0200,218) else (if page<87 then (0x396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901013501012e01012603f702003f01013b01013801013301012f01012b03f102004101013d01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c03e10200,236) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d10200,152)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5601 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5601, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨569,0x4940f106482f8160030,55,0x11a004b8aa5075c486c11c940d27c63fb850214482894330c6ec8ddc2b245694a8815482a8c551caca953a21e43a5c005800824c029147a995cb2b8e2048a3115e01b5a49707338d15192c4b8020a080e0c70204c403866f07d02044408080d2b925730a1992f9⟩,
⟨5601,0xdebe9b849422505802801320880400080038011,10,0xadd05be0836332c6e2951025f249707338c96⟩,
⟨569,0x24a0788324160030,52,0xcd230449a39225247248c89b1944a258847b48e695a62b405644af085c80c3226ac63c126a24c824f411c84141a2a203831c14f529a25278af008132b96571c40908070cde0fa0408881025f2497045888b01cce32584c715c92b9850cc7a9880d⟩,
⟨918,0x6f5c494224078832413a09904000c0040011,38,0x1cb15c7012e02f05688e020bc83a44a8990851fcc36dc6650f43001022c0930080d137827004c70dad24b8399c68a8c96238047e88ee1462293c106c8bd823925f25724ae61433⟩,
⟨918,0x6eac494224078832413208003080c0040011,36,0x259631e083e08ba0b56186405585c80b7c08301cb15ba0836002045888b02b925730a19880d138227004c7117b24a047008fd11dc04724be492e0e67192c51f0a4f15e0⟩,
⟨1044,0x12507f01fa0fa07203241760b105602a013a099,24,0x1ca65004a9d13ae1d22544ca8710c71fcc36dc66512601378270492489c0131c4be46d68d1524a049707338c96⟩,
⟨918,0x375624a11203c419209903080c0040011,45,0xbd80868033c81d072b26c456e82df0414015616ac96e107c259631e030f89ab12700e58a48947c2bc0002045888b02b925730a1989bc138249244e0098e22f656984849250238047e88ee023925f249707338c96⟩,
⟨1044,0xdd56c844941000788324140099,4,0x20742850a248a45⟩,
⟨1647,0x37afa6ece889281f00a80180080028011,19,0x2f945ec0288123e0be806782e202d4106c39592f900f4002045888b01cce32584c71491⟩,
⟨2055,0xdd5e9bb2ec24a08003f41e80bc05702b015009a04802040c205d018008002200c,19,0x4b2c96d07262b520b8883c826618f02b084d5898e00f4002092e0e67192c5188af00b4d⟩,
⟨817,0x12503c419209903080c0040011,62,0x5f38a520920038c0b5832529b021943e10337066218642018617100e16ac05880ab02b402202e4020a041816f8adc95ba0cde3fd02598cc319963770a8803961cb601e8004125c116222c07338c392b925730a1989c023b847e88bd8d15192c51f0a4f15e0082849244de0239131c4be47a9880d⟩,
⟨823,0x37afa6ece8e5dc49409c0400184074030012008002800c,27,0x2bb85f3834c09201e6043283370b9e16ac30c8603067c0cf019a85c80fa816f492e08b11160399c64b098e2b7656f8a3e149e⟩,
⟨823,0x12503c41920990400184060020,72,0xcbe29f42b7015d14e217883341349268e2b442d58f441bbe3cf4a88151220b23f986db8cca066e019c031029d1cb622c0930125c1cce56f84e00d1529005244a4f14d128944d880b5072b22f6002064b0909238847e88ee15c92b9850cca2015cb2b8e570462815dc288e56e81de056c101e0fa019895e0082849247a9880d137808e44c712f9⟩,
⟨918,0x6b1c4940ff07e83e81f00b20588264128088,17,0x14091b503f44a9d150f2a1c330c93009bc249227004c712f91b5a49707338c96⟩,
⟨817,0x9281e20c904c8184060020,66,0x52e140d21423bc86d40de020fe40d8a80153f2a2656a496e9389268e29c40ad05bd1fcc3fd01cb12cb18f018744d58938066e572c92815c7288e4710ae0944a2b74203c1de03e80662002045888b02b7656f8ae495cc286627008ee11fa0ad836b492e0e671a2a3258a3e15e0082849244de0239131c4be47a9880d⟩,
⟨817,0x4940f10648264060020,43,0x2d70376944a0038022481d078f18100be017d02e205ee0ef00b515ba0e5a2420ae095c72b962ddc19894912bc010502b60e5b00f4002045888b01cce325861c8a451ea620344de098e249245ec11c92f9⟩,
⟨823,0x6f5f4d824a0540260060020,8,0xa30047cadd072d2b8200207338c96⟩,
⟨918,0x67c2000fd07603701780ac0500274134090,6,0x7fa12d91e785694a901521⟩,
⟨918,0xdebe6884940f80788324060020,58,0x38800971a680eb87898396210a430c9c485be14e202dc30f8726008e2b7426f04e30a600c1817083e80c8804284ce85182b7201e800408b11160399c64b15c92b9850cc4de09c1249227004c711dc23f42deca31146f28f8572cae38337066245ec11c92f9289451247a9880d⟩,
⟨918,0x6f5c4940f80788324060020,37,0x43407d02f6c28b890902f4047c8e2072b2b740e58aee14482894002045888b01cce32584c715bb2b7c5724ae614331ea620348ee11fa2922572cae38337066245ec11c92f9⟩,
⟨1044,0x1bd7d63e7444940f90788324130030,36,0x189638983768bd60868242417d017a02e24710395807a001022c44580e67192c30e4add95be2b925730a198a4523b847e88bd949107d0203c92489bc0472263897c880d⟩,
⟨918,0x37ae24a0788324060020,60,0x2802566463693042b4c187c94f140b1b4e395c9a3925014e21c98023861c16440c181708daf0824074028c01c62b7410501f4080f26c20e58ae595c7066e5278a37946200f4002045888b024c049707338c962b925730a1989bc138249244e0098e23b847e88bd823925f22dec198880d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1044,0x1baad6389282000f907403601a00cd06482f8164096,8,0x2816395c6d3926024b8399c64b12f9⟩,
⟨1647,0x6b1f34424a07e83c419a0c905d8258060020,50,0x846107a0fb45690a4e12c7259451b49d781d026a84d48591041427124d1c00408b111604924aec041207d056e48bd95c92b9850cc92809ab18ee48ec4e009c1047249707338c9625f2285052294492bc03d4c1cb0f54131c2dec198880d⟩,
⟨1604,0xd916b235379a2125033013009003f81c8060020,28,0xcbe2cb853e8ad8299c19104ce945f0a5e011c2330a711cb64be445888b01cce0b8428c03e82b7201e80040c962b9626ac4c70b7b⟩,
⟨2055,0x19a212503f41e20c905d80c0050020,53,0x1306218656942df159a052a49b82f208d01b5e19bc9c48644135631dc91d9443116049707338f54138249244e0098e16f6576050a0a4528923d4c170851806620fa0adc880d00f4002064b072b2b925730a198c4c2b96571c396917b04724be4af00396⟩,
⟨2055,0xcd109281e20c905d80c0050020,49,0x4141644138c0e8010a268e51ac538949a008e187030f0c6f100e572cae3872d116222c07aa09c1131c49245bd8a14148a5124af003961ea60b8428c007a001010481f415b9066245ec11c92f9101a5724ae6143324a049707338c96⟩,
⟨1647,0x66884940f106482ec060020,56,0x2b4a5668983926e218623403ed066f271226ac53895cb18ee571c91d845d18de011c30e145e293409f00b5080724b822c44580e671ea827044e0098e16f6285052294492bc00e587a9810005c2146003d0008192c10481f415b9066245ec11c92f9101a5724ae61433⟩,
⟨1647,0x334424a0788324060020,56,0x260c4e089c4944314e231bc023861c26ae5178a4d125f04f84ac4ae3816a2b5256788e28726247a19bc20902e102000fa028c15b900f4002045888b0131c498092e0e67192c5724ae614331ea849248ee11fa22f608e497c8b7b0662285052294492bc00e587a9880d⟩,
⟨2055,0xdd56b1c49410007c83a01ae0d0066832417c0b2,6,0x20a0db226a849707338c96⟩,
⟨1044,0xdd56b1c49410007c83a01b00d0066832417c0b2,10,0x7640d132816105072b926024b8399c64b12f9⟩,
⟨2062,0x10007e83e41e20e806d83341920be05e02ec16e04c,15,0x4280537927c2ac0566c83f15a72b4c5690ad49382258e4b289c49250⟩,
⟨2063,0xcdd668c4940fc06d82f01760a004c024010006701e00c0052020,17,0x5e21c1617cc31c829b02f4497045888b01cce26387aa016a00da002064b15bb⟩,
⟨2064,0x37adba9cdd668c4940db05e02ec14003f,10,0x7058c770bc422e82f9898e116049707338c96⟩,
⟨1044,0x4940f10668324060020,69,0x34901181e385f2028705500b04a46949a293218704080bdb101e26a848f0c6f101c4ebc9a90414100e4d1c54788b111603d504de09c1249227004c70b7b2bb0285052294491ea605a8036872b22f60cc4004080d2b7656f84849250238847e88ee023925f25724ae6143324b8399c64b15dc2b9e572cae395c12b7419bcaf00396⟩,
⟨2055,0x6f5b34824a07e026012004d01f00c0052020,18,0x13e01000a2e5268023861c0c3c31bc45888b01cce26387aa0b7b02d401b40040c96⟩,
⟨2062,0x19a4125050413009002680c0052020,13,0x27c0200145c023945f293652687338b7b02d401b40040c96⟩,
⟨2063,0x4940f106d8324060020,58,0x2b502530a2e011ca30146d291e0a744d58c772476201c40813c7277401e8458125c1cce3d504de09c1138026385bd8a14148a51247a995d42bb057801cb11c423f447700368008192c572c4070a710828571cae0872b2b7419bc8bd823925f20cc440695bb2b7c5724ae61433⟩,
⟨2055,0x32ee24a0788324060020,77,0x107e18c84a1484288c116441374271025304e62cb8a368280291e0a744d585bd18ee056891d944329e451e0403827c023c040028b8e5b00f422c445812601ea8270492489c0131c2dec50a0a4528923d4c0b5006d001049408e211fa23b849707338c962872572caec15e0072c203853884142b8e570439595ba0cde45ec11c92f906622034add95be2b925730a19880f⟩,
⟨817,0x24a0788324060020,49,0x3490f1c2f9025602a8058201eca4682b028bc5174045004707d0201c53884141898572c484806d02d4571c8e2072b2b8256e833795e0072c2dec1988008116222c07338c96131c56ecadf15c92b9850cc40691dc23f445ec11c92f9⟩,
⟨918,0x1a6ece889281920b105702b0120021,27,0x3cf4a8810851fcc36dc2f103bc0cfc19fc29d05e8083c2ddcae595c72388570472d925c1cce3258add95be137827004c712f9⟩,
⟨569,0x12503c4192030,24,0x1e885440a890db70d141a2c35915ba072c0cc48fd11dc137808e4406898e1cb64be492e0e67192c5724ae61433⟩,
⟨817,0x24a05d82b014009f04e8258128090,23,0x4e289fb13c927c434dc69a0e071e2641e8abc153a2a403cf0842925024c0497073390e11cb6325885e12f9⟩,
⟨918,0x2f81780ac050027c13a09a04b025012008e,3,0x54807898f3c⟩,
⟨682,0xce8092843a0f10560240060021,54,0x155016a18f01cb4a2490232050107c9e2138a240c48109040f1a1e3c4000abc152011604980adc0f5300ca284411c800823f4388484303961a66471419895c72b962ddc20f03e82b723f9885e10e11cb64be46d686b224b8399c64b06b40d161a284c715ba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨682,0x67404940f10560240060021,48,0x628304ca488b5c2bc023185ac0b220e5a1ad420f8d971b885514a8702aa23f44714198807a001022c09300c390d683d4c6d6925c1cce438434590bc1fcc1a2835915c71422572c5bb841e07d056e4add098e1cb6325897c8239⟩,
⟨918,0x674049421c0788240060021,41,0x314182652445ae15e0118c2d605ac8b220e5a1ad420f8dc42a8a543803d0008116049707338c390d683d4c35910e10d16571c50895cb16ee10781f415b92b74263872d8c960472477015512f9⟩,
⟨1044,0x6c8449421d0cc028013e09d04c8180092030,33,0x3142bb8524461e15e016b85124a250d9c210c4000789872d1a2e343c6cc8ccb00f4002045812601b5a497073390e11fcc571cae58b771cb6325897c9520⟩,
⟨682,0x33a024a0788240060021,43,0xc50609949116b85780a250b5816b24c3435a872d2a923700a890414072c47701550a112b8e572c5bb90e1083c1a2834586b207d03d4c4c70e5b25f201e800408b024b8399c64b0c39047256e4add06b4⟩,
⟨918,0x35e624a08083c41b408003b01800bc058,22,0x4608b3429ea2c8caf00c7018f023185ac0b59261c4c3c4c708b01cce30e4ae395cb16ee396c64b12f9⟩,
⟨918,0x12506781e20d9064027c13a0910470180042019,57,0xd06882d700b501d906fa38983968a731dc24edc9de91911ac2407881095092a3655c8aa495461abc1ad41cb0b0827882d506b58f1a0d681a146a88f9f21c236bc92e010021780b9403d014109c404202ab95c71422572c5bb8e5b25f2002059108b1116026387338c96⟩,
⟨682,0x19d012503c4060021,25,0x6b5203a5524ab795242a440e58870868f0a301a4035506b30d0c3e7c6a882aa131c396c97c925c1cce325811c95ba⟩,
⟨918,0x6a684940c804c0160040019,11,0xb940250a112b8e01e800408b11160399c64b098e⟩,
⟨1044,0xd3609282000f106c832017c0b00500260040019,22,0xab910211d56464470f820605e8155c025000824b822c44580e67131c2ddcae583961644396c64b12f9⟩,
⟨1505,0x674049423108002c013e091,9,0xd5e0bc2396c92e0e67192c180c7b912f9⟩,
⟨1503,0x6a6f3a024a08003c41b209f04e8244092020,48,0x24ca31bc850865c27882d5050b8f1a1e2629c4a9005df2a8a3dc485e126028663e7c30190e11ee436bc92e0d2d16445758a66946b284a5124ae714392bb05780a37830716ee396c4580e6700f4002028c0d51192c4be4add15cb⟩,
⟨1044,0x19d012504001e20d9064027c122020,49,0x65b1432174c4d50aa518de487c7cb0a7102b416f82ef9439284a5124aec14cd28ee5780a35946a28de0c1c50784142bac2ddcae715cb072c2c884c7007a001022c073395cc286614606a895ba21c2396c64b0f722b2817847cf92f9⟩,
⟨1503,0x6eab58e24a0fc04001e20d8,12,0x24fc502c9e8929f284a5124930125c1cce325897c95ce⟩,
⟨1044,0x6740494100078827c122030,38,0x8790ce5236435bc6888337141e0c1ca3795e00bbe4aa4ae581d50aaa1050acf05e1131c01e800408b024c0497073395cc286608e41550f9f0a303544add10e11cb632587b912f9⟩,
⟨1647,0x4941010788260060020,12,0x2b9c572ca2481d50c7018d8986898e25f2002064b0239⟩,
⟨1670,0x1bd712503c415009803080c0040019,12,0x141e0c1c19b946f00f400204580e67192c5730a198239⟩,
⟨1680,0x1baad63e7404941f908c83c4122030,45,0x5be02b43dc453892ea1f2c31bc30e149c28ee51b4a3508b124c04970a198f9f0be6179020a066f1160399caeb01d50010263811c94250d0c4644a2495ce16ee396c28c15ba1aa2325897c82aa2a945678ac9159c⟩,
⟨2055,0x1a9c12504601900a8030808003e019,12,0xe5a283c17e030700f422c44580e67131c04000040c96⟩,
⟨540,0x6eab58f9d012503c4122030,51,0x870498892813560e0863b860117da4a0493f0c5324dc31bc30e149c28ac51f4a78069028da51a4403868623225094a24800b0010497045895cc286608e423b85182b7417cc2f204140cde354415508b01cce26385bb8e5b192c4be4aeb15ce⟩,
⟨540,0x358f9d012503c4122030,46,0x568851d1cfa2f0c25a83ae236c17fc1c014482894158c6b891911a22070497006861eae5344a40146f0c3e578010e0b772b9c002072d925c11623e7c2f9898e0994179020a066f055422c073385181aa2325897c95ba⟩,
⟨540,0x19d012503c4122030,25,0x2e5050a155c50881d52b8e572c10e05e4082819bc08005181aa24be403d0008116222c07338c96131c08e4add02aa⟩,
⟨645,0xd6367404940f8078818006001f,41,0x1534243e3ad48db0d1422f61cb45538a73062802e831a15dc2922518861e15e016b82ed4a24944a1cb64be403d0008116049707338c961ea60fa0adc95ba2b8e2844ae582390c6c0aa85bd821c⟩,
⟨1044,0x1bd70ae02040ea06002480f004802000e8050022005,9,0xa501698006c058809801100194a3e009c⟩,
⟨1647,0x375624a08003e41e40f1074033c19a0bc0580280060020,14,0x87a061421fc552890f898e1cb622c0930125c1cce325897c9377⟩,
⟨1044,0x1babd6367404940f103000c003e014,60,0x1816038c638078f08ba242033790bc0b7c13a820a0bb517a4531c24884990dd01d541438c08154e29cc48f82f70550033c0be00ba01380a64a4894622bc0396c03d125c116222c0733898e00ca284411c83e82b7256e831b02aa0ad82dec10e016a0e5a464414292f92b8e572c0040c96⟩,
⟨1680,0x7e41f20f205e02ec1620a004e8264120087,7,0x3cfc6ce15132b365664acf0fe6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1680,0x36f9a6cce809282520f907903c41d00cf05882740c0030,33,0x153f1c3a36a0711940d28304ac8348128124a018e48e2845d23f447704c712601ea83d4c1f415b92b7418d81550dad24b8399c64b10bc20562dec10e12f9⟩,
⟨1680,0x36f9a6cce809282520f907903c41d00cf06682740c0030,20,0x21e818e4aa510fe243e1a4081590bc1cb6498092e0e67192c4be47aa063605542dec10e1377⟩,
⟨1044,0xd6367404940f103000c003e014,57,0xb4a06a429401ca89d204b801d001600b1013002202e400f70b7c1a405538a73017418d0a46145e28f0531c18a1426187a0b145d98b5c176a576020a0e5b00f422c44580e67131c0aa87a98065142208e41f4021c2b7256e8301816a0e5a464414292f92b8e572c0040c96⟩,
⟨2055,0x3755a9ace809281f20f207883a019e0cd04e81c80c0030,18,0x3480314187a2ecc72d807a001022c07338c961ea6087050882390e5a464497c95c7⟩,
⟨1044,0x1b22d6367404940f1074018006001f,67,0x56489cc953d181a3ff89cb00e324a01bc830a078f238a0bdc22e890823f44770a48866f2bc0201c1ca8ad1154e29cc12e0348017418d0a2f02c516b82ed472d807a116222c04c70065142208e41f415b90c6c0aa86d6925c1cce05a83969191050a571cae5808c09d415b05bd821c217816f8080841400103258add12f9⟩,
⟨1647,0x6c8c4940f90540124060029,9,0xc481c4c0c4897c807a001022c07338c96⟩,
⟨645,0x6b1b3a024a078818006001f,29,0x15e02922501c160941b2828302020a0bb50cde1cb48c882851cb64be44580e671ea6571c0328a112b9608e40040c9607d00870adc95ba⟩,
⟨1044,0x1b2107c83c81e20e901b80c0052008,7,0x5780a4894070582506ca0a0c08⟩,
⟨2055,0x1a9ace8092822010e08003e41e40f104c80c005c01e,34,0x8430de8205216e88790fe6217824202df078f011002241be82150016498092e0e670554571c0328a11047200201f4021c2b7256e88708e5b192c40bc2f212f9⟩,
⟨1680,0x6b1b3a024a07c83c40c0030,48,0x18a117c55386900b7c30f405795e0291c524417c07c5100e1050539863428b051781628b5c176a19bc4c7007a1160399c7a98065142208e41f415b92b7405a83968db90bc80a1431b02aa16f6087072d92f92b8e572c0040c96⟩,
⟨645,0x358d9d012503c40c0030,30,0x18a15dc292230f0af00b5c176a5124a2506900e5a36e42f2028516f618d872d92f900f400204580e67192c0aa87a9821c2b8e2844ae58239⟩,
⟨1590,0x3643a6c12504001f00f204e82640c204901800a4048014,18,0x61e04992bb8247c18a07611cb64be403d0008116222c07338c96131c5244af01449⟩,
⟨1680,0x24a07882a413a099,9,0xd991b8045ec92e0e67192c40ac97c8fe6⟩,
⟨880,0x358d9d012503e01e2030,36,0xc6c0ab8396869001180dc013301b62922518831c15e02bba5124a2688b11160399cadc02aa1ea6571c03281d5001032584c70460050a0fa010e15b92b742844ae58239⟩,
⟨1519,0x1ac6ce8092825011007903c413a030,58,0x2f790f421fc48409bb8aa704da201c30e145829340a1c48408f612121ba43c782f70550396c03d08b11160498092e0e671ea84c340b510bc1810036881581d5131c1cb48c883702b8e4be45398634011802241330460050a019450895cb04720aa81f4021c2b7256e80040c96⟩,
⟨1035,0x69b32ec24a09484400cc06403081240600240100060028011,25,0x4bc044600c0205891d11ec12584348c4216222f30a3194952918522c97c800b116222c0733898e00ca002064b0460⟩,
⟨1035,0x6b1b3a024a08803c413a030,52,0x18da5694aef959a2bba18709588bd705681ba42f782f70816023053982660c6801e845888b024c0497073382aa00ca11802b6130d02d442f060407550eac036881581d5001032584c7028507d00870adc95ba0e5a46441b812f92b8e2844ae58239⟩,
⟨218,0x358d9d012503c413a030,51,0x37a093610f218ee43f0975045d1356187814c06e905ee3120a4682b028bc518820587551810036881590bc00f422c4458126024b8399c1550f5400ca28441f4021c2b7256e80ea8285131c08e4986816a0e5a46441b812f92b8e572c0040c96⟩,
⟨218,0x1ac6ce809281e2030,25,0x4060b9051782df01b601b41cb48c88370050a2844ae395cb25f2002045888b01cce32584c7023907d00870adc95ba⟩,
⟨171,0x1a6ccbb092812006101800a404001d,25,0x619158416542d58266016202ac04c147228bc51e0a4d0406011004042e408b11160399c4c702e200f4002064b03e8⟩,
⟨645,0xdd4ec844940fe06401f8090030014805002200c,4,0x666284863b8c78⟩,
⟨664,0xd4d89282000ff078834019a09d04d026411c04e,31,0x37a49fb107a24a02a8091e10f41a32345c66595492a20558ca9d151e2a3854687e18e5b24c042f08158fe624d449707338c9625f24e585529433⟩,
⟨880,0x69b33a024a10603c416209b02f013007c03c01800a402800f,44,0x91e52385f38a5205ee027426d84da0f1e12d41ca85e4210a471448411fa23b801e892e0c3907d016f8055821c2b7256e8a3f94d70c380aa85bb8e5b25f2526824c00da116222c0733898e02d4002064b05ab⟩,
⟨645,0x1a6cce80928418110078814407c03c01800a402800c,57,0x126621561874ad5159f2712551487990f406e00a609cb126a050a0eb812e126024b83d507a990bc18f626ac5688ac3154a11a05388a1108c008e402382e200f40fa00041433205626805600619293422c44580e67131c16f80558b7701b4396c64b021c055456e4add12f9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨664,0x67404940ff078834019e0cd058028012808c04080f806001c,30,0x93310ab0c3a56a8acf93892a8a43cc2dd10f4272c49a845888b0131c498092e0e6705543d4c10e0b7701b4396c64b10bc0b7c56e897c8c7b⟩,
⟨664,0x33a024a078834019e0cd058028012808c04080f806001c,16,0x21fc5094a248c78135c0a607aa0f53043826ac4c70b7701b4396c64b12f9⟩,
⟨645,0xd36674049420c08803c40a203e01e00c0052014,50,0x22e944918de5780a4882f80f1e242014c008906fa0a147f3102b14e226805528a11158011a02300ad1286608e47aa0f5302d416f8055804705c401e81f415b92b740870004061c16ee036872d92f90c32526845888b01cce32584c702aa⟩,
⟨48,0x69b33a024a08803c416207e03e0140060029,45,0x12cb18ee31bc83d95212922421478b0daf05ee1790928003004d8471448411fa23b827044de125c116222c0733898e1ea805a885e05be01562ddc06d0e5b25f20eb813402e200f4002064b02aa07d00870adc95ba⟩,
⟨664,0x6f5b753b21d6389281fa0f105e02c0140081,18,0x95a954a2502510c87a144918ee5780930125c1cce31ec4d5898e16ee396c64b12f9⟩,
⟨880,0xdeb89282c007c03901c00c205002200f0060029010005002200f,30,0x1d402300cb40b40a510afc14522bd45e686ed15e02f9417b80cf0510103ca5614911cb64be400588b11160399c4c7016a05c401e80040c96⟩,
⟨1035,0x1a6c125028413a090,9,0x1c3216840ac4c712f9001022c07338c96⟩,
⟨880,0x1bd7d6389282c011003e01c00a003c01800a4040011,18,0x1b80498012602301340263116222c0733898e16ee396c97c816a05c401e80040c96⟩,
⟨1039,0x33a024a0b004401fa0f105e02c014008103e00f0060029,43,0x4e588798aa508d031e0a2490fe271229c4508846015a20dc060402c129220a60458126024b8399c61c943304723d507a9804705c401e81f402aa2b7256e810e000818f626ac4c70b7701b4396c64b12f9⟩,
⟨1039,0x33a024a0b004401e20bc058028010207c01f00f0060029,47,0x2a9470e8a110de42fbcaa5046808c00bdc06795dc250243d01b81491284a573c4d70c6f0c3a187c207807a116222c04c7126024b8399c61c943304720aa87aa0f5307d00870adc95ba16ee036872d92f902d4002064b0c7b⟩,
⟨48,0x34d99d012508302200f101f00f0060029,57,0x45d289231bcaf000ce14a40d283c783950bc809701988dad011812cc4d0028515804714018090823f4477020789ab0c32187092e08b11160399c4c70c391ea83d4c0b510bc081616f8055804705c401e81f40b7701b4396c97c82aa2b7256e810e0008192c5268a6694d7⟩,
⟨645,0x1a6c125044021c03f0180080022008,12,0x11208543c787c20be622cc4c7000b001022c07338c96⟩,
⟨48,0xd36674049420c08803c4060029,51,0x432483609a024ca551c59110f221f811749751439284a5124aec0c6f0410578017b091f006018701429458293422c4458098e24c049707338c391ea83d4c0b502e200f400201f410bc081616f80558b7701b4396c64b12f9055456e4add021c⟩,
⟨645,0xd36010407a02e,3,0x1e3c3d508f6⟩,
⟨842,0xd36674049411007880e8060029,53,0x45d081e31bca2486190c385780a66149906980d483c78f541ea642f020585be01561ba417b925c17c827d4230026601180a1c14282a8116226380b502aa16ee036872d92f9019e534861c82c1291a00c0171007a00100fa010e15b92b7422c07338c96⟩,
⟨850,0xce809282200f105e02c014008101f00f0060029,14,0x637829829a2103c4d5098e1ea83d4c10e0b7701b4396c64b12f9⟩,
⟨48,0x69b33a024a08803c4060029,68,0x21e817dcaa507b6042a487c10894db28ac578015a149805ec18641a9090806942a945388a1108c00988133008c050e0a1437486f118100bdc15402c1019e52340180047001622c4458098e24c049707338c39286608e47aa15d92baa3d4c0b502e200f400201f410bc081616f80558b7701b4396c64b12f9055456e4add021c⟩,
⟨48,0x34d99d012503c4060029,41,0x45d0530187830c86e9050a0bdc154144929385234af0146028bc5188018040b217816f805582e202d401e8004125c116222c0733898e05543d507a983e8043856e4add0b7701b4396c64b12f9⟩,
⟨664,0x69b33a024a07880f8078030,51,0x5074a0692241c6205705a68a11016206d82df0e2b081626f863c0bc31356186430f8008116222c04c7126024b8399c11c917b236c5120a250638055411d85bb80da1cb632581f415b92b745188a3e149e2bc051248c8872d00604be47a9821c⟩,
⟨664,0x34d99d012503c4078030,26,0x6dc810a0fa0137849c02980010396c45888b01cce32584c715ba0c700aa8a37949e2bc051248c8872d00604be47a9821c⟩,
⟨48,0x1a6cce809281e2030,58,0xac912242a903044879092c0c881388870856318f004280e189a003aa146070a06900b6816f848f891d0b900a60a7a946f08ec18e0af011b618965124a24144a22f646443968030001022c4458098e24c04970733943304720aa87a983e8043856e4add0b7701b4396c64b12f9⟩,
⟨664,0x1b21cd109281e20a904e8184092020,13,0x146f060e578028c14490d20464497c807a001022c07338c96⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨692,0x33a024a078826007a030,61,0xe0c216854945aa0aa50bc856a432e80c5017a4c1c975142528925334a2f832121864e2463795e028d651b0a34855c0a5e1a18183851800f40020458125c1cce3d50ae3846007d056e447b091e0f54247c14c05be0b90263850780302b9850cc11c8b7701b4396c64b12f91ea6087015515ba⟩,
⟨842,0xcd109282000fd07c83c81e20e806682f013201c,23,0x42307e1923d20d816f0a8f90f22b4c56a4932930621864e24930125c20563f982df12ea1cce325897c9443⟩,
⟨850,0xcbb024009a04901e80c0040005,6,0xa2f009b0c680fa025606ce⟩,
⟨873,0x6c8b58f9a212503e41b80a004f826402200d,8,0x20dc0da4045800821c2396c64b12f9⟩,
⟨1039,0x6eab3a024a08003c407a030,60,0x2054413083710c106d2179005e86f5062852441a40c6f0c3c0d28aee1439284a573ca2495d800f422c4458126024b8399cae48f5408c00fa047b0923123c24743d5029816ee036872d8f5320560ad02df05c8131c4be45388352141e573011c821c055456e4add0008192c571c0181433⟩,
⟨692,0x33a024a08003c407a030,57,0x140921884c1c9bc0aa52b50564860403a82a3c547416800940cba3b78591009306fa022c134034821864e24a6894ac28c431c0af0040f00ca11801f40b7701b4396c48f091f20560ad02df05c8131c4be45388352141e573011c821c055456e4add0008192c571c0181433⟩,
⟨936,0x19d012504041e2030,7,0x512431c130d25f20aa87a9821c⟩,
⟨1039,0xdd567404941100788370132030,49,0x121f0dee2a940bd826d017a2cf4a8f85e420dc2c8876f036901162638ae315c900ca0ea0a1294491ea650e4aec0a710c68571c1be808906900aa823003e82b7240ac0db000804382ddc06d0e5b192c56e850780302b9850cc11c92f9⟩,
⟨1039,0x6eab3a024a08803c4132030,34,0x815104c20dc4304207902b24c0497073383a8284a51247a994392bb006d80040b7701b4396c64b12f914e218d010e15b92b740aa850795cc0472571c0181433⟩,
⟨1039,0x37559d012504401e2030,70,0xa0e914618ee510c93f0e23135631bc5f589ec17da186430e071205a00b5404a03142938534ca54948e28da51b02ae0686060e104828c040f01260d2003d08b111602638930125c1cce30e4ae482aa1ea801940040460141e00c0ae6143304720fa0adc95ba16ee396c64b02b407505094a1c95d8232251247a9821c25f25770ae780da⟩,
⟨1117,0x37559d012503c406000d,51,0x1bd43e108b30c3c0d2885e0a710b7c0228044008911622638ae48f5407d056e4ae383a8284a50e4aec119128920c50a4695dc2b9e3d4c10e0518060e51aca2f040f141e00c0ae61433047222c073382aa00f400205bb80da1cb6325897c95ba⟩,
⟨1117,0x37559d012503f01e2030,79,0x4ac8acd94181e4048206998e210dfe2f7c39308f30f620cc4940834902d61ecc7f30c7706421f4010507e011741f0849c08b3127a31bc30f08b1131c4980ae48f5408c00fa0adc82b4075050948c8944928c45170a3b945d2938518018a148d2bb8573c7a9821c1b5a1460183946b28bc103c50780302b9850cc11c88b0055401e80040b7701b4396c97c95ba24b8399c64b045d⟩,
⟨1327,0xdeb6c8b58f9d012508402000fd07c83a013209002800fc060020,24,0x20544130837126c0b7c31dc05787e0117417cc459898e001022c0930125c1cce325897c8f5407d056e4add1439⟩,
⟨1429,0x334424a0cc036013a018,8,0xa1440ac930125c1cce325897c8518⟩,
⟨152,0x1baace809281e2030,66,0x57912fa0b9e2ca005a00b1013004042df05952b4a5668633930320dc49b063b89ab0c3214bc63a845d0a300c1ca4e146b28ee517ca30145e28ba51882079439284a5124aec007a001022c4458098e24c0497073382aa1ea83d4cae38460141e00c0ae6143304720fa010e15b92b742ddc06d0e5b192c4be415a03a8⟩,
⟨1039,0x66884940f907903c41b00cd04e806002200d,10,0x98190c10b2a022c0040c960a3013a82eb12f9⟩,
⟨842,0x33a024a07c83c81e2030,52,0xbe6187c2f2034a06d23020860809420dc2c882078e26116226381d4047629580d2023003e805303d4c53886342b72571c28c04ea0bac06d8a31021c060e51bcaf00098141e00c0ae61433047222c073382aa00f400205bb80da1cb6325897c95ba⟩,
⟨1039,0xdd5eb1c49410007c83cc19a0bc02c014009203c018008001a008,29,0x61c18da2194ad284912b342f949588bd618100b5404a08b111602638930125c1cce2ddc72d92f9293c52b0af0008c0122024c0040c96⟩,
⟨842,0x19d012503e41e2030,47,0x4a348150b22081e4f349f213bd0694498092e006505680ea023b034808c00fa053886342b72571c28c04ea0bac06d8a31021c060e51bcaf00098141e00c0ae61433047222c073382aa00f400205bb80da1cb6325897c95ba⟩,
⟨1039,0x19d012503c41b0030,51,0x17902f990840c3e16ec8618fbd1f76022c81488b1131c498092e03a808ec29c431a15c706fa0d2023003e82b7213a82eb0fe60a300c1ca3788b01cce0aa803d01b628c4578004c000804382ddc06d0e5b192c4be4add0a0f00605730a198239⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨48,0xce809281e2030,74,0x93f8c78228e4e244d58aa50c3e186406288650dea1244711849a17ca27b05f78711012a0b4016a80941644103caee0181289051281a5049801260244044808c14e20a601a40634036c52b0a4f149128c4578004c02b4075011800328a0f2b8e00c05bb80da07d03d4c10e02aa2b7256e80040e5b25f2497045888b01cce32584c70c392b925730a198239⟩,
⟨149,0xdeb89281e20a803e00c0040011,22,0x48f837008361cac4c70c392b925188a68846016ee572cae38e5b192c4be450795c100605730a198239⟩,
⟨152,0x375624a078836419a09d018008002200d,44,0x22704440ad295342adc55c881086902322387c04a90c32712187c30e0c080f30025004484600010497045888b01cce2638ae48a0f2b9850cc11c8b772b96571cae080301cb6325897c8b220c705278a5615e0⟩,
⟨218,0x19d112504001fa0f107403701b20c80548274030010,28,0x2a6836201f41572281a145c81094471c621a408bd91911cb6498092e0e67192c56ecadf15c92b9850ccae715cb2b8e570485e12f9⟩,
⟨540,0x1bab12503f41e20ec06e036413a0690180080020008,38,0x306159b1356247cad3029d260e510c3958c0201b4302092e08b1131c572431c1491293c0c1ca3795e0141e5730a1982391160399c03d000816ee572cae395c10060396c64b12f9⟩,
⟨540,0x6eac4940fd078836419a09d0180080020008,38,0x8d8140d288e0368718917b23221cac160821c21864e24930125c2b92573831c1491060e51bcaf00a0f2b9850cc11c88b01cce01e80040b772b96571cae080301cb6325885e12f9⟩,
⟨152,0x1bab12503c41b20cd04e80c004000d,39,0x46d8a2390eb22f6464439583c0053a17cc49c06140c3e087004c10bc0bac497045888b01cce2638adf15c92b9850ccae70b772b96571cae080301cb64be40310008192c5244a4f15e0⟩,
⟨664,0x1250500250100078827007e030010006002000d,24,0x1ba00f00274872b011e0a743cc05f3127024f44c712f91160497073395bb2b7c5724ae61433006001880040c96⟩,
⟨682,0x334824a04e0070030010,6,0x6a883e809d216f497c8c96⟩,
⟨692,0xdd5e74449410007883b01780a9040816009200d,32,0x5aa2fbc510941d1c5639184df0bc3236c5770a23917b2322497073394332b9c018804980082958578063c09ab131c2ddcae595c72b82396c64b12f9⟩,
⟨664,0x1bab12503c41b20cd018008002000d,61,0x3e81f2c145cac9106e2b3849b03060c080f28510c16082a8062406c43958155056831e04d58619011e1720155138925c0187c14c125c11622638ae315bb2b7c57245910062012218e0a48949e060e51bcaf00a0f2b9850cc11c88b01cce01e80040b772b96571cae080301cb6325897c8098⟩,
⟨149,0xdd589281e20d906680c004000d,45,0x1610c2e36e415a138925c0025430f861c09d216f43cc0088011211dc14c0098060e5278a3794620c70578003d0008116222c0733898e2b7656f8ae48a0f2b9850cc11c8b772b96571cae080301cb6325897c8b22⟩,
⟨152,0x24a094820009803e018008002000d,15,0xd8c3d500740c3201e800408b11160399c64b098e28a65230a4d148d⟩,
⟨664,0x24a09483e41e20e8068033c19a03e018008002000d,34,0xac9159c27324ac89cb128118ee26ac04c1443271231bc30e08b111602638930125c1cce2ddc72d8c962bac5738ae595c72b8200c0547930d25f25244a4d148d⟩,
⟨149,0x9281e20d906680c004000d,73,0x3bc0bc443c8707954a2a4a4ad485e0c5225020aa82478c77078001d043288ba0be624e048e893d05302a942300ad105a8025018394aa28da5238a4794910ebc0c5039595dc23224c34a1295cf2892025404980910118018803d0008116222c04c7126024b8399cadd95be2b92283cae6143304722ddc72d8c9625f25758ae715cb2b8e57040180b22⟩,
⟨664,0x353624a08003fc1e20ec07402f01400510248078030010,23,0x383c2f11525077856508799399272c2a9450c8ad124c0497073395be2b925730a198b772b96396c64b12f9⟩,
⟨664,0x24a078816007e030014808002000c,55,0x2cac32d865d02f60a6085e0c0d26225094a2495d807800aa8a67834918ee578003a148f2918524408f02a605cc01e845895bb2b7c283c11c8b771cb65758ae715cb2b8e570448e893825f217cc45d06e924b805ac3cc08b01cce00c04c715c92b9850cc0040c96⟩,
⟨692,0x12503c415205801f80c004000c,49,0xadd02d02ab8326065b0cba2a945109225181a38ac1a614d118f018e0af011b62892511ca25117b232222c450782392b9c2ddcae595c72b82396c49e891d12704be445d086524b805ac3cc08b01cce00c04c715c92b9850cc0040c96⟩,
⟨664,0x9281e205801f80c004000c,32,0x4c65180230148f05300a98173072b056805ac3cc06e900f4002092e08b11160399c4c715c9141e5730a19823916ee572cae395c10060396c64b12f9⟩,
⟨692,0x9280ca0580280124060029,12,0x2954523c16b02c103b61d544580e6705cc01e80040c96⟩,
⟨842,0x9282da0f102c0140060029,23,0x312c3378188030252a8a4814d529b253684c700081160399c64b0a0f2b9850cc11c95cb2b8e57040180782⟩,
⟨880,0x358e24a03e819007c03c01800a4040008,18,0x5e60c4c29300a6c30f861c135431d445888b01cce26385bb8e5b25f205a80040c96⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨845,0x4940f102c014009803001680a404000c,31,0x31300c415e02918529c1a6834c069229481b807aa131c22c07338c392b96571c14c016a05cc01e80040c960568283cae080302b9850cc11c834a⟩,
⟨936,0x19d112502a00e6064,10,0x7130bd818962fe062412f9192c572cae395c1⟩,
⟨1039,0x4940f106c83340f806602800c0052020,54,0x247810115d40aa800d821c0c3e5780374091f2b9e0a9814e95dc291652605ed8bcf17984970add95be2b92573814c0263056022c404a8307056a0ea03c1016a05682c88173098e141e5730a1982391160399c03d000816ee572cae395c10060396c64b12f9⟩,
⟨689,0x24a078836419a07c02800c0052020,70,0x53403e826ee145c55282aa20dc277c4ed0083167a0b6416a938925c0502c0bd9449295451dc63795e0291e523018782b103141d585fc840f2b7656f8ae495d62b9c1e701a6834a151e30e41890263056022c404a8307056a0ea03c1016a05682c88173098e141e5730a1982391160399c03d000816ee572cae395c10060396c64b12f9⟩,
⟨689,0x12503c41b20cd02800c0052020,20,0x6e0247815882b4131c572cae38298012a2c881730a0f2b8200c0ae61433047201e80040c96⟩,
⟨692,0x9281e207d01f00c0052020,26,0x160948d0ebc526830f861c18ea22c44580e67131c2ddcae595c71cb64be41730a0f2b8200c0ae61433047201e80040c96⟩,
⟨783,0x12503e41e20ec074039c19e0cd,9,0x11471cc449f8711925c1cce325898692f9⟩,
⟨842,0x6c8b58e24a0fe04701fa0f907883941b20cd010006002000c,19,0xcf008282aa169a41b8862130727c626380040c962b7656f8ae495cc28664c3497c9389⟩,
⟨692,0xdd509281e20d906680c0052020,72,0x11dc31904960909126c26ac608923d18ee314c9cc9225250049b8ac9159b2b4e5698ad215a90694502c187830728864e24a36947729ce53c0637948f2918522ca4882c1261a50e43af1425289257604c708b024b8399caeb15ce05cc01e80040ad108c02a9450c82b1141e573011c8b772b96396c64b12f92866571cae0803005680a6004a8b22⟩,
⟨689,0x9281e20d906680c0052020,41,0xac20678040414e82aa060c5278a48947c0438187caf002b408c00ac4173007a0010497045888b01cce2638add95be2b92283cae6143304722ddcae595c72b8200c072d8c9625f20a6004a8b22⟩,
⟨540,0x12503c41b20cd0180080020008,56,0x3b600545ef816e1c622b085a68619067804042e402aa0438498092e15bb2b7c45ecaee14470c7051f0a4f14ac25c0187c14c0095164422c44c7030728de5780a2491910e560ac4ae495ce141e5730a1982391160399c03d000816ee572cae395c10060396c64b12f9⟩,
⟨692,0x1b4ed9089282000fd07903c41d00d90668320152088,34,0x79c8f2a04644ce46dc8dad27543e5891c934220424be890f95912ae25694a8095342a6254cca98152f1d6a396c00580081c3e49707338c96232245ec97c9389⟩,
⟨149,0x4940f106c8334060020,39,0x98c230021c05e80ad0a31061f0c7057808db15dc28725124a23944a23221cac1588298012a22c44580e67131c572450795cc286608e4ae70b772b96571cae080301cb6325897c8b22⟩,
⟨218,0x1babda709281fa0f106c80c0040008,58,0x525065a13902b745878b4d03ea1a4006d119117ca2f903958bdb0628575cae70638292252d8a6882d5055400c4a31015a28f82638183946f1160399c03d15bb2b7c572460402d603b20020a5615e01644285c538809516ee572cae38e5b192c4be450795c100605730a198239⟩,
⟨218,0xdd589281fa0f106c80c0040008,63,0x3dc47cf83e80a2e5528837159e24d8183063c09ab123e19bc14e872b25d4510c8c894472bb8036860402aa05ac00c4458926024b856ecadf15c91644076450b863828c45244a4f14ac060e51bc50795cc047222c0733807a02b451f0af00a71012a50cc004098e16ee572cae395c10060396c64b12f9⟩,
⟨540,0xce889281e20d90640070030009,31,0x54d06c09572236c0ba481094470d20464470f872b05540b981718e5b25f201e8004125c1cce3258add95be2b92283cae614332b9c572cae395c1⟩,
⟨218,0x375624a0788364060020,30,0x3f08c700c3e036810e015a060e51f0a3795e000f4002045888b01cce263850795cc04722ddcae58e5b192c4be453880952b8e57040181433⟩,
⟨149,0x24a0788364060020,33,0x14aa00ae523c3af831405cc1cacaee11912b9e512406d0a71012a2c8803d00081160399cae48a0f2b9850cc11c95ce16ee572cae395c10060396c64b12f9⟩,
⟨218,0x6ea84940fc0788134060020,63,0x383c55285e2078019402f709aa123c18e463795d62a4a5244a67949a291a017850b94aa2bb01d7c2ca82aa0062518002202e6131c05a8add95be2a2656782ef930d012a0c1ca36948f06281cac8c894492b925770ae795ce141e5730a1982391160399c03d000816ee572cae395c10060396c64b12f9⟩,
⟨540,0x37adac8d4de68c49419e0b002000b60500268080038010,20,0x1c1e31dc2f103c0165c17fc552865f0ca056f8ae495cc2bac573853f8b772b96396c64b12f9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨664,0x37559d112508a43fc0ff07e83c419e0c6,24,0x244a505891f940b25963950933139624b85724ae61433261a56489750e67192c5094a2495ce2b96571cae092f9⟩,
⟨218,0x375424a0788134060020,72,0x229250747118bed05922a9414c128118ee26ac10e00da0b2a27b0155005e055600c40220a1703b24970458898e2b7656f8aeb15d8284a56700b502e60ebe544ca92959e2b5456642ef930d012a5244a6794aa28c00c1ca36948f06281cac8c894492b925770ae795ce141e5730a1982391160399c03d000816ee572cae395c10060396c64b12f9⟩,
⟨540,0x1baad37674444221d0f803fc1fa0f6078836019a0c1,23,0x44b888c140b24104c9091c1239245048fc96592dd260e510c9c492e0284a4c34a2495ce2b96571cae095a5⟩,
⟨664,0xda76c8b58e24a0b005200fa0680278124040008,12,0xcbe2cb0557005e143200204d50b771cb6325897c898e⟩,
⟨540,0x1bd6dd5674449417c0b005201fe0f106c0334092020,51,0x2fa45ef891a270e3034631939924cc4e589bb8aa5053026a848f0c6f04384a04935098e24b8399c5bb8e5b2bac5760a12959a05cc01e80040c960ebe1cac8c895c92b9850ccaee15cf2b545664ac9159c0bbe4c34a2495ce25f2572cae395c1⟩,
⟨218,0x1baa12503c4060020,85,0xf131a6840bc5528dad0bc402f4137846009d216f8155109a21861e383d512c425ba4c1c03a06170c324ba8a21938925c026ac45d063918ee087053880da060e5268a3014aa28da533ca75148d291e5230a4895a52b3e549418a02e62b345664acf072b0bbe57708c8930d284a573ca24807a0010497045888b01cce2638add95be2b92283cae6143304722ddc72d8c9625f25758ae715cb2b8e57040180095⟩,
⟨540,0x24a08003f41e40f1074033c19a0a9,32,0x27684e088a38aa3272844e068c8d0f2b4a4500ab191101d605648ac815912b1e54d090b1225243e4ddc9c49260157456d070f925c1cce32588bd92f9⟩,
⟨664,0x12503f41e20cf04000c0040008,53,0xe7d1f6434c46b88d111edc0fa028b8690055400c40ad0a71043846d8a1c9447289445ec8c8872b053a263892e15bb2b7c5724ae7063828c451f0a48949e060e51bcaf000da141e5730a1982391160399c03d000816ee572cae395c10060396c64b12f9⟩,
⟨540,0x33a224a08e04001fa0f10678124030009,44,0x1ee20ba48e7069023da0aa8912815a2b2229c4a98821c1d6a33948db15dc2872511ca25117b23221cac17302e305e8263803d000824c0497073395bb2b7c5724ae614332b9c2ddcae595c72b82396c64b12f9⟩,
⟨689,0x4940f107402f015209d0408134060020,30,0x31a05171edc1a405e1917b2b7656f8ae49462060e51bcaf000da141e5730a1982391160399c03d000816ee572cae395c10060396c64b12f9⟩,
⟨692,0x12503f41e20e80678134060020,75,0x17881c090e516a84b9810d85952b54515c981959917ac2f341d404da24d84a0430614430eaa0aa015902c1054c05a80d8872b0562002c4588095290052449700aba2b6824e048f926a24b84e5863c09ab05300aa80ad098e00620870a3e063828c40c1ca3795e001b4283c11c88b01cce01e80040b772b96571cae080301cb6325897c95bb2b7c5724ae61433⟩,
⟨783,0x49412807883a4060008,18,0xa2391b623221cac1608c0825f222c07338c962b925730a1995ce2b96571cae08030⟩,
⟨540,0x4940fd078833c060020,42,0x93613002b1e06c49cc8e4626ee4e2453882b4061e4e5863c09ab053008704c7125c012a18e0a3e1491060e51bcaf000da141e5730a1982391160399c03d000816ee572cae395c10060396c64b12f9⟩,
⟨664,0x12503f41e20e806682a0060020,69,0x111817a84c908981238246a3ff891f8db225964ebc96e930725f449b0aee95922b4a54fc63c0c3e2b385668acf09ab17ac0ea0379130428860a74337875505640b0415302e602d406c4395807a0010497045888b01cce2638ae48a0f2b9850cc11c95ce16ee572cae395c10060396c64b00950c705244a4f15e001b44b8097c9389⟩,
⟨692,0xdd5edf364224a08003f41e20e806682a4102061,21,0x13241c6245a4a069232283a38ac72309be18f02f0c4d5898e24c049707338c9625c04e248bd92f9⟩,
⟨783,0x36f9b2112504001fe0fd07883a019a0a9,17,0x13241c6245a4a069232283a38ac723126a24c049707338c9625c04e248bd92f9⟩,
⟨664,0x9281fa0f10740334060020,46,0x3e58b500f1c2cb43d5065f0c322abc32b88ba18f00c3c32606170568511ca251191053022c44580e67131c5724ae70638293c5344a7a95e001b42864552821c141e5730a19823916ee572cae395c10060396c64b12f9⟩,
⟨692,0x24a09403c41d2030,20,0x288e46d88c8872b02f830204c712f900103258ae48a0f2b9850cc11c95ce2b96571cae08030⟩,
⟨783,0x1b22d6389282c007f0278134092020,10,0x51806500ca226ac4c70a1916ee396c64b12f9⟩,
⟨842,0x3645ac70b003801000610278134092020,4,0x146019403270a19⟩,
⟨845,0x88014009a0490180080022005,3,0x2281318065⟩,
⟨689,0x4940fd07c03c4060020,42,0x158834a03625128a6892e005540d3450c8aa5043851880ad0a7105300ad0a48947c131c0c1ca3795e001b4283c11c88b01cce01e80040b772b96571cae080301cb6325897c95bb2b7c5724ae61433⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨149,0x9281fa0f1018008001a008,66,0x91a8f4f1ee22f583ca02a80564024804888b124c04970ae3063805540d3450c946202b451f04c7030728de01e80040b771cb656ecadf12ea2a945678ab5159c2608025463c030f0cde29c414c02b4154a0870a6895cb2b8e1d54160872b23220ac497c95c92922578006d08b01cce325850795c100605730a198239⟩,
⟨149,0x4940fd07880c0040008,42,0x16809dd16360d7800d809507501d5416088b01cce52b0a5b0a19154a08705bb95cb1cb60764538829805685244af000da2b8e19bc50795c1047205a8395919105624be4ae495cc286600c00040c96⟩,
⟨149,0x24a07e83c4060020,16,0x5cc0254395919105624be403d0008192c572450795c100605730a198239⟩,
⟨540,0xce889282380ff07883a00fa0490100078030009,25,0x10eb21780f00155117b067c1cac033806205cc0b8c03d00082b7656f8ae495cc28662ddcae595c72b82396c64b12f9⟩,
⟨149,0x12503c4060020,66,0x19b008f02020f00875826f0c9847c85529208272c312c912144a1c5645ec8c8872b053a08700b4816b0fc21e6043285f312702474459893d0c2831c030f809505680c1ca68949e292251f0a3794620c70578006d007a0010497045888b01cce2638adf15c9141e5730a19823916ee572cae395c10060396c64b12f9⟩,
⟨218,0x19d112503c4152021,40,0x1c1454bc672867d0bc434446c091b62872146033f144728941a408bd91911c3e498092e0e672b9c1ad02f402aa0b86107829d0b772b96571cae08e5b192c4be44c715bb2b7c5724ae61433⟩,
⟨540,0x12503e01e2030,17,0x15e0292251240d8898e00103258ae6143304725738ae595c72b82036804a8030⟩,
⟨664,0xdd56a6c49414808003c41600910340124042008,37,0xa7100ae358459115090bbe552435710f21a5a36bc87085e20a303544004126024b8399c35a05e821780aa82e1841e0a742ddcae58e5b192c2638add95be2b925730a1992f9⟩,
⟨664,0x6eab3a224a0a404001e20b00340124042008,33,0x15491c145448a8705e219961a78adc867e07d00a60930125c1cce1ad02f402aa0b86107829d0b772b96571cae08e5b192c4be44c715bb2b7c5724ae61433⟩,
⟨689,0x19d112503c4162021,30,0x1988fe61b5a178833f03bc247e47707cf925c1cce1ad02f402aa0b86107829d0b772b96571cae08e5b192c4be44c715bb2b7c5724ae61433⟩,
⟨664,0x1baa12503c4060008,24,0x2954523c14c02c10ebc22c07338c96141e08e4ae595c72b821cac06d15c92b9850cc986821c25f20ac404a8030⟩,
⟨692,0x69bb3a224a08002c0120021,29,0x15491c145448a8705e219961a78adc867e07d0498092e0e670d6817a015505c3083c14e85bb95cb2b8e570472d8c9625f22638add95be⟩,
⟨664,0x24a07e03c4060008,66,0x55d8a8016444c04a688c702bc00a6020a08b02b9c1a14a1c866f0e56036835715461ad62d5078d15202a8a36bc6968a1714e23584a84954921e443842f105181aa217a0930125c1cce42f015505c3083c14e84c715bb2b7c0ad0158930d0438572435a009516ee572cae38e5b192c4be450795c100605730a198239⟩,
⟨48,0x9281e2030,60,0x24ca428414c13c4260210501730f131e3435aca9015462a8a1ab88790d2d1b5e43842f105181aa20ad015894390cde4c3410e072b01b442f015505c30a7417a020f06b4012a2ddcae715cb141e571cae08030047256ecadf15c92b9850cc4c70e5b00f40020458126024b8399c64b12f9⟩,
⟨149,0xdd4ec884940fe07c83641aa06403080c0052008,32,0x117c05ec5e614f018ee5780a459491143a0c4c1888a0f040c0ad462595cb03aa41889a9098e00f422c0733803002d40020ae60e270f04325897c8b22⟩,
⟨218,0x6c884940e604c01840b405802480c0052008,17,0x17b2bc02874a4881800582572c3b801d5039c29144c700081160399c64b0030⟩,
⟨540,0x3755ba9d6389281fc0f207301d80e406102400c0052008,24,0x45c1b5445c0bf5125022e8a5094f018ee522ca4886e113520b045f68c2b0eda263800580081160399c64b0030⟩,
⟨218,0x6ea7645ac7d3766e849419e07f03c81cc0db04c01d80c806102c00c0052008,27,0x35ac2f1067e0bd0146014e89ab02625278a488c782bc008700d282b51896263897c88b024b8399cadd816a0010325806d0b3d⟩,
⟨218,0x3753b22d3766e849419e07f03c81cc0db04c01d80c806102c00c0052008,12,0xd540128ae095c72b96036800408b11160399c64b098e⟩,
⟨149,0x1ba912508743f00fd07c83c81d00d903080c0052008,44,0xd3a0a64ae08770058226aca488c782bc0306482d8bbf1aa203689d4809517d64a0493f0c53252449f0937144326202638458126024b8399c01813fa1cb654800b500082b9257307138b221c4c4be464b0782⟩,
⟨218,0x24a07e03e41b209903080c0052008,32,0x622572c50795c72b8256e8adc83e8083c187c37482a62922578060c905b177e354403d125c116222c0733898e006005a800415cc1c4e1e0864b12f9⟩,
⟨305,0x49421d07c83c81b209803080c0052021,47,0x1ffc0c194de29545234a478a1d0eb60c4c1888a0f26a4312c9d493c42b9635ac6b390e12b8e1788ae085180cfc1aa829d05e80d0a1ad04c7007a001022c092e0e67006056ec9fd0e5b2a4057307138b221c4c4be464b0782⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨558,0x1b21d6389283f012907e03e41e40e803080c0052020,34,0x5ef81be28302194aee12b20c382478ae78c2b0eda4a04988949a18de578031c948d2918524400408b111602638930125c1cce00c0aeb0c4b1c4c4be464b0782⟩,
⟨149,0xd90892843a1f807c83c81d00d903080c0052008,26,0x30f87730dd20b04153022e2b96571c025013101b4025471312f924b822c44580e67131c00c03c1016a0010325859115d6⟩,
⟨149,0x6c8449421d0fc03e41d00d903080c0052008,26,0x16782062b8e0368ae5926e275e0954a1b13cd27c831209de809525f201e8004125c116222c07338c96131c00c03c10b22⟩,
⟨149,0x364224a10e87e01f20d903080c0052008,34,0x3ff8183143a312c50795cb040c07544d48bbf185a5760a6f14aa28da5780a46948f29220b049ad0c08012a263800408b01cce00c0ae60e270f04325897c8b22⟩,
⟨569,0x1b2012508741f20d903080c0052008,16,0x9404c4ae38d512b963d4ca1e95ce25f2002045888b01cce32584c70b22⟩,
⟨74,0x34d824a04c01840b0008,9,0x6aa0094570400408b11160399c64b098e⟩,
⟨664,0x358e24a07980c0052008,11,0x954a1c8c4800f4002045888b01cce32584c70030⟩,
⟨689,0x1b22d6384641e40f002080a4048008,4,0xee6578015e146f⟩,
⟨719,0x3643a6dce8892845a0f907403640d206101800a4040008,34,0x9360c780fb226ac37493ad053a0a989a91354293c524450795e00eb61dcc92e08b11160399c4c7003002d40020ae495cc1c4e389814c15cb2b8e4be464b0782⟩,
⟨783,0x6f5b53624a0fe06702c010007e83e41d00db0540274122080030816004001f,16,0x14e2194877b86011dbe4324936109b1cb649707338e27192c42f07b712f9⟩,
⟨880,0x6b234da19c0a403e41b20d505e028013a0910340184010005,8,0xae29c45078f6d26a4573059115c7⟩,
⟨783,0xce8892843a0f9074036413009103080c0052008,65,0x7ff03062874507935427520dc01878c6f0c3817cc2f10d5e1edc42f027480741352184861694de293452a8a6795e0291a523ca4882c1059e56ec9fd0e5b2b98389caeb159d2a3e5678ad2959a012a08e4625815e1162094c1588e2625f21e080b50030131c01e800401310530572cae3804a1160399c64b0b22⟩,
⟨936,0x1a6d12503e41d20d903080c0052008,29,0x7ff03065378a5509a9143a5234a478180141e0b049ad0c08131c00204580e67006057307138b221896389814c12f9192c1e08ae595c7⟩,
⟨149,0x33a224a10e83e41b209803080c0052008,35,0x18244d48c2d2bc05244160830f059e567404a82390a2e094c1588e260f0405a8018098e00f4002009882982b96571c4580e672b764fe872d8c9625f20ea00250b22⟩,
⟨149,0x24a10e83e41b209803080c0052008,16,0x34a02541588e260530572cae3804a131c4be4018078202d4002064b0b22⟩,
⟨305,0x6a734da24a06401c0060029,10,0x18895cb141e571c03d00081160399c64b0030⟩,
⟨149,0x12508741f20d903080c0052008,35,0x1a7414c95c1026226ac63c126c2752300060402c1292257809880c2d01b44188832105b177e025411c898e1cb622c092e0e67006005a800415cc1c4e1e0864b12f9⟩,
⟨171,0x34d824a07c83a01b009903080f8060029,26,0xacf102a260816f8275061f015610781f415b92b74570445888b0131c498092e0e670ad830b45df8f531aa2325897c8030⟩,
⟨150,0x19a212503e41d00c904c81c80cc06101f00c005200e,21,0x103a262013a830f8096083c0fa0adc8008116222c0733898e0ad830b45df8f531aa2325897c8030⟩,
⟨218,0x6f5c4940f9079032413208103a00c0052008,17,0x4b30510367848f8c7b25f24970458898e02d4002060402c1292222c07338c96⟩,
⟨150,0x12508741f209903080c0052008,60,0x23ec331098885e2207417a035a029d01b456e804b0f39075c395464f8be517de1bb46258c2a20ea345452295cb0262571c0558c080dd21bc815902c1054c5278a4895e0185a30b87a98bbf1b5a354492e08b11160399c4c7003027f4396cac5816a00105724ae60e270f04325897c8095⟩,
⟨171,0x49421d07c83c81b00c905302600c2021,37,0xd5e250a4c44a0c138a2802397c64f8232198835ac6b38d2d1b5e43842f10518076e1a0433f053a0bd0107835a098e00160020930125c1cce56ec9fd0e5b192c4be4a901578⟩,
⟨218,0x34db9d112508741f206903080c0052008,73,0xf711f260fa03d0826206982a943dc010501184e5490382881caa55289350be517c82fbc9428c780dda30a828b9443135626a448f8c7b060c187c14e80ab0dd21bc815402b2054c5278a489462141e57803ad877300f422c4458098e24c0497073380302b764fe872d816a00105718ae495cc1c4e025404b15ce1896389814c12f9192c1e08ae595c7⟩,
⟨569,0x1baada76b235379d112505c02000f9074036019209104001a0074030,21,0xaa51b261fc4aab0a712b38395c94f940b1d901f78689126024b8399c64b12f9185a5738ae58030⟩,
⟨665,0x1a9bce8892843a0f907403240d006101800a4040008,82,0x8020e5f250243982b512c4216c47788ef8f4a2b4a1f3ca8f959a0f1c4a1495190fc21c21ea863784e3160c16bc2f106190c3809cc09482fc023c048808005bd0a2e56e4304823924e2498092e15bb27f4567cae495cc1c4e025404b02b102d45750a6f15dc187a312c71302980f0401d003d00080c2e26a461695e00060396c45886122922263897c95d62b9c572ca4d148d058222c07338c96⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨665,0x69b73a224a10e83e41d006101800a4040008,75,0x187063785f3259617889748f971abc4a0493510f424f24a6863b8c111edc42f03048b3d06521ffc27485170a30017850e8146141e0a64309061700e801e8458926024b856ec9fd0e5b2b5457307138095012c5758158816a0010522ca55148f29345378a4689a9185a5738018098e2bb830f4af01491058203684580e671896389814c12f9192c1e08ae595c7⟩,
⟨719,0x24a08003e41d00da06c027c13a091,7,0x49e46af0e5b25f249707338c96⟩,
⟨665,0x34db9d112508741f20e803080c0052008,56,0x194e34001db8ad1141e20100f71311059e43f07cb8f131ad634ec6968daf21c2178828c06810cfc14e82f4041e0d680a644c7000824b856ec9fd0e5b2a4057307138095012c30b4ae700302bb830f4af01491058203684580e671896389814c12f9192c1e08ae595c7⟩,
⟨783,0xcdd668c49423108002600c2021,10,0x6af05e20d0219f82f4098e1cb6325897c95bb⟩,
⟨218,0x1a6dce8892843a0f903080c0052008,70,0x637930716582d3432f830f2b4a5668acf0b5403e84b98940926a18ee05e46068c1116181ff83ff851800bc07b850e8146141e4dac14c95dc135230f461694de2954533caf0148d291e5230a4594910582036892e08b11160399c9fd0e5b2b5457307138095012c5758ae702b102d40020018098e1896389814c12f9192c1e08ae595c7⟩,
⟨218,0xd36892843a0f903080c0052008,57,0xd5e0fb4182493c89a90da218489b58c2d0eda1368a4d0b3d2bc01790139827c15ba047c17e011e0200283c02585182b720b34355019e2b74036862582b11c4c575814c15ce2b96571c72d807a24b822c44580e67131c00c00b500082b9257307138782192c4be404a8096⟩,
⟨500,0x19a212508c4280129080027c13007103080c0052020,15,0x35783ed06091352396c97c88b111602638adc811e0a30399c0040c96⟩,
⟨500,0x34d824a118867828012908f04702000980308164060029,34,0xa505d10b9016ac2df0f131abc3dc82b2854c183230b40fa003021c2396c97c8daf00f022c04c7007a24b8047828c15ba1cce002064b15e0066e1aa8ae08782⟩,
⟨149,0x12508742000f903080c0052008,56,0x438310059995cb05900754940928525585060a008da92b3c07d093015202a7401288708e5b1b5e01e003d0e26141a073804a925c25f204a4af003370f045268a3c147f04f8138815304da04e6040035505570a3056e8ae0809601b405a800408b11160399c64b098e⟩,
⟨149,0x92843a0f903080c0052008,26,0x6278b052bac184804a949a04f804a42ab8100066e146035515ba2b82036804b016a0f0426380040e5b25f222c07338c96⟩,
⟨150,0x69b04940f904c0184050008,4,0x16421cb402512f9⟩,
⟨218,0x6ea73a024a0a004041f20980308160060008,12,0x28de013030906aa2b744be400408b11160399c64b098e⟩,
⟨665,0x66e849410105482600c2021,6,0x28c067d0a74263897c8c96⟩,
⟨956,0xd916a6f3a39ba12506783201600a004041b60c905d026012208802c00c0040018,20,0x23883bd865a0d2009d619946b58e5b116049707338c9618f649244df898e25f25724ae615d1⟩,
⟨1039,0x1bd7d646a6f3a39bacd1e5d84941900a0040419209d04b82200e206102c0154074030,24,0x7d039dc05f0a710f1c07d43d509210bdc17886d78d32001022c092e0e67192c31ec4df898e25f25724ae61462⟩,
⟨956,0x37afb22d4de74737424a10e867028010107b036c1920a904e82600e206102c0154060008,43,0x11ac1f4026607780df49280edb1ffa3a5820795202a74270c4e209bf1c3e574430b8c7b1cb65188a68804c1162263828b825328de01e80040299116056ec68c0e3724c0497073392f92872572c9248c96⟩,
⟨956,0x37afb22d4de74737424a10e867028010107b03a01b60c905482600e206102c0154060008,24,0x7d002c474585cf0b9013ac27483bc131c4be492e0c7b28f8145c129946f00f4002014c88b01cce56ec68c0c96⟩,
⟨1039,0xd4de5d849421d0b003c01d00db06482a413e08003081600ae020,12,0x8300fa06620e8b1b5e396c97c8e1f24b8399c68c0c96⟩,
⟨218,0x49421d0a004041f20a904c0184060008,71,0x22e01d2878e18d20e043d5061c09a417f42f705f30bc4103c57083bc2a3654c09d70e1722824d489aa0517141e094c02614f529a25200a37821003dc1848309861701b401e800408b1131c00c0add8c7b24924c4098895d62b9c387c92e0b2127be4f708c795d42872572cae38096012a5724ae615d10c2c0a649fd0e5b25f222c07338c96⟩,
⟨956,0x1baad63892843a0f906481fc0e206f,7,0x2fb472a8bf5182249707338c96⟩,
⟨218,0x24a10e84041f20a904c0184060008,63,0x460c5388c0d17be26584cd891216022be856e88b807782cf49d7114126a44d5045d091e141e53a8a780c7718de57700f714992930527861e8c170c280368ae60c4b2872574430b029927b84f788c78e1f131c0020458125c1cce00c09fd0e5b192c31ec924931026224be4aeb15ce2b96571c04b0095⟩,
⟨1048,0x1bd612508742020f904c0184060008,45,0x92c09c42b7413982cd117051aca78149a29300ef045d061218ee22c463d95d62b9c572cae3861602001460add02100060283c0f706140d541cacae488b01cce4c44988098e0010573071380da192c4be404b0095⟩,
⟨218,0x12508742020f904c0184060008,45,0x92c077831a430e04de09c42b74139804b059a53d4a4f146f0830283c10801ee0200185030b05180d5456e839595c92b98389c06d15d62b9c572cae38096001022c44580e67192c2638018009518f64c4098892f9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨218,0x92843a10107c8184060008,34,0x39595ba1b8056e466583e82b9219fc34f041e2b981850ae88c2d185c3d4c5df8d5101b44c4498809bf24922638458125c1cce00c0add93fa1cb6325897c8095⟩,
⟨692,0xd3766e849410004c8184050021,25,0x3310bc445dc8b115b905681cac1f40fe60d3a36b46a88e5b25f249707338c960d6817a015505c3083c14e84c715bb⟩,
⟨692,0x69b849410007c8184050021,19,0x178834e072b0a3019f835502b40bd042f015505c3083c14e84c715bb27f4396c64b12f9⟩,
⟨1048,0x9282000f90780184050021,23,0x178834e05180cfc2efc6170e282ba25730ae482b421780aa82e1853a0bd010784c715bb27f4396c64b12f9⟩,
⟨1117,0x1ac9cd189282000f9074033413009103080c0040018,34,0xa2188d20c3e3db885e05f309d617887460ce21c5a56787c50f911a2222c4458126024b8399c9fd0e5b287638a097c8c96135230b8018098e293c5780aec15d1⟩,
⟨1327,0x1b50d3789281fa0f906c8334152048,7,0x46045080a1325f249707338c96⟩,
⟨1356,0xd4e892843a0f904c0184060008,60,0x1a5442d02f1002e0a5e039863803ae168e2d485aa02680cb61974235811307d01174add05170c2e01301298a7229a25278a3794622bba19504d495e0164230f88db8e5a185c57607140c4d28765744ae6007a0010497045888b01cce2638add93fa1cb6325897c95200830036804a8030⟩,
⟨230,0x6b27539a6d12506782000f907802a4130090030808003c008,43,0x38345aa135822ee19745078e1308d6039885a10e121780fa02f115ba0226145c026025329a251bc4d495e0185c5760626943b2ba201e8004125c116222c0733898e2b764fe872d8c962b922c848c792f9⟩,
⟨1466,0x1a6ece8892833c11008003e41e40a904f82601200500180080030008,22,0x8bb8f161c2642d085e04e9075c0220134026600100fa028b95bb27f4438472d92f91b5e49707338c96⟩,
⟨1467,0x6f5c49421d07c82a413009003080c003c008,41,0xcc41a30283c23784600b7440006d790e107d01788add05170098094ca37946200f4002045888b0131c4980add93fa1cb6548020c00da0060571c04b00952b92153070f925c1cce325859092f9⟩,
⟨175,0xd37674449419e08003e41e40a904f8260120080030814006002000f0060022008,30,0x84291771ff2384c85a10bc09d22d50057865d0c2e5338a4e145f28c016e800408b111602638add93fa1642438472d92f91b5e49707338c96⟩,
⟨878,0xd3765d849411904801c40c20580180080022008,30,0x1d2832106dc022432d861704d00998a66949c28be537ca6b146b28da51b0a35146900f4002045889a908b626384580e671cb6325897c846b⟩,
⟨175,0x69bb3a224a0cf04602000f907902a413009004001840a00300100078022008,15,0x1788057804c04a601e800408b11160399c4c713fa1cb6325859092f9⟩,
⟨175,0xd37092833c10007c83c815209804801c40c20300100078022008,30,0x2d78d2a21c22d5004403ae0bc4197413182682b725334a2f836e28d651b0057846b08b60020458125c1cce4fe872d8c9616424be44d4898e⟩,
⟨878,0xdeb6b23539a6dce8892843a0f907802a413e0610280080032008,45,0xc6f0a6a49b056e8c7715582abc55293a919884d489aa0d18141e0174595865b0cba396caeb15ce1c3e463c62609a9185626388db94392bb05780ae595c71b5e4970a66946b04a601e800408b01cce325859092f9⟩,
⟨230,0x49421d07c82a413009003080c003c008,38,0x6620d18154a283c5550a1d06dc36bc2f115ba0a2e56e41f400af287230acaec15e00b760398add93fa1cb64be4a90041801b400c0ae595c7012c0254ae4854c1c3e49707338c96⟩,
⟨878,0x1a9cd36e5dc49421d07c82a413006102880c004001f,49,0x600096a31dc2bc926c167a4ea49a913540b90283c30c85e5236e31bc50e89a92872187061595d8293851c0a3e95e028da51a4a3784dd02ca002092e08b100604fe872d95d62b9c572cae38b21231e4be430185f31160399c64b098e⟩,
⟨1466,0x1babda76c8449421d07f03e4192061017808003e011,14,0x5f78e550f9a30441c2839524b817cc4580e67192c26ac63c098e⟩,
⟨878,0x1a9cd36892843a0f9054826012006102880c004001f,39,0x1e380e305ba0f5423d82f8126c275251bc9a913540c3e5780a1c8a0f184030ac6150c2e08c011ac1f4036e0010497045880302b9c572cae395c9231e4be430185f31160399c64b098e⟩,
⟨1466,0x1ac7d37092843a0f907403581a80c904c02400e0061018008003e011,26,0x3c707aa11ec07182dd05f028de49b030f95e0275e30ac6150c2e25f2002092e08b10060573830185f31160399c64b098e⟩,
⟨1467,0xdebe9bb3a39761250240100050018008003e008,11,0x1794017149e28c4002045888b01cce32584c703e8⟩,
⟨1519,0x1ac8d4de5d84941ce0a0836c19209004001840b0050018008003e008,21,0xa9c26da4d1472f0b54075c2a94538865d04d009b402394cf28be5270a4d80081cb6325897c83e8⟩,
⟨1466,0x65d849421d07c83241520980480184060008,49,0x65d0c00533863b945f24d800b863785e50c3817bc9d795d12bb057802dd845b135216e89a91354233a002072d925c1162558caeb15ce2b96571cae48b21231e4be42f988b01cce32584c7036e01cc153004b041801b4025401803e8⟩,
⟨1519,0xd916b1c49411103881840b0050024808003e008,12,0xcba17fca67025728be396c97c807a001032584d4898e⟩,
⟨1467,0x69bb4db976125032012007103081600a0049018008003e008,25,0x149d2956183404a007504cc17bc60395d82bc016ec22d89a9131c396c97c807a001022c07338c960060572cae383e8⟩,
⟨1466,0x32ec24a10e83e41520980480184060008,44,0x17ca1c4416a84950128024c046016e005c0998add14ac28c41460af00c4b029030ac6150c2e0b76283c2dd03e8001022c44580e67192c2638ae715cb2b8e572459092f906dc03982a600960830036804a8030⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨230,0x24a10e83e41520980480184060008,60,0x200d8c4e900be14fa2b743c705ff0bfa1ea836705d60cb6197430c85e50fa826a461595d8299a5270a2f94532bc051aca36946c28d451bc08015ba02ca145cadc85ba06dc17cc30180e6001022c44580e67131c56ec9fd0e5b192c106006d00302b96571c04b00952b92153059092f9⟩,
⟨1466,0x1a6ece8892843a1c008002c013e091,7,0x38287b9126024b8399c64b12f9⟩,
⟨1519,0x6f5b75224a0fc05002000f907903a01520a00488184060020,16,0x18de1870a21893d11a435c06b788b111602638716925c1cce32587c512f9⟩,
⟨1549,0x1bd6dd4e9bb3a224a118087441214008003e41e40a904e026012208003880c003c01d,20,0x2ae31983cc08ba0fb417882dd0008116222c09fd0e5b1c5a49707338c961f144be42e4098e⟩,
⟨1549,0x6f5849421d0a003e415209803080c003c008,45,0x146a0c1a0a2c2f204eb1ee43db81e005ef11604fe872d841801b45758ae4854c164211dc4d48c2b00602638a9a159c2a643ad4aee15cf24b8399c8db94392bb057807c512f91a22039864b15ce2b96571c04b0095⟩,
⟨1549,0x37ac24a10e83e415209803080c003c008,33,0x5ba0bc456e8026146b2934183471694392bb05780004125c116222c0733898e27f4396c64b041801b400c0ae595c7012c0254ae4854c16423e2807312f9⟩,
⟨1555,0x92843a10007c82a413e091,12,0x1ae040007b90daf21c2396c93012f91c3e49707338c96⟩,
⟨1549,0x24a10e83e415209803080c003c008,20,0x9851bc2f1060d001022c44580e67131c4fe872d8c96083002540180b2125f2184c07300da⟩,
⟨1565,0x6b1f34424a08003e41e40e80548260122061018008003e008,29,0x295078626a42f78c2b29385780a36946f0098002045888b0131c00c0aeb15ce164211dcace15321d603e2897c8d111c3e49707338c96⟩,
⟨1590,0x1bd6dd4e9bb3a224a11807e02320f907903a015207103080c004001f,26,0x3e7093118a61e38300126e0f54319863785ee0c2e1870a4e14f028da51a472d92f924b822c42f988b01cce32584d4898e⟩,
⟨1519,0x1bd6dd4892828010007c83c81d00a904f026012208003080c0040018,17,0xf6e09d617bc4c708b027f4396cace15321d603e2897c8d111c3e49707338c96⟩,
⟨1592,0x125088443a1f808003f41f20e805e02a4138098,11,0x406089508d724f849b8458125c1cce32588c792f9⟩,
⟨1593,0x6f5849421d07c83c81520a104c0184060008,70,0x1c783a0179e1e380a504800cc224480ab85d318de18e02e402aa020a3db84de95bb27f4396c23b85f32a603130a4c149b28ee53a8a4c94cf293817bc12986362b741874ace15322a683ac07c50d111c3e497030695c90a9801e800408b01cce325859092f9135230acaf0098e236e184c07315d62b9c572cae380960830025401800da⟩,
⟨1565,0x37ac24a10e83e41e40a904c0184060008,58,0x65b8ad114e21974329060018ee499070a0d701ade18e4a67949c0bde094c31b09a92ba230acaec15e0131c396c03d000811605758ae715c90a982c843098ce224c054d0ace15321d603e2897c8d111c3e49707338c962b7418748db860d01cc572cae380960830025401800da⟩,
⟨1590,0x364224a0b005002000f907903a01520a004f0260122061018008003e018,38,0x5a68edc0cc23bd830004eb18d21f64a218ff42398234870a0d701ade00c09fd0e5b2bac2c84716951b2a605670a990eb01f144be46888e1f24b8187045885f31160399c64b098e⟩,
⟨1549,0x24a10e83e41e40a904c0184060008,43,0x1f6431c04eb1edc26f431b025329a25278a37861d2b3854c8a980eb0236e01e800408b127f4396c20c00302b9c572cae38096012a387c92e0b211a223e2897c861301cc03682f9860d1160399c64b098e⟩,
⟨230,0x12508741f20a904c0184060008,27,0xb3050e89a9141e30508a11439283e505c624060d1f1403985908e1f131c4be492e0e67192c00c006d15cb2b8e025804a854c⟩,
⟨1549,0x6b1f3a024a08003e41e609803080c0040008,49,0x11de21e44b7485a15a62a941f68870929e251c473c26f05e4164409cc141825325c05278a37827d2bc026a4a058c14287250dca1a941f282e4f349f20c48277a396c03d08b111602638930125c1cce4be401801000a3056e80040c96⟩,
⟨1565,0x37ae24a11888743f80f907b02c415c0a604c02000e206e030816c060008,60,0x18d24b101cc826808d6477837a83e8237c1ea86af12500c3818643ed092c1c20137827104e30bc8185c139828329ea5278a3794621cb6497045888b01cce5480a9d159f0830036801815d62b9c572cae380961c4e56e408005182b741cac07315c90a9802540040c96137827044c712f9⟩,
⟨1593,0xd646a6f4dc24a10e86701660b105702a013008003881b80ca06101800a0040008,33,0x4714e25180861862229c03b703f18411082411ac78203e8237c1c7c9280fee0010497045888b01cce3258aeb15ce2b9656e4add072b137827004c712f9⟩,
⟨1565,0x12508741f20e405882601000710308164060008,60,0xfc6537c568946c1d9009cc68984e31b4e18e45ef95dc2b9e578030e95a52b3447ec608951f27a23954938135f1c4649f4a00925c116222c073395ce1c4e04000040b22141e157056e85600e2a1834ae595c7012c106001800da192c158428c15ba0e560398ae4854c012a27044c712f9⟩,
⟨1593,0x24a11687201f20f20728368192097,8,0x275a3b146d90db31a2649707338c96⟩,
⟨1604,0xdd489282c20fe03901c40c805b,10,0x45f0bcc29e031dca6594d1131c22c07338c96⟩,
⟨1661,0x19a211083d01b00d506201840ba05b,5,0xfec0b7c3f4c2e88b4d⟩,
⟨1670,0x1ac8d4de74049419e05001840be05b,9,0x5e41c1c17fc5528aae16a8396c64b12f9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1328,0x12508741f20e505e02600e206102e8164060008,63,0x31a487308be2008397c93b053029ea2fb42b50c6f18e019f4968931c1f4e395c5388b2c14fa2d344c708b02bac573871395d428245694acd06392b3a4a8ca0c129b26ba2c88930125c1cce2cf456e85600e2a325897c8561141e157028c15ba0c1a1cac07315c90a98572cae380960830025401800da⟩,
⟨1593,0xce8092846210004c02000e407103201840bc05c02800c0040008,36,0x8e1e746af07aa0fb4187030c84de0bc809cc14187fc293a517ca6f946b29ac2f30a6814ce299a5330a65865f1cb64be445888b01cce2638adc81000a3056e80040c96⟩,
⟨1328,0x92843a0f905882601000710308164060008,44,0x14e2395c53c8ad10c7214c0942935d28302fac30e926024b8399c6258b22141e15704e006861378263856e85600e2a1834ae58418006003682b085182b741cacae4854c1c4e039864b12f92b8e025804a9520⟩,
⟨1328,0x49421d07c82c41300800308164060008,66,0x98391de21863d2853887cf008e1bd46af07aa0fb41864ad284de0bc8566830b827305064c10a4f146f28c449e413e95e026d430ac61505301cb622c4458098e2b9c389cadc8100001049c4507855c24b8399c5910b3d15ba158038a860d2b96571c04b04180060036864b12f90ac21460add072b01cc57242a60095⟩,
⟨1565,0x6b1f3a024a08003e41b40d806482c013008003800c0040008,32,0xfbe43c82f090e109bc1790139828325c051bc93c929a04fa57809b50c2b1854396c45888b0131c498092e0e6725f200c0ae701000a3056e80040c96⟩,
⟨1593,0xd63e74049423108002c013e0980388184060020,20,0x21e442d085e041108d60fa02f090e11cb622c4458098e24c049707338c9625f256e4add154a⟩,
⟨1661,0x24a08003e41d00da06c033c192091,7,0x364c94d926024b8399c64b12f9⟩,
⟨1692,0xd64668849410007c836019209804001c40c205b014008003e008,31,0x1cd033e83e8154a11ac555065f09725334a3e95e028d651a4a3785ff050613282f9898e1cb64be44580e672b8e0258adc81000a30002064b0b3d⟩,
⟨1328,0x24a10e83e41300800308164060008,35,0x4d9c94b86390bc81a7030e8530167a2b7450785610ac01570591126024b8399c71385182b741c54306872b2b921530ae595c7012c106001800da01cc325804a92f9⟩,
⟨1565,0xdd56c8b591a9bcbb092843a16008003e41e40d806482000e206102c00a0040010,22,0x5528d930c9c29e4aab0a712b38395c94f94011d9019941f287341cb6498092e0e67192c4be4ae583e8⟩,
⟨1593,0xdd56a734da24a0640184060019,13,0x13f180e283c4c70008192c573861580302bb8573cae595c7⟩,
⟨661,0x12508741f20980400184060008,61,0x60124d8147063785790c380a542f985e41ad62cf49d7935226a8187439a063907d0116c30b8c2b299a5270a38147d2bc051aca36946928de013029800081cb6497045888b01cce2638a9015d62b9c389cadc85182b741c54306872b2b921530ae595c7012c106001800da01cc325804a92f9⟩,
⟨1328,0x6f5f3a024a11886782000be04f82580bc05c01e0080032010,19,0x5282d585be1e2635782a683d007d026380040e5b25f222c07338c962b7256e8a3e1480⟩,
⟨230,0x92843a0f904c0184060008,72,0x1fd83f6078c8a71075c42d0023837e082211dc29804e30bc82c7858e8ac016445674acd02730506094c943860c28de5188936128124d44da8af0144318f005206158c2a0fb226ac4d4891f12700a5430681002b701460adc95ba0e56389c07315c90a985738ae595c7012c01e800408b111602638930125c1cce325897c95200830036804a8030⟩,
⟨465,0x24a08003e419209903080c0050008,40,0x4cc2b0804415b903a213a81f607d32b7437643958cd7231e27fc68a905b148a263800408b024c0497073384180ad85188a3e149e2bc030b47a98d51192c4be4ae495cc2ba230b85df8030⟩,
⟨661,0x69b734424a07c83201320810308130060020,41,0xc0824d802508330b22011640ac8618348036c118053895cb141e571c0040e5b24b85730ae88c2e28c452b0af007d9116222c0733893818f026ac4c70c2d177e3d4c01803e82b72354464b12f9⟩,
⟨1328,0x24a10e83fc1f20f407902a4148088,10,0x7569534236e460893012f91c3e49707338c96⟩,
⟨1356,0x92843a0ff07c83d0152099,12,0x200014c06d18d141c3e49806d6926a24b8399c64b12f9⟩,
⟨661,0x92843a0f90408184060008,35,0x11c14a95b92b741cac396854c288631e03ec89ab1270002045888b01cce263820c14622bc030b47a98d51192c4be4ae495cc2ba230b85df803003a2039806d0095⟩,
⟨873,0x9281f20c8054026410006101800a0040008,43,0xda486185e40c3e02f43e106f5011209985388460008e0fa0adc81b62b961f4cadd0a0f2b8e1cac396800828c45724ae615d1185c185ca4f15e0185a2efc7a98d510060396c97c88b11160399c64b098e⟩,
⟨1549,0xcd109281d00db054826410006102480f8060020,28,0x22ec37006e90ccb09d418c00db00080ad836b492e14621a28172030c88b11160399ca4f15e0185a2efc7a98d51192c4be4018098e⟩,
⟨1692,0x1a6ece8892843a10007e83e41e40e806d82a4140099,23,0x41ec965153022ee33c097a08d721362348aa391bd2b5256786e90dd3116049707338d14192c4b8097c9443⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1549,0xd36892843a0fd07c8184060008,50,0xb385bd205e40ac34e15ba0c1a172030c88ba18f049b0004125c2b764fe8a3115c90c2e5278af00c2d1ea6354445888b01cce263850795cc2ba230b883a8c20177e4198ae595c7231e0da414a81d10830036804a8e5b192c4be401800e6⟩,
⟨1356,0x49421d07f83e4152099,10,0x92a8ffe0a984be4a9d0dad1c3e49707338c96⟩,
⟨149,0x49421d07c8184060008,42,0x3180fff0e6027044dd95ba1194570430692e01174185063c054c20c4419068a118f1c3e0da414a81d1293c51f0af00c2d1ea62efc6d68d5101cc106006d0095131c22c0930125c1cce325897c8030⟩,
⟨218,0xd91668849421d08003e41e80bc0548264038009,22,0x46691bd13fe543c7dd006519963f981f405be09d456e400408b024b8399c17a056c1aa232588c792f9⟩,
⟨218,0x49421d07c82a413208003800c0040009,46,0x815869c05544198610107505c6572c50795c72b8256e806d05c828864c4097006190c2801e800408b12b764fe872d856c293c5780ae495cc2ba230b882d918f117431e02a60c2d1ea6354497c80301160399c64b098e⟩,
⟨218,0x92843a0f905482640c2030,30,0x6e00ccb249219fc15a06b401b426ac63c054c0f04263892e0e672b764fe872d82f4012a30b47a98d51192c4be4ae495cc2ba230b85df8030⟩,
⟨230,0x92843a10107c82640c2030,68,0x154a331049408d418a62fbc95113d01a1c4da882d81312b8e1cacae0959d0bc456e8a8915b91826332c1f404990cfe107833c091e18f01850638030d26224c4063d807a116222c04c712602b764fe872d82f400ce01ac6d6949129ea57806168f5313fe01c006d15c92b98574404a8d5125f2002092e0e67192c30b85df8030⟩,
⟨465,0x35380c80540240012005,8,0x2b7456e4ae083e8141e019803815c9⟩,
⟨336,0x6c8734624a07c83501920a804f02700e00610180080030009,42,0x5940af224d8173c2f8136a067805402e40c2a0554572c30f82e22b8e17cc39595c10bc456e803d125c116222c0733898e2b764fe872d92f900c4019c0040c9628f8578061695c92b9857446170030⟩,
⟨218,0x49421d07c82640c2030,61,0xb2824d803309b505f02b9630c02f215c7187c1cac396849905c417201f40110041813a8adc81501fd240bc35a0e931b6e376466b905b03a203984ff807001b45724a3e15cc2bc057446168c2e1ea62efc6d68d510ad801e845888b0131c498092e0e6725f200c017a006700d602540040c96⟩,
⟨230,0x69bb3480a804c0240012005,8,0x5c20fa028c15b92b741cac036807a⟩,
⟨336,0xdebec8b58e24a030807403200c,6,0x418523131c002064b147c⟩,
⟨661,0x1ac8d4de7404942310a604602000f9074032414009d04c024411c088030816c08800c,15,0x19f4591035e038239dc6af150a131c002072d92f91160399c64b0b3d⟩,
⟨661,0x1ac8d4de74049414c08c04001f20f2074032414009d04c024411c088030816c08800c,10,0x9ab925f2b3c0a54930125c1cce325897c8b3d⟩,
⟨692,0x375624a08083e4060020,8,0xc284c44988098e25f222c07338c96⟩,
⟨661,0x6b235379d0125067829811e08c04001f20f2074032414009d04c024411006102d811003200c,7,0x153414a8686131c22c07338c96⟩,
⟨661,0xcd1092843a0f905401c00c2030,58,0x9e213ae059e35786b38d6b21c207042b00b0215ba0a5415a05be02a004a47ab94b6290051bc9b515e0287230a86168c2e1160497073380302a400bd0031006f01cc56ec9fd0e5b0a74263839595c9141e573071392f905ca01e8ae715cb2b8e1cb4034051801b402540040c96⟩,
⟨781,0xd916b1f3a024a0cf04602000f907903a013a09804881840b4019,22,0x9e213ae059e35786b38d6b21c207042b00b0215ba04a40040e5b116049707338c960a7426387b712f9⟩,
⟨1549,0x43a0f907903681b20c9,3,0x4ea49a91354⟩,
⟨1584,0x3645ac703081680b2019,3,0x2b742b08560⟩,
⟨781,0xcd1092843a10007c83c81d00a804e81840b4030,59,0x31bc936061c0c0217cc28e05e41ad6183430e86300af2185ca66949c28e051f4af0146b28da51a4a37830d0e2a497045888b01cce548023b80e62b764fe872d95b90a741cacae48a0f2b98389c97c82e500f45758ae715cb2b8e1cb4034051801b402540040c9613520a544c705d6⟩,
⟨781,0x668849421d08003e41d00a804e81840b4030,41,0x1c128de3578af0159e281615a8594928b283e505c9e693e4277a0c344c708b024c0497073380e62b764fe872d872b2b92283cae60e2725f20b9403d15cb2b8e1cb4034051801b402540040c96⟩,
⟨296,0x1b22d646a6c4940fe07e03380e206102d00c0032009,29,0x4871602136c26f0add123c11e009481280caa2aa85528e5b25f2497045888b01cce019c0358008192c14e8aeb15ce1352263831815cb⟩,
⟨781,0x334424a10e83e41d00a804e81840b4030,47,0x5270309146d28de07046b5860d1af604a031814390c2c4c449881249061a22c092e0e672a4014e84c7072b141e0b9403d15d62b9c572cae3872d00d0146014a8f6e01cc5724ae60e2701b40254add93fa1cb6002064b12f9⟩,
⟨781,0x19a212508741f20a804e81840b4030,45,0x1c11abc15a8594928d279a4f909de946f280218dcaf0135f26ba4d6839a030d1160498092e0e6701cc56ec9fd0e5b0a74263839595c9141e573071392f905ca01e8ae595c70e5a01a028c00da012a002064b0295⟩,
⟨1565,0x19d012508742000f9074836819209d04c02440b0028,21,0xd5e251a07049e693bd28de5004af0135f26ba4d6839a098e0010396c458126024b8399c64b12f9⟩,
⟨1591,0x49421d08003e41d00da064827c13a091,11,0x4ac4306959e059e357872d926024b8399c64b12f9⟩,
⟨1565,0xce8092843a10007c832413a09804881c40c205e02d8160050019,21,0x58e096a5334a3e84ca0be651aca3485e4038218dc30e80081cb64be44580e67192c14e84c70b3d⟩,
⟨1692,0x7203200e806c03341920a004e8244110087,4,0x1a703b0c73b8fa7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1693,0x6b2353624a08003e41d00d80648274122080030816c040009,23,0x5338a5a065006bc29c434e150a154a4a6c93c867d1cb6498092e0e6705e801880378008192c3db897c8b3d⟩,
⟨1565,0x12508742000f90540274130071030816c032009,52,0x1b220d78aab154c1cee5670acd054d25164ef4a8394b62900500494f15e026be4d7439a069d16441874458126024b8399c17a006200de14e850782e500f426a44c706861edc0398add93fa1cb61cacae495cc1c4e4be4ae3872d00d0002064b1520⟩,
⟨1710,0x6b235360e0067033010006102d811004000c,6,0xa6714b40ca00d785388aa5⟩,
⟨781,0xcd1092843a0f905402740c2030,45,0x150a1a0e3a287d386ae1af6183439a143905681858924861d167a0c347b708b01cce0bd0031006f01cc5724add93fa1cb614e850795cc1c4e4be4172807a2b96571c39680680a30036804a8008192c26a414a898e⟩,
⟨825,0x1ac712503e41d00d8068033419205b018008003a009,29,0x140c2bb83b2072b95cf0c245780a3e0339067a2c3057c926024b84be417a006200ce5758ae705c802aa01ac45888b01cce26380040c96⟩,
⟨829,0x6b1f34424a10e84001f20e806c03341920a80500270130091044018402800c,21,0x10191d1a56681a1950727a2502ca00929e24fa3b2072b926024b8399c64b12f90a7414604c70fa7⟩,
⟨825,0x668849421d07c83a01b00cd05402800c2030,39,0x4a06bd861626224c40924833d06723e9c4580e6705e8018803380e62b9256ec9fd0e5b0a74263850795cc1c4e4be4172807a2b96571c39680680a30036804a8008192c0a542df030d⟩,
⟨829,0xd646a6f3a024a0cf02a0140071030813403a019,20,0xd0c197c56d94cc0ac21580a3b947602a417340ad0a790010396c64b12f90a74572c4d4898e⟩,
⟨1158,0x358e24a06b035010006102d816003a014,10,0xaec15e0275e121859e8e5b192c4be42e4098e⟩,
⟨1565,0x6c8c4940f906b035015006102d00a003a019,19,0x2b840948b29023251bc9f215e00e2a576097c80081160399c64b053a131c572cae3872d⟩,
⟨1158,0xcd1092843a0f906c82a00c2030,45,0x149c0bdc51b42f201c11ad62ca030e848627644d489aa0b2211604970733952000ce0398add93fa1cb61cacae48a0f2b98389c97c82e500f4572cae3872d00d0146006d0095001032584d482950b9016f8186898e⟩,
⟨1783,0x19d012502781300800308160078030,10,0xa4e05ee28da17900e0898e001022c07338c96⟩,
⟨825,0x19a212508741f20e805402800c2030,21,0xa7106720cf4a90072b2b92573071392f92b8e1cb4034051801b402540040c96052a16f81868486⟩,
⟨829,0xd63e7404940a104c024410006101e00c0032014,14,0x23e06300be6576037b85e42bc03dc87ab898e25f222c07338c96⟩,
⟨661,0x668849421d07c82a00c2030,42,0x30e8083279a4ef40a8147c280257809af935d0e680ce419e85c80b7c0c344d482952b96283cae3872b0e5a01a01728518131c01e8031006701cc5724ae60e2701b40254add93fa1cb64be40040c96⟩,
⟨781,0x37af9ba1250678140098048820006002000e806002800c,17,0xf131a5a36bc87085ab09d60cd4a4f147c131c396c97c88b024b8399c64b05d6⟩,
⟨821,0x1baa12508741f20a8038818406001d,46,0xa6f880829362f9c2e204870dd21ba060886b617b639543bc95dc17da573c92e003000ce283c17315ce2b96571cae085c80d7601d04d485c3116201e84580e670e5656e814a95c92b98389c97c806b012a002064b098e⟩,
⟨821,0x12508741f20a8038818406001d,32,0x1ee413ac186949e2bc00cd44d488b01cce5480031006701cc0368add93fa1cb60b9039595ba052a5724ae60e2725f201e80040c96012a17582e1898e⟩,
⟨781,0x1bd7cdd092833c098048820006002000e806002800c,10,0x7b904eb061a263897c88b01cce32582eb149e⟩,
⟨131,0x92843a0f9054018406001d,64,0x18244ebc94d860d24d831e04d5830d16322b747d385cf18e029c419e0083067c0568a3e136a05685780a1c8c2a185a30b819a81550b8622c4458098e24c0497073380302a400bd0031006700d6039806d15bb27f4396c1720a0f05cc1cacae4809500f40020ae60e27192c4be4ae715cb2b8e5704add0295⟩,
⟨781,0xdd5892843a0f905402040c2030,83,0xd706068b4d14ec30e884c8a71213441e434e0f971f2656947ba950a154a43f0acd129a253649e433e860d0c1849b0935136a2872510c63c0c2a185830b824c87d9135426ac4d48685123e24e063d88b111602638930125c1cce00c017a006200ce01bc0358a0f05cc5738ae595c72b8242f07b704e901060b9039595ba052a01e807315c92b98389c06d00952b764fe872d8008192c4be4a5b15e0⟩,
⟨821,0x37afac8cd189282000f906d036013a09104001c00c204d01800a4040009,47,0x12f024504e016162b7449088680ca419582f705f314ec17ec2f10aa5059e19f49fd006700d65724a4b14d10c2e527872d92f9116222c0733898e185c1a749b50c2a00605738ae58a0f05cc01e80040c962b98571cae095ba⟩,
⟨825,0x6eac49421d07c83a01b60d80540184060020,49,0x12ca237c4c2077b15a50f9e3b8cacd078e21924c103d5061f0bdc17cc2f10d6b24b8548085e0f6e09d2020c172072b2b740a5403d00e62b92573071380da012a56ec9fd00080568185ca4f15e01cb64be445888b01cce32584c7030d⟩,
⟨821,0x375624a10e83e41b00a80380184060020,43,0x1a70538950a066a4a6c93c833924c0497073382f41edc13a404182e401cc0368add93fa1cb6578018682b426d430a801815ce2b96571c50782e60e56572404a807a001057307138c9625f25704add0295⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨821,0x1bab12508741f20a80380184060020,60,0x24f829707718ef714e219483000c78219249b030f85f30bc435ac332860d16440cd49b51439185430b892e08b11160399c4c700302a40283c17315ce2b96571cae090bc1edc13a404182e40e5656e814a807a01cc5724ae60e2701b40254add93fa1cb6002064b12f929a2578018682b4⟩,
⟨1158,0x6eac49421d07c83a01b60a80308130060020,43,0x49f052e0ee30c3e17cc2f110c11ad6497045888b01cce2638a9010bc1edc0ad07d38a0f05cc3bdc53895c72b8213a404182e40e5656e814a807a01cc5724ae60e2701b40254add93fa1cb64be40040c96⟩,
⟨390,0xd37674449421d07c83681b20c904c01c4074029,14,0xc30c48275e18344c700081160399c64b15cb2b8e57049aa1352⟩,
⟨1158,0x375624a10e83e41d00d90540184060020,45,0xa7d0bfa196c3290a790bc438982430d6b27c80618591125c2a40039806d15bb27f4572cae38a0f05cc1cacae4809500f40020ae60e272b8256e814a94d10c2e5278af00e5b25f222c44580e67192c26381868335⟩,
⟨821,0x1bab12508741f20e80540184060020,64,0x70829f41d0876f0f1c05d83d50a710cbe17b82f9869c0bf62aa82f1150a154a0b3c94d92790cfa0ce4243126024b800c017a15cb2b8e283c17315c11edc13a404182e40e5656e814a807a01cc5724ae60e2701b40254add93fa00105200a6882b40c2e5278af00e5b25f222c44580e67192c26381868335⟩,
⟨781,0xdd5892843a0f90540184060020,30,0x490861909141ba435b0c08066a185c72d925c116222c0733898e00ce01ac04a80080e5656e814a95c92b98389c64b12f929225278af0030d⟩,
⟨171,0x92843a0f906d032417c0a604c02580c2021,8,0x1561834800126024b8399c64b12f9⟩,
⟨171,0x6eac49421d07c82a00c2030,57,0x1418250e5004a1c876f2a141b446af88d40de402ac7cb8c9f1a7634b46b58daf21c217882f4030d2922578045888b0131c498092e0e670060548017a15cb2b8e283c17315c11edc13a404182e40e5656e814a807a01cc5724ae60e2701b40254add93fa1cb6002064b12f9⟩,
⟨781,0xdd56b1c49421d09483e419209f04e8244110071,27,0x31dc460131117da2d5031b8c9f1ace34b46b58daf21c2263872d88b024b8399c64b15202bac3db897c936b2b9c5244a78148b⟩,
⟨131,0x92843a12907c82a00c2030,70,0x2710931096a0ef02bc860118ee2cf4936018618de08e430e06120bca17cc2f405e2061a5378a4d147028fa53c0a46948b2922497045888b01cce0bd007315d609d2020cadd93fa1cb60368172136b141e0b9804a807a001057384d48c2b131c5770ae7876d28725760018072b2b9257307138c9625f2313005595cb2b8e5704add0295⟩,
⟨390,0x1a6ece8892828008003080c005c01f,10,0x3c707aa0bca17b845888b01cce32582f4098e⟩,
⟨569,0x1ac8ce889281de0e703b01c40d006101f00c005c01f,18,0x5550aa50ffe4e54a6f85f729360618ae495cc2bac5738ae595c72b8226a44c70c11⟩,
⟨131,0x49421d07c82a00c2030,51,0x327c6968daf0bc408e472a86da0dd21bc45f786b60d76020c3b695dc28723130ae78c2b2bb002acae70a0f2b960b98ae3872b2b8256e814a80e62b925730713807a24b822c44580e67131c00c0add93fa1cb64be417a006b012a002064b00da⟩,
⟨171,0x24a10e83e41ce0c904001c40d005001800b8050027,12,0x29b81ffca430c11045039545fc800b001049707338c96⟩,
⟨171,0x3755ac712508741f20f206481c40d006102780c005c027,26,0x4600aaf29e031dca6e14e20ffe14c0377941822542fb4a0580ab1160399c64b02f4012a1e0804189a9131c5758ae70aaa⟩,
⟨569,0x92810006902400c005c0280138090040014,19,0xc8c3d508f62910121c11406d90ddc002c03d00081162263837406e9116049707338c96⟩,
⟨661,0x1a6ece8892828008001f00c005c020,11,0x1ea83c706190c2e396c97c88b11160399c64b098e⟩,
⟨171,0xd37674449421d07c832413e07103080c005c027,42,0x55295d101565760af0149e052a08e433f0d6b0c1a331052295bb27f4548017a006700d6025400400da0f04463c37488b0200036bc93010e11cb64be470f808324b8399c64b09a9131c572cae395c1⟩,
⟨569,0x1a6ece8e6904940c804c024010006101f00c005c009,14,0xaec15e02ba25278ae60295141e19f8174898e00f4002064b15c1⟩,
⟨781,0x92843a0f9054827c122088,29,0x138a266e4f1011913111cfa33886b38d2d1ee435ac3098f8a00160020a901578231e46dc8000daf24c0438472d92f91c3e49707338c96⟩,
⟨171,0x69bb3a224a10e83e413e07103080c005c027,18,0x11c80ab2b764fe872d92f901b41ba4458125c1cce3258186808305e802544d4898e⟩,
⟨569,0x1ac912506d81f20f207402a413e08803300f8060020,19,0x3ab489815341c2046f493f14430c2c2fb831995d11cb622c093012f91c3e49707338c96⟩,
⟨821,0x6eac4940f9074036c0e206102780c004e020,15,0x31e0494926c29ea187caf012f91162263837886e9116049707338c96⟩,
⟨171,0x34dd9d112508741f209f0388184060027,50,0x2981255226047d87080e5524fc2fb419a8aa50c1a331050795cc04721b8c3e780ab2b96571cae080302a74562c8c786e9116046dc8000daf24c0438470f925c1cce0ba403d00080cfc0c3404182f4012a263806d15bb27f4396c64b12f9⟩,
⟨171,0x1a6e12508741f209f0388184060027,16,0x7d056e422d95ba0156263872d88b01cce325859092f9061a020c17a0095⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨171,0xd37092843a0f904f8184060027,59,0xa544d580c518f011a01f4126c154a145cadd060d198811e00850a0f293c51bca3115cc0c3e5780ae88c2d185c02ac458803000ce463c26d06e9116046dc8000daf24c0438470f925c1cce0ba403d00080cfc56ec9fd0e5b192c3d4cae389a0061a0bd004a80da1642020c97c898e⟩,
⟨171,0x92843a0f904f8184060027,36,0x66a30b8aec0aa62ba23310ae60a1014265724055867e05d20c348db90001b5e43844c7007a0010498001815bb27f4396c17a009501b4387c92e0e67192c463c04192f9⟩,
⟨821,0x1a6f12508741f2090038818407c030,24,0x14e414bc32a06330cfc0ba403d00082b764fe872d8c96012a0368590918f01064be44d4898e2b985724aee95ca⟩,
⟨825,0x6a7449421d07c83a012207103080c0040016,25,0x45d0a3029c823c06160ca8396c45888b01cce019c04a8008192c0368590808325f226a44c7146f2bc05760ae895cc⟩,
⟨1048,0x9281f20f005482600c2021,7,0xa6420c13fa1cb6325897c8782⟩,
⟨825,0x1a9d12508741f20910388184060016,8,0x236e50ec19c95cc0830020c06d0030⟩,
⟨1117,0x1a9c12508741f20e90388184060027,48,0x25ba569860683342040187c3f682e5143a50e4a1b93cd1890075050793dc236e46bc8d893da26b401e845895bb27f4396c0310067012a463c20c00300dd24970ae595c7038402ac00400da1160399c64b0b2101064be44d4898e⟩,
⟨1158,0xd6389283f00f907983a0060020,9,0x616256250e4458126024b8399c64b12f9⟩,
⟨1327,0x24a10e84041f20910388184060027,57,0x65d299c17eca2885e205d614605550128154a2cf46be060d141e07b831982b40c2c4c4498809bf27f4396c3c1118f0dd226a423b95092a661218ace15321d60387c92e0f8a05e8025422e833909b4572cae381c2015600204c708b01cce325859092f90830020c06d0030⟩,
⟨1401,0x3b00e006d8364190098,3,0x40789e393ba⟩,
⟨1509,0x1b22d63892846022110e84001f20f206d0358152091,15,0x26f46b808cd25e846f47f893c0275e2638458125c1cce32588c792f9⟩,
⟨1555,0x24a10e87e02000f907903c01d00d906b8298122088,21,0x11f622903ff86970d3128304954119129226724f186d9000b0010498092e0e67192c4be4a9d158b⟩,
⟨1565,0x364424a10e872038819007c83d41e40e806a032416009e04c024411008002c00f8064030012008002c014,30,0x67d8e8a1edc1994275847829a25278a378c6f123c121ca21941818a422c49fd0e5b25f25758ae715cb2b8e0708004098e1160399c64b15d1⟩,
⟨1591,0x92844221d0e004001f20f707902a4130091,17,0x1018137a44a87b88d7024fa4bd046b898e1160498092e0e67192c463c7c512f9⟩,
⟨825,0x12508741f20910388184060027,53,0x61d203c57609df061f237a49b831b86130a5e1218aa4159c2ae2555ca84954c2a6854c8a9995301d60117419c8f8a1cb622c417a006700d6025470f918f083000c026d06e80dd24970ae595c7038402ac00400da1160399c64b0b2101064be44d4898e⟩,
⟨1327,0x12508741f20f50388184060027,45,0xbe0bc40fa014a810a02ca0704a4f146f18de247830f04872886314845893fa1cb6019c0358095083000c026d06e82bac5738ae595c7038402ac00400da1642020c97c89a9131c0cd419c86e9116049707338c96⟩,
⟨1565,0x69bb37424a0a003f013c09804801c40c205801f00c0040016,28,0x17c17881f4078e021405940e0946f0f5431bc30c86170c38396c97c89a90c3c5758ae715cb2b8e070800408b11160399c64b098e⟩,
⟨1565,0x12508741f80f90388184060027,61,0x6ec098817f45ed85e215c203f00850492123c51ac637949a29325260a4f061d26a44d50aee15d4141e573caec15cc0c3e18cc458806700d6463c20c003009b41ba037895d62b9c572cae381c201562638590808305d2036804a95bb27f4396c97c807a00100cd419c86e9116049707338c96⟩,
⟨1587,0x6b1c49423010e85041f20f206482a410007c03d01d80e203e,13,0x936077853c063315e02930527897c925c1cce3258aeb15ce⟩,
⟨1587,0x24a10e87e01f20f20388184060027,72,0x786116cadd02950c661f3c76f91be1de84b2863192d11fe643242eb11eb21364078ab888cd0c705694a8d94fd1ffe4450a9a15332a604a0497a08d711a033bc895129224dc49f072d92602b3e0bd004a8e1f231e106001806f12b96571c0e100ab0010036859089a9131c0cd419c86e9116049707338c960a5e31d497013100c3a4be48db8083⟩,
⟨1661,0x4621fc08003f41f20db05f02f01760b2,3,0x41f8965109b⟩,
⟨118,0x12508741f20f20388184060027,60,0x2bc001d8aec0fc42ba24264ae613b7141e4ea8306867d1ca63fb4898140122ec27044de0ead19de3ac0ad295342a3e566cacd159e0c6646dc930153a05e8387c92e118f083000c00e100ab131c22c07338b2101060ba419c80da012a56ec9fd0e5b00f4002064b052f25c04c4030e92f9⟩,
⟨118,0x92843a0f90388184060027,35,0x47448b1159a22844ac4507845d2b9850ec03b131025c01874174833900f4498001815bb27f4396c04a8e1f24b807080558008131c03684580e67192c2c8404192f9⟩,
⟨825,0x69bb3a224a0a004780fe061018009c04001f,12,0x7440e0414a86001356263826d06e9116049707338c96⟩,
⟨118,0x49421d07c8184060027,57,0xf8a05d23ac050795340c1a46089360c780672178828c047803825724a21949e290051bcae6061f2bc050e4ae88c20185a30b803b15ce2b96571c0e100ab0dd2136803d08b111602638add93fa1cb60bd003380950010387c92e0e67192c2c848c792f90830020c06d0030⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨171,0xd4e69b449421d07f83f41f20f005482600e0009,26,0x7c502e91d60283ca9a060d230449b0a1c8c20185c01e800415bb27f4396c17a0e1f24b8399c64b118f25f2572cae39443⟩,
⟨171,0x1bd7d4e092843a10007f83f41f209e03080f806001f,45,0x10202284507ca0b93cd2a8e35c07b88f6e1f140fa005f04eb052a26a4055926a24c0387c92e118f2b925188a4f01c2038205949fd0e5b08f251bc59092f90830020c06d0030116226384580e6700ce02540040c96⟩,
⟨171,0x6f5f757a9c12508741f209e03080f806001f,47,0x35c080011ce1a643bd873e8e701ae23db87c5036e15a219742758600135631e0055847924c04fe872d82f400ce025470f925c2b925278a6882b40384070459092f928de002030f84180106036801808b11160399c64b098e⟩,
⟨171,0x37afbabd4e092843a0f904f018407c030,39,0x18dc8de95302282385c8b61142233a283c7c502e503a014602f100ab2886187c03d08b124c04fe872d80951c3e4970a3782b4083000c00e10008131c03684580e67192c2c8404192f9⟩,
⟨171,0x1bd7dd5ea7049421d07c82780c2030,23,0x14602f104780be6137805588b11160399c4c713fa1cb6019c04a8008192c2c8497c841801060368018146f⟩,
⟨825,0xdebeeac49421d07c82f815209604400fc048014,18,0x2980da318a431e024888651174247445888b0131c400093012f91c3e49707338c96⟩,
⟨171,0xdebeeaf53824a10e83e40c2030,51,0x18e085a159e2a60384c8a08eb022ee3844970061f06721834add0a0f236e07404d002e920000c346d790e101560ad003d08b11160263893015bb27f4396c17a006700d602540040e1f24b8399c64b0b21231e4be420c008301b400c0ae4946f⟩,
⟨878,0x1bd7d37674737424a0cf037813e080038814009e03e018009804001c,17,0xd2a075c0f001c600c50f940a54004125c1cce5188a4f060321c2396c64b12f9⟩,
⟨878,0xdebea7049421d07c827c0c2030,61,0x49110ca24741b705cf15f82b745560b540cba196c5550b3d154a572c3068cc4135256e8ae38a0f183207404d002e920000c346d790e100f422c4458098e24c056ec9fd0e5b2a400bd0033806b012a002070f925c1cce3258590918f25f2106004180da006001d8ae4946f29a25744aec00ab⟩,
⟨1117,0x19ba125046013c09802c00fc040014,10,0x28c05e208f017cc26f08b11160399c64b098e⟩,
⟨1327,0xdebea7334424a10e83e40c2030,52,0x93829c45708e8a19c44d489aa0f6e1f1418e409487da03a01460930125c05e801bc8c795d42ba246dca1c95d81242186422e946f00ce02549fd0e5b135230acae595c703840db80040b2125f202ac20c008301b400c045888b01cce32584c7149e⟩,
⟨171,0x6f5f53824a10e83e40c2030,61,0x6691d1435f01de0a0f18d207b8988931019c418d87c50f6e07d013ac05f04790bc414bc14a861c08ba46dc4d495d6287230acae715cb2b8e05940e081c206dc576005594f529a25278a379462116222c04c7126024b8399c9fd0e5b05e8019c04a8008192c2c8497c84180106036801815c9⟩,
⟨878,0x37adac712508742800f90488184060018,22,0x2f7861225f222c07338c9608300368aeb15ce135230ac018098e236e50e4aec15e0061a020c17a0095⟩,
⟨747,0x1bd6d63892843a0f90488184060018,39,0x1794309857903dc2914175945029340db8ace15712a6854c8a9995301b0a3e2823b80081cb6498001802f4012a03683c10e1f24b8399c64b118f25f25738ae791b728725760af00083⟩,
⟨878,0x6f5b58e24a11803e41920a9030817c0ba01f,18,0x57d0ae118cc17f4300125c1cce3258aea14392bb05780aeb15ce26a84d488c792f9⟩,
⟨1039,0x6f5b34797612508c043a16007c83c01920a904401840a0020,38,0x57d0c6615c2195c662040f1b5e17881b713fa1c3e497073395d42bac57388db935426a42cf4306918f2872576032d865d135230acae595c72b8256e8af0098e1cb6325859092f9⟩,
⟨1327,0x6f5b34797612508742820f906481840a0030,33,0xc110fc639545ef9401230a103ca6794df2938526c4c7125c1cce325817a009508300368ae70c2b00605770ae791b72872572cae395c12b745760af00083⟩,
⟨1509,0x1a6ece889284620fd074036c1920bc0548274120088,18,0x79f0fed22601cbc8b109c113783ab48a09534131c498097c87821c3e49707338c96⟩,
⟨747,0x1a9ccd1892843a0f903080f8060018,72,0x6b629c449494f0181a4b4462994cc29964c1c93e11bd081e56a4acf05e518ee4324936144309d2248c63784070c321870309052f167a18342358a0f07d00ba4175851700f4497045888b01cce56ec9fd0e5b05e801880378095001032588c792f908300368ae495d12bac57384d48c2b006026388db94392b96571cae095ba2bb057800558083⟩,
⟨859,0x1b22d4d838019c08003f81d80e206102d015807c020,7,0x53c0a6589290cae2aa855295d1⟩,
⟨1031,0x6f5b34624a10e84601f20c905482200e206101f0080032014,40,0xa60368c92a8ffe18ee0d6c66210e109c4138c2f1012908f011e400408b111604fe872d953a1c3e49707338c9616425758ae709a9131c2cf4306918f25f250e4ae595c72b8256e8aec15e0⟩,
⟨538,0x49417e09b04380fe076038818407c032013006402000f,11,0x86826509290978002c00408b11160399c64b098e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨118,0xd4e668c49421d07c818407c030,77,0x12ca261045d8ad291412b3656688de926e18a608685a684a115c222e01c403bc18ee49b0a21892110d031bc14a86190c381848a4e1456292a53c0a37146d28d2101c306935226a818e417082eb236e26a4aeb143918565738ae595c72b8256e803d08b11160263817a006700de02540040e1f24b8399c64b0b21231e4be420c008301b400c003b15c92ba85760af000ab⟩,
⟨538,0x125088443a1f80e003f41f20f207402a4130091,7,0x18dc937131025f249707338c96⟩,
⟨747,0x1b22d4de68849419007e032416007f03e81c40c205a0180080032009,21,0x33e28ee0f0ca4c8d7c0c1e04a063c898e25f222c0733806200ce57441f402e100f4002064b15b9⟩,
⟨118,0x6a7049421d07c818407c030,64,0xb7c0cf87b89477262249a8a4c8c770c380bac637821a167a57589d60c2b2b9c12189a913542b965520ace15090c72571ca9915332a600708758030d1f1428281f402e505c21460adc807600f422c4458098e24c00bd00310067012a002070f925c1cce3258590918f25f2106004180da00605760af000ab⟩,
⟨747,0xcdd092836c0f607a829813005801f8090040014,15,0x51a822e848d1c20314892a88b1123a263897c886524b822c07338c96⟩,
⟨747,0x37adac712508741f20a904c00fc040009,39,0xb841f405182b7217887c50e101d6044c0a9a053023040bac9408c77236e5758a1c95ce00f44fe872d953a05e8019c03580081c3e497059092f92bb057802f988ba1160399c64b098e⟩,
⟨956,0x69b049421d07c82a4130088,10,0x18681c21340263800408b01cce325859092f9⟩,
⟨118,0x353824a10e83e40c2030,12,0x5d601d805584180060572cae383bc0106036817a0095⟩,
⟨171,0x49421d07c827c0c2030,58,0x9d812920af24ca4ace157123064648a9a15322a664e206778be017c6510c11c861f2bba0ce461f11b7200036bc87088b124c054e817a006700d602540040e1f24b8463c62686161160399caf015d814e419504d4898e185c574459084180106036801815cc1cb6325897c8076⟩,
⟨569,0x49421d0d484001fa0f90740334152098,13,0x10c325a218e093e159c2b4a54c8a98125c1cce325897012f9⟩,
⟨118,0x24a10e83e40c2030,45,0xbe0bc40a541f401d0066a362c11c861f08ba05940e08c3b287602ac5390654293c51bca3109a92bc0185861715d8189a5744ae6007608302c8404180da00ce025400408b11160399c4c7003027f4396c64b12f9⟩,
⟨131,0x364624a07c83c81d00a904c018407c030,32,0x203c3fc468c0fc719de44a8a04127e11ae4a48937144325c0187c30b15d81cb622c4458098e24c049707338c962a5e55b4acc8076231e4be420c0030⟩,
⟨149,0x9284380f407403941b20d605e02c8152098,14,0x80f0ff11a303f1c677912a1cb6498092e0e67192c4be4a97956d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<86 then (if page<43 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0035006800cc0190031005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807800ee01d403a007300e401c40e880e600e001bc037006d00d801ac035006900d0019c033006500c8018c031037000c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a013002580490090011c02300450088010c0210041) else (if page<3 then 0x18a031006180c20182030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016202c005700ad015802a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c80970128024c04900910120023c047008d0118022c04500890110021c0430085010802080408080 else (if page<4 then 0x20c041408201030204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701ca039007180e201c2038006f80de01ba037006d80d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c901900d3406380c6 else 0x290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139027004dc09b0135026804cc0990130025e04b8096812c025604a80948127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434086010b021404240840107))) else (if page<7 then (if page<6 then 0x31206200c381850308060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1035202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a2053c0a7014d0298052c0a50149 else 0x39207200e381c6038a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a) else (if page<8 then 0x41608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407400e781ce039a07300e581ca else (if page<9 then 0x49e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c0237046c08d411a0233046408c4118022f045a08b0115822a045208a01138226044a089011182220442088010f821e043a086c10c8218042e085810a8214042608481088210041e0838106820c else 0x51e0a38146828c05160a281448288050e0a18142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4138026f04dc09b413600af04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250)))) else (if page<15 then (if page<12 then (if page<11 then 0x59a0b3016582ca05920b2016382980750087016302c505880b0c16104140582025816002bf057c0af415882bc05760ae815c82b8056e0ad815a82b305640ac015782ae055a0ab015582a905500a9c15302a505480a8c15102a105400a7c14f029d06d20a7014d829a052e16ec14b029405260a481488290 else 0x6180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f10d3a0bc0177812805dc0bb417602ea05d20ba017382e605ca0b9017182e205c20b8002502df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802ce) else (if page<13 then 0x6a80d4c1a88350069e0d381a6034b06921ab81a40347068c0d140a8034406860d081a08340067e0cf819e033b06740ce019b033406660cc8198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030e else (if page<14 then 0x7300e5c1ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8836f06da0db01b5836a06d00d9c1b3036501300d901b1836206c20d801af835e06ba0d701ad035906b00d5c1ab0355 else 0x7b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0eec1dd03b907700edc1db03b507680aa81d983b207620ec01d783ae075a0eb01d583aa07520e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd0399))) else (if page<18 then (if page<16 then 0x83a107020d841a0832105c20b0415082610482088410081c1034206040a0812102020304050808100caf08402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da else (if page<17 then 0x8bc117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e else 0x938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c245045d0912122024384850908120c2410481090011fc23f047d08f80cf423d840708f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f)) else (if page<19 then 0x9b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d else (if page<20 then 0xa36146828c85950a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd else 0xab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a9615282a485480c72151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a700e5829b85360a6a14d029985320a6214b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c))))) else (if page<32 then (if page<26 then (if page<23 then (if page<22 then 0xb3a16702cd859a0b3216602cb85960b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640c60158c2b105610ac0157c2af055d else 0xbc017782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e) else (if page<24 then 0xc46188831086200c3e187830e061b0c34186430c06170c2a185030906110c20183c307060c0c160a543050609045c182030386060c0a181030186020c0218001b705ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ee0bda17b02f581860bd417a42f405e70bcc17902f185e2 else (if page<25 then 0xcca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a19301a5035b0c96192832486480c8e191832286430c841904320063f0c7c18f431e063b0c740ad024303370c6a18d031906310c5e18b8316862c0c5618a831486280c4e18983128624 else 0xd520c3c35406a70d4c0a6420c06a50d481a8c35106a10d401a7c34f069b0d341a6434c06970d2c1a5434a06930d241a44347868e0d1a1a30345868a0d121a2034386850d081a0c34106810d0019fc33f067c0cf619e833c86780cee19d833a86740ce619c833886700cdc19b4336066b0cd419a03338666))) else (if page<29 then (if page<27 then 0xdd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5a1ab035586aa else (if page<28 then 0xe5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f06fd0df81bec37d06f90df01bd837a86f40de61bc837886f00dde1bb837686ec else 0xed61da83b487680ece1d983b287640ec61d883b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c04c40fa066f0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e)) else (if page<30 then 0xf581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c else (if page<31 then 0xfe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f100830dee1f783ee87dc0fb61f683ec87d80fae1f583ea87d20fa21f3c3e707cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed814287b50f681ecc3d907b10f601ebc3d707ad else 0x106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c0030102e205840a88141018202c4050809101001d840308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f1)))) else (if page<37 then (if page<34 then (if page<33 then 0x10ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441e083b107420e441c0837 else 0x116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f10fc21f443e087b10f421e443c0877) else (if page<35 then 0x11ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231446208c31184230446008bf117c22f445e08bb117422e445c08b7 else (if page<36 then 0x127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c4850909120e2418482890412062408480890011fe23f847e88fc11f623e847c88f8 else 0x12f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d127824ec49d0939))) else (if page<40 then (if page<38 then 0x137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd0979 else (if page<39 then 0x13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427004df89be137a26f04dd09b9 else 0x147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb)) else (if page<41 then 0x14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a51149e29385268a4c149629245240a47148c29145220a43148429045200a3f147c28f451e0a3b else (if page<42 then 0x157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f0a7d else 0x15fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe)))))) else (if page<64 then (if page<53 then (if page<48 then (if page<45 then (if page<44 then 0x167a2cf059d8b3a16722ce059b8b36166a2cd05998b32166219105980b2f0d0c2cb85968b2c16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff else 0x16fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5716ac2d545aa0b5316a42d445a80b4f169c2d345a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e) else (if page<46 then 0x177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b80 else (if page<47 then 0x17fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0 else 0x1882310061f8c3e187a30f061d8c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d181830286048c08180e30186028c04180630086008c00))) else (if page<50 then (if page<49 then 0x1902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c42 else 0x198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc659069c196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c82) else (if page<51 then 0x1a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cc91990331c6630cc51988330c6610cc1 else (if page<52 then 0x1a8435046a00d3f1a7c34f469e0d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d02 else 0x1b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d43)))) else (if page<58 then (if page<55 then (if page<54 then 0x1b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb0d951b28364c6c90d911b20363c6c70d8d1b1836286c48d881b0e36186c28d84 else 0x1c1e38307050e091c1038187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd11b9e37386e68dcc1b9637286e48dc8) else (if page<56 then 0x1ca439447280e4f1c9c39347260e4b1c9439247240e471c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e10 else (if page<57 then 0x1d243a4074786131d1c3a34746030d1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e53 else 0x1da43b447680ecf1d9c3b347660ecb1d943b247638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e07783a7474e0e9b1d343a6474c0e971d2c3a5474a0e93))) else (if page<61 then (if page<59 then 0x1e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b887708ee01dbe3b7876e8edc1db43b6476c0ed71dac3b5476a0ed3 else (if page<60 then 0xc6e08687ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a3840b1e8c3d147a10f411e800cc479d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f16 else 0x1f2a3e507c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee817842dd0f731ee43dc47b80f6f1edc3db41678f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f58)) else (if page<62 then 0x1fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f96 else (if page<63 then 0x202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd8 else 0x20a8414c829105120a0413c827104d2098412c82510490a9841208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a1a40816102b205440a48139026204a40908119022204215e4810101f203c407011c8095203618e080d1019))))) else (if page<75 then (if page<69 then (if page<66 then (if page<65 then 0x2134426484c1097212c425484a109321244244848108f211c4234845908a211242208439086210a420c8411081210041f483e107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b1055 else 0x21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b) else (if page<67 then 0x223c447488e111b2234446488c1117222c445488991122222443c887110d2218442c88511092210441c88311052208440c8811101220043fc87e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc else (if page<68 then 0x22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f else 0x233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f))) else (if page<72 then (if page<70 then 0x23c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0 else (if page<71 then 0x2442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f511e923d0479c8f311e523c8478c8f111e1 else 0x24c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a0cfa49249241247248c4914922124324844904920123f247c48f491e123a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a48909119222)) else (if page<73 then 0x25424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca49909319262 else (if page<74 then 0x25c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a2 else 0x26464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c0898092ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e3)))) else (if page<80 then (if page<77 then (if page<76 then 0x26ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab93560c1a4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326824d0099f933e267a4cf099d933a26724ce099b133526684ccc999133126604cbc997132d26584cac995132926504c9c9931325 else 0x274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b39366) else (if page<78 then 0x27cc4f949f213e327c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d20bbe4f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7 else (if page<79 then 0x284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e7 else 0x28d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427))) else (if page<83 then (if page<81 then 0x2950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca351469 else (if page<82 then 0x29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c14d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a9 else 0x2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec)) else (if page<84 then 0x2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c else (if page<85 then 0x2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c else 0x15e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 53, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5493) : wantedMask i=outRhs i := by
  by_cases hh43 : i<2752
  · by_cases hh21 : i<1344
    · by_cases hh10 : i<640
      · by_cases hh5 : i<320
        · by_cases hh2 : i<128
          · by_cases hh1 : i<64
            · have h := outPg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · have h := outPg64 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
          · by_cases hh3 : i<192
            · have h := outPg128 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
            · by_cases hh4 : i<256
              · have h := outPg192 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := outPg256 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
        · by_cases hh7 : i<448
          · by_cases hh6 : i<384
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := outPg384 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
          · by_cases hh8 : i<512
            · have h := outPg448 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · by_cases hh9 : i<576
              · have h := outPg512 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := outPg576 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
      · by_cases hh15 : i<960
        · by_cases hh12 : i<768
          · by_cases hh11 : i<704
            · have h := outPg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
        · by_cases hh18 : i<1152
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
    · by_cases hh32 : i<2048
      · by_cases hh26 : i<1664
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
            · by_cases hh25 : i<1600
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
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
      · by_cases hh37 : i<2368
        · by_cases hh34 : i<2176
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
  · by_cases hh64 : i<4096
    · by_cases hh53 : i<3392
      · by_cases hh48 : i<3072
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
            · by_cases hh47 : i<3008
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
        · by_cases hh50 : i<3200
          · by_cases hh49 : i<3136
            · have h := outPg3072 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := outPg3136 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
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
      · by_cases hh58 : i<3712
        · by_cases hh55 : i<3520
          · by_cases hh54 : i<3456
            · have h := outPg3392 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · have h := outPg3456 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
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
        · by_cases hh61 : i<3904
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
    · by_cases hh75 : i<4800
      · by_cases hh69 : i<4416
        · by_cases hh66 : i<4224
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
      · by_cases hh80 : i<5120
        · by_cases hh77 : i<4928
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5601, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168) j)) : ∀ i<5493, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
