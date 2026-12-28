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
    let pair : Nat × Nat := if page<86 then (if page<43 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x28d432eac02eb064238080f111f0b0304862f8602d3019012011b0908100a03019c31e128561107020f08210a0401c0201807040302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c008241804033782010603c00829130403019d5b2eab02bb552b4020080501c1021d030501c3041910040402bc30b502ec2c6e062a0c040f0a03019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b080304872f8503e5162009070708090304872f8503da08280908100702060b03048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c0303060902432eac02b301c02f100c05080203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf01a20d2505053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03012eef02ea40019104022eef03aa0801890c050101c0201c030905010402040300,583) else (0x1b433fb01b629120e150808022ed41b02bb557208111f08031b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080106010102bd32a52060610607051d0f0a0333ce0637200a0e060333d973450107071f0702019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133d42018030301ca31fc10080187050233c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d4200197030338010318010308080202040402015b31d1544f2004191c030c2907590d0232a77c0460070950070232d357204039050532d377402910010e07032c5b32ff01e007070a070431b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e050236ef03211304091c0702318a018040200404318a0180411f1805032d02a530e62f1008396008042eea1b02bb166a4020070430e601802f141d1018070203b1030809270503378a042503041404081d0705032eab028b3001804f0908100804019d0c40030d03150702048631d95040130c0809070a03091303050f00,557)) else (if page<3 then (0x1c0011f010f050302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c020c040204862d31ac421b03422d0804019d30d35601a8011830070501b502d132b6360f1f0e0e0a090201c11628030332c202e901bd02260503028f2d33c60c0401a10604378a09200b040333b101b7071921050401c020020501c11f18030436977309030908010f07090301e118060303338d03d8380319010408080231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c090101c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070233815001901c03110602110e050c140b0d070230a40482120e150807050800,508) else (if page<4 then (0x1c02f1003110501328804018303024001023001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c3006022f8502b30180402027060236e605300f040336eb2b11031c050202a3301e02221d2848080333fa482a1d31083707032c0101b432a501806707052c09032f8502a3381006241d2910170a0434e807112004035a33de200188040434a601b730030401c02718030304862f86038b0a600d091708035b019d329b7c040431f12a562611050301b5019d32df38030e060301b402d22f8602db28080a4e38090432c6680a4f37050402e9019d172eef038b0a460f31090433fa721d310830060402e8019e3291060476060a080401c03008030401c1300707040336f22d0b0418050201b532f4060c01910c0f1102160a022d02a5318601830434200704018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b032f8502bb01c106040501c00304190404019c2f8503a340180f111008036001900f091820010f0f0c050b00,612) else (0x32fd28580f2005032008781f040301b7180828040232c63740492805032e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080201b532f40801883f05032c02d12f8602832001b7090718200a032d33fb01b7030533fb420273040533f9300186013018060330a302f043082810200f080301c00120030410570a4f270a0e07035b33f93801c004042d35ae45030401c038020401b72819030435b235040807050301c039020401f1070106040301b22317030401c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a20030401b718020533b101be11030501c00f12030431a27a060838200117080302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b37041806080204872f8503ea0c38050336f60c14240403028e34e80722180304070231d95d2a09120d20070401a5130c11040a06070e090337820c2c0202140601319e5b200907300643080202a5328804082f2029070204b332880437061a0303091a0a0201b401b501b42eef03950e1027092711180c0231865b2011353b060331884f350704311b2108090201e301f731f1120d190803050703061807080811070a0611020613180101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f0311050700,608)))) else (if page<7 then (if page<6 then (0x1ef010701bd2001b61a080712070332c4670a1f30270a0e080201da071f0304030702021b050401d6030710080719070332c760020532c530300187040432fd28580827050433df01f8020534e951020634d43801a7030501c01f020501885b34ed0208070811080330fc019008292f050403860d010219060711080435823801a708090504048631d97b0c370208070302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33d901f0080724060220010232a96e0c0904020801020420020136da28020636fa081904060e1f0701019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060334a1082018050517300f2005050c0331850185241802021c0401170a0231e628100b0419060331e643040c0d0503019d5b30e672020c2f180f0a0a0302eb33ec03300c0a071008025b028d432eac02b30180370b2d0903318a018040200f091b070133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c030502601f06031722060301bb061f1d040336da3f02010301050e040102180c0133d160100309062f0702019d31d3018d09010618120e0e160b0101c0201c030315060101e0130c032d14050700,573) else (0x2f853f02fc2f18080735080130a102b31818271107114009032eef02b33d4308382033080131b87a060859050201f92f8503b337040303db31d45b09082f2a070233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f31093208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a9303008187808025b30fc02a352022c103038090201f730cf018010313706022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060330cf02a3300818300f391f110a0231f32070082b050101805b150c030917070236e6240c14040236da301d032805015b33ae1b027c0f3a0902270a0101f72f8502d318093f06032f8502d308190f306f07025b01f72f8502b33e423738080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f07022c0101b432a5018067070505270a02019d2f8602d337070921202709032f8502d308193f050501b501e46e2f8502eb090f30301f0a0331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005025b02e72eef02a338352350080302d3083523420e1f07021f014028040401e32c01cb31a82c0c300f2a16300b0304872ee903f6102005032f8502b301804017050331d908287215050301b7010535ab7d102808180602029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f0502019d17712dfe02a301982930080301c11e120e24050600,646)) else (if page<8 then (0x31865b20081c0503318601800c131c050235a9083851040335d540450c0f5c060132f326020c67050332d47010370953060102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050236da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090136da15020436e303090318050236e6090310040336e3130903084806012d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060101e001b43192473907082830090233d230020435c103023b113720070232f408103848050334a2200840381f0602318a0180083817050201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a01019d31a90180401f080735050900,528) else (if page<9 then (0xe0103060220030101c0032c03041001e1070709071207013001021001021e0103060210030101c02018030401e10e0907050d06013801020801020e02080301300103101002030133fe1903050741060231a930019030080721070231d802d10188011c0c3011080201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b07060202d2192007041306031009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e0141050132f32112061a10056328090101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c0380204050c2a060111060102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f040201c0201e030301e0100e010905012c040802051d04070101b1020e020d053c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c30501300805130f019406012d30fc02b3423e019306012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e10205318958042d0403048931a6600c2f5c050700,503) else (0x1895b30fc02cd041a60031c090f290c0333d0180801a1040401f72eac02b301c02018060332f004aa0d070907060201c017240411050101b22c040e050e0e07012f854702ec40140c14070332f003f33803075a03a42d04080705100802318a01804020180c0602318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06011b02bb186027084018080230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070230a401ac019e07074911081f103110020d0e02019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f080333fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201c0211707040301c01722060f0208070002a301c11e19072206013e0220070400,603))))) else (if page<15 then (if page<12 then (if page<11 then (0x31b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060202d231b850303707041e0f090201b5019d31e17e38030e070230fd02d701c3030330a302d11010783106030101e230fd02cc0c0c70041119180b0301a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c03008050334a807010801b2050401c031070721050130a202d161373920060101c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b035b33ae270201af050433ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e040336a10108634f290705090603019d31e10a1e582f0a0608090301a70e2311040401c030020501c12f0205019f0e2c030533d50c06018028050534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f104106022f32e7185513601807090807290c02318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060201e333c620217f050533ce1107090117061f021246110c04019d31911871373f0a0707090a0202d131200f191f310808090235ab021c29371807060b15040e0c04192603020c0505019d319118680a373e070a0905019d31911871373f070307070504180d010101f72eac0382381f1009080719100c0302eb33ac0a75070a07050401170b01019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f1011081300,646) else (0x33fe100711040333fe170a0730050201e0130507052b060230a403e33807100502338f180191030401b7181217040332f004b7020534a80709031d0199060536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040301e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f107010605050301f00807030213060202eb33b5373f0a0e05040f090201b70c1e1e08070a07000180010103ad020408474006012d31f11302b4110f121806080a5e0c0340021e03012d30d102ca0711100f2c0c111f063b170e0110300202202002025a2d30d102cc022e5d10072a170b02380810030140020e0301380802014002060301328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070130a203b237030301f81731fa181012250950090130a403cb0f1018050261480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060101f92f8503b3372930080700,494)) else (if page<13 then (0x48632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0234b875018b030536da0106038f0c41030436da113c030436eb010603a50106039d300c03091806012d33bb12024c1f061724090230e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101b55b30fd03e944040d070133fa0920051b150602048931e1020604872d31b6045c4106032d30db1f1c04019c210c08025b651b1014050335ea045c0305019f1c41030401c01b21030433ad01bb25030501c0201c03040301e11b0102040302ae01aa1c0218021a0201090a02048731e304253741080408090101892d31d7049a040530df03d1040807150305080101c020100f03020c0700100b02002c01b532c53828081847084f0a0132dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a090231f32071030334b2103838101f0a0726090103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e02052d5b2d33aa02019e08020f0f0a0201b728080a0e0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f1207071f06013192740c1f103110160a0900,531) else (if page<14 then (0x201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e0109060202b770040a0103060702018060100f050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080101c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020108180201318a6120105e0913070140010320010304020e0301043c020220200202300103101004030102a101a9340e0e10100702240c0f0312050301c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c030906022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070136e60c2414210c0600,438) else (0x2ea202011040303ad020c1f61050131ba1f030204211e080a27500b012eef02ea404604022eef03aa083e4b050101e01f03020438060131f008170a070722271f310a011b0f08693005012eef03aa085e2b050104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c060102bc3193018f70040231e043121e2e11190701019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c0350a09040201c03f03020418060101b402e92eef02d21806244f2e1105140c0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06012eef02ea4003032eef038a200189040231b10878030202a52dfe03a22071050231db40026f04022eef03aa1b030330a302f32f090c0e6e0702019d32e1300f03020b0908022eda03ae0180030301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a0500201602002021e02400301018001032001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702202002022d31fd019f411e0109671e020f0b00,483)))) else (if page<18 then (if page<16 then (0x200103101010030102e9019d2f8703a22860060201b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e09380c022d01f72f8501eb01e01f09092f090233e9601f03112d060230a1028b01c03f07021807026e2f8502bb685820060301cc2ed803a21008510f070302a5328604480f090810080233fe210f18040302e9019d32e0091816110703309f01a90f300a0e060303996e2eea1b02eb700f2a0707090f0c0140010320020e030132d05c643e0d050130df03d10408070c060236eb3c03090705022004020202e933c618103f0a1701020c0a0102e930a42502f51007110860040b0b012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b03034001032008020230e36e01986a040a1068500903019d5a2eac02bb019f21161a080302e902019c2f8503f51f0e09070902120e0a18060806012eac03b357200907060101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea20200191050132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d90a18071917070330a302cb0e013018101208022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a030202ea20203004022eac03ad022b61100600,599) else (if page<17 then (0x40438030132c51b02ce7c10201030080131f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c0301049d31c2200121018d0602049d31e2020602ea019d31d8071901211d7009022f8502b36120105e0602048731d82001211d29470802049d31c12101211d3937080233fe10201804022f071226041d121f0826110b0202e9019d32ec2b030e060234e9010331b7018f0203400103100103019d3397020432910186020431d8724d0908050232e9018801211d1356070331922f431e111f38070302eb019c2f850395460f31070302e801b52eef02d21110013e1226200b0404861731c121011c0520361f11070c02049d31c90a0f0121097e06180a0136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c001970303202010110400,498) else (0x36e313090308093007013585064d690424060136ee042a030123060136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b012ef002b27a0640191f070201862d30d002a32f11100807212b0903151b0908110332ac245c5f081a070107100a020c3303020406020c040c0a0101bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e03080501c020011b010209070136e3390314040303953804021209070701028e34cc1c07162b0602328f201030061d02051e090201f72f8603a90907111f250c170a0231a769772010050204b32ed92d02851f3020211710231e070d02402817050518060301c0200117010605070101c020180703021407000180010103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d129030320010310080202020638110400,541))) else (if page<19 then (0x38082003010180041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a2010603970106038f180601113006014331c7018040380606070201804d022f0404018040380601051c07010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020501c1021d1e040336fc010701be1d030912050301bd12110f0f0109070101c0201e010504060134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c0106039901060395010603901804031130140700,397) else (if page<20 then (0x2f850104432eac038a03032eef02ea2020018905012ed801b201c03b01850501328a01022d31df02022eef01042eac02f043030231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c0201803166f070133d6126e03012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101f80703023c050132c6681810301f31070101e51a020301f8071130040133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d030235e2081108080f0a2608031506230d01019d2f86028b01a808103f09200901019d2f8603a307700502019d329118106705022eac03a3102740050233c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d011731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a317086110060130fa01a20204183f0a0710080a0131e120018503023288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030020104a82802014331d9066120170600,525) else (0x810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020234c2087803030851271f040203da32900a0708080f0a170708081107280f012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a060231b2018d0208291d0a070201f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b10802028e2f30a30382673106022f85028b01c0013e111707012c018730d002b327190f081118080932101c0f0202e902a531b108282e11070210010231b801b70c1d0f050230a402db01c0030335bc03072a0710060132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230d00382304038050230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070203f02eef02db0f111f094e01180a0301c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f0908100a022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505015b30fd02d21f417b060201b55b30fd03f03d05020180403f111305024001032004020201bb061a22040335bf200a18020406010180601f060b3502070131b2018040271d01190700,552)))))) else (if page<32 then (if page<26 then (if page<23 then (if page<22 then (0x1fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc030918210502402002020420020101fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202601c02023e01031e02020233e961021c113001040801403e02020180601f030608330702600103201e02023c01031c0402027c01031c020203014331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd0105038f0105038b3c030918050101bd0a160a18051a070033ac01a702010180010134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140050108023e030108043c03015b30fc02f1423e01053b0801348101042f33d4019a1030190600,421) else (0x30b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f0504016908012ef002ae7b081c1c43070101e01f020501fe0105040830060133ac067d1f040101fe0105040810060134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701018040013e0a071307011010020101cf102003150c06012020040301018061021c03063803080104ac0102338f6030072a0502038d02420418021d0700328601022d31db018003012ef102d92018077d060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f0915060104872f8603a911105014070103980105038d3c03111005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b02710502019d172ffa01c03f0908106022021c0c0003af0102202002021c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110301b0300,466)) else (if page<24 then (0x2a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af0107359815019b030601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a60604503080602019d319101804049050335ad0201bb03042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c0a040334a3060801af0505060332e15201ff050c313942040107100c010180403f0504090f0701019d2f87028a01c0420e020e0801019d319101804044040c0c080130cd0199100f300a0e07025a30fd5201cf2d03070a018731070b020180403f140409060130a3028b0198283f090808080901019d31d318267f0a070702070a010a760a37091520090111060b01308501f601f1182711070504200a000180010130a202d9283872050135d81e384704031e02400301028f30fd1a02b730204802023e0a0102043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135b2024037031c23031c09014001030208020201ff021606260418070132ee10317f050c060235ad019d20050408060201c01f200505071107011b01cd01ff0c271d0602021002020808100301019d2f87028a01c01f31020f080134ab02130d04010180403f090b040a070120200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501801e0400,555) else (if page<25 then (0x5a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f090133e9600f100404018732bb6719280807090f090107010f0f0910030180601f03060b06025b32e7018060011e09080309020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b08010180601f0a080606025b32e70180601f120204290901018733bb124e010905100704180b020180400b34031e0601019d319101801828441c07012c35e307110808030c0a26060218060e0235f760031c06031a070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7601f06031a030912090135f7630c10061d030a11090132e102c90801c9040230fd5201ff060b01b8060202eb30a203a21068050230a102bb01802f18050330e601804304190502019d31910180404205030180403f030e050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30090810200900,662) else (0x432eac03b30303172ed91902b16805032eef02f043030333ae2802032eef03902303032ef002c958030402d10947113705022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020428082f030210280202400315180307060332f5073208080709071101260b022540020101cc7e073042160b050a360a01020e0202040c0202080830030131d702f21e7a04022f8503b302032eef02f04303032eef039023030332860104329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c03032eef03b302040204084f0402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c082f030320202003010701090e02170181070202b126190908700602019d31d1180e2a072101471f0a010180021e0301018001034004020202021c03010180010340100202020e0202040c0202080810030102eb33ac0604360a3806080f0a0113381070040233840847090847190721090002e9019d3291181018600701019d319101801828015f07012d32bb6f2008491f070302860180600f10063b0701018732bb6f110f08492838200a00,439)))) else (if page<29 then (if page<27 then (0x1fe0118092017060140400202780810030104b4010240010308040c03014001021001023008020202080201300e0202380802022d01b530cf5f01dd09011706240f580c03380103020836044405050280080a0f01070307190f082d04360e030801f7021f0827060308060227040036e1050a180623060136e1010603a20106038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e010108040321019b05022d34a107111020018f07023c010204042503002d3298029c2020390c24080236da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b402e92eef02d20810062426680a0201b70a260a040302bc019d31a9380a01ac030e080231c2027701051c1d11080301b70a300707050234c90f053408010605080101c0300807030224070001c03f030707018f0601018001012f8602f24077040132b801037131b102032eef02f04303032eef039023086f0501270414180a66060133ac5f0202400848030232b83740210400,459) else (if page<28 then (0x33c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911080a1e070231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013488010434aa0731192105023288380401050203190c015f0b0133c6225e030101f80105020703023c05015a33a026182f1029070101cb30a901c0032e303f070201f80721030201ff01050903021c20050132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0133977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff10018303037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002010207051c2105012020270300,449) else (0x34d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c030101b52eef02b317081e020375090202e901b42eef02d21e053e181f0902019d172ed41b02bb01800a07021c380b012d35b8020301e334de020334860103358c010433d7018702030101b5019c2f8502db10064a27090335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f0701319c435f030208100201020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050201f81731fa28082f0828080230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f07090805012f30a303825840050230a21901935e170b021c683708290c0231d902d1515f0403029033cd07021048111628190a022d34a30711101a070529024f08070d01100206030101b42eef028b651b401f34080233d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189280500,470))) else (if page<30 then (0x400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a070406013490010201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c080002d3010332f5010402010320010231d8010502160a01ae04010180010131d7010502203f6f040101e333e60a0e0928016e080120172f680401203e12030202ea019d2ee902e6110f30090f080a03200106160a0e31070a5e07012e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b00840290500,402) else (if page<31 then (0x34c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f04022f85028b01a818013e060231a9301010012f08071221250b0201ff030607040401ff030904110f060230e601802f14040811070131d902d1070a3f1137230e09012f8603ac06181f091c0c080101f730e1019f0838110f092e090231fc01f00f09180102130a090101f72f9748585f03060f092a0550090d0235ad023c7f040430e201a404183f050434a50c6f2020030607020180403f03020408070131f32071030235aa080801b0040335ad023c7f0403018041023c04030e0901090e0f0a07300900018001010e02400301020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d77808701804171d012f0a003390010232d301024332d102024332cf0180030101fe01091820050134ab040f0301338a01044532c70878082e0600018001010c0440030110010304083803011001030420020231d504781a0514202d0800,486) else (0x4a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070230a303a34d1a040234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070101b55b33e71f0505172102250413060a0e0133ac0104019d3291020431fb186e03023291183737040235b20816324e20060233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050140080831040002d901c1020131bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c0a01860601018702d22f8602e20f102810610901018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f0302043806012d02a4019831040135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060235ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919021d300900,505))))) else (if page<37 then (if page<34 then (if page<33 then (0x1ff11102004010a0b05020201070307060603060b06030c09012714161601338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b00018001014201014001010a010101a508020140400202780802020404020103d6010303d3010303cb040333040036d7030919040436f8010503ad04020436fa021d0309050101804f20030501805f10090601053208000180010131d802c908420e7806012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303902b030330a303a3020418181f03023291101018040233c6221540040110043c03011008020202060202040438030130a303bb1f162a050131bb1d038b1f040302d231da350505174827080110200202021e0202041c20030101ea01807f0603081f0701039073170301039001031f067a030203d931e1486704022fa002ba35030205175f080235ba48184f040230a303a3224504024040020201f72eac03da3010310600,465) else (0x35a4020b013605025c33c610111f513507020102070802102107020404020130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c3040878050133b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a360900,552)) else (if page<35 then (0x35a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e67030202f03310570805010439020032c401800f10021f30070130a102b30180083820060131b8018008391f050103f17130cd3c1818103f09380a00018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140100202040c7003013801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07500a01071a210707234f070132ac245b200819490701081030030132ae651b18281f2a070133d72f0a0e390f0822080108200202101020030132f955065704020a1e019f1127050c0709071101460d0201fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040301fe0109080d06060333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe011117081107370800,520) else (if page<36 then (0x40400202023e023f040001fe01050408050201fe010c0530050135aa083847040401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a3291041040050138010103ad2d3284241008500702404002023c040201018001034002023d040035af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a0030101800101328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f2403925050101e430fd01ac01c6172101020c0a2c0b020401030220020231b2018d020826062007016a021405040103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d251d033b0900,505) else (0x1c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f0902041e1a18040301fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f9262002180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df2907114809011f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060232ee0e01291f1112070240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b070105650214040131d8074a0f122718084009000180010102043c0301040c300301019d329b096c040230a103a20266023f0600,585)))) else (if page<40 then (if page<38 then (0x5b34b60864023e060103105f04040202023c030135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070103d931d95047040235ab027b030335d80677030331cd02830816401a200702021e0202041c02021010020232f330660520050134b2101769040201b630a102db180f30391f080101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a050133d40104318a0180083804023384500828122e170701318a0180082f040334cc03190c040201ff110b050714060103880c11030d1306015d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c0101890187339a050a12140b420f17100c022f8502b30180400f08060134b21001800303018830cf02db183f390603104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b3102009050301c03f020601df20030204087007013302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b6509010d6401c00f171909070301fd0f3005041860400800,500) else (if page<39 then (0x338e092807090f06032f32fc090e22081007080a0a0201b5338c290807090f03073f0a0102db160140272a060140370228040101f80105020703021c050102d76330030201b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a4632080220010208010204100201701008030110100202100c020218080202080404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301040c70030140200202021e0202041c02021010600301028f33c90e6f040203060a09372840410800,417) else (0x35b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037030433ce191f192126070110090108020e030132c6681810300f06030804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f080333c80e0109382a2507031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b020302ad12020c2105021b10116f040135c1010301b530bd02c74061050132f91b3203021b10225e0401338c08020334c6010401b501053393010432f41f020409160140040232ef07110e020837070234a9010533a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37123f480800,412))) else (if page<41 then (0x200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c0702031107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c1010801f510020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a1404012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050101f00c0303010c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020332f5010431d90801870302019d31d9503f040234aa50221d040233cf06027e0905022d35b0020333fe010333cf010432f501870820490500,529) else (if page<42 then (0x1d7181003020351070001f00f0302041806010180601f0302040850080003af010210100180030120010310047c0301200103100103020878030120404003010e0220030110010302081803011e0210030102040c03012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b093503400801018633a320080711080722090231cf01e01e06013806032d339b010e090d0b031d1f0a0b0201e0100e0146050301f00e01054102390701020c090a0f0247384e090003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c0410030133cd019f030d04015b34e60407094d0600,411) else (0x3db2eea02e508081150111e09022eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c010204040201018701b333ac090c04080601420a1c09030e0102550200349e01022d33f502022d33f3020233f30201800301070c0312040101e134e41103010394010403910104038d01040388071110040134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040331c202c419212d050303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010110021e03011004020202021c030110080202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c03012008020202060202040408510400,401))))))) else (if page<64 then (if page<53 then (if page<48 then (if page<45 then (if page<44 then (0x180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050132df01e963018c010d09070102c9025721260606011c01022d01cb2f8601ac01fe3f06031e020403011e01021c04025b04002d31a803f10301349d01022d349b02022d34990180030101b401b432ef060107120404041a031b03080a2d110132e002c909086926070701349501042f3493067a065a06000180010138185003010a07070907122e070130a403833037080501200206030120040202020204030101b533a567070159060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104011c01010810100301180741370a05011801021e020803010401011e0102060257030001e333cf01a20301349c01022d33f101800301028f33d27926040135c838020335e818361c040102c902781610070456080001800101082002011e01011010550300,427) else (0x1503020401070a260a360a0101e007180c040501e01f0903082d0f07020809070640020831080103b201036b4001bf060308102808300a011f03020c121e0109082e0a011f0302043807030e28090133e7010433ce07121f3a050238182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f080302d131e017110f1f06045b33d617110f0a1507045b33d6100711200e070418070612190709050a0903011e0a073705042801045b01f731de0110212707045b31e701f00f09040407090f090d02080a0f0201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234b1130617210f0b070234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0134c2010333e76d020234f0066713040132eb0e32510402319902be1811380a17070201ff03020c040233de096e021060060001800101040418030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e080001800101181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f05b0400,568)) else (if page<46 then (0x280102020e0202040c1061040034c00102349701022d3495020233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd12018004013395010333d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c10086906016b01ff0603080f6107010810170960050134a30711070302040819570a013801032117184904015832f6110e02171948080101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005035b31e746019a031c06090199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040202b0030418070208070401e0031c0c053006030c10090b2d0739070102a80e11090404300937600a00,520) else (if page<47 then (0x31d908483609050132fa2b57030231d602d30828071040070202d12f8502d3080f08402808090110040202020204690400018001010c010133d901800903010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a000180010101e333de40440401081002010e01010801020c040803010c01020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c20198020102ea0180020130fe02d208161a60060102bd019d31d33e181037070102d1070118100d14080f300a0132ba010232e102e22c0c07091f20080132ac018018281f050102021c030102e9019d3291183710610700,387) else (0x273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b10940377205000180010132f620402804012e01b42eef02bb170719490a150a0135ad027b10040102020c03012eab02f012400f09710700358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018934af0203018833d502018004015b34ba79030134af020a0274050131c21f0169040135c1010335b1010433ce1002035d31f102be094005025d34b8020434b7202003025c31d701f00e061c200739090102ff30cf091006200a070907290b0131bb1b02ca0927103021080135ba6020030101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e0301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b20848030235b20104019d31d93003032e01e033ac03040328203f690500,418)))) else (if page<50 then (if page<49 then (0x1c020100f09050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072102018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f070402372109010188018730fd02ca0708090d0b12220b090c0e0135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a204605017c02027b04001b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34bb027104012e35a2670301349e01032f33f10261040108010104730200,449) else (0x1b02b2040105021a0f1102250b032f851a02e10f111f0603018d01c003130a07021608035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d050531d80701091b0508019d30c101c0030c070a07056a01e13f090406019d2f8602cb260a0f070208100a0401c00f120f0f05031a02b704031c0d2a07040b0f0a0710010e07033801a8100b0429030c08030401dc010f0405019d30c10401d20a040c04080402ca4603071001030b080301c8070a160a150604309a02b31007201a0605272a1c45019808020617041c03170d0502ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca21171904041805031807090604029f38070504180807040207200603070509080212200601060b060302b61e122108050302083902051701020c03060b02550401d205051404070438050b020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103c4010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e0220060233c7070819011f32070135aa01020c0918202a08012eef039d022604012eef02da400804023386270406070723070101c038060121050102cb26190908101a070101c02018071105012ef002cb2619091806031c110803052d34da120707090f07022eef02d91a2f0907080b01860900,545)) else (if page<51 then (0x31a701e0020702be0a0e020807060331a701e007090b050431a701e0020731ff01d010100803060401e0100902040503550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201990711100f050402b00109019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f02080721070202b80107190707212008022f8501b301c0172805030199070729111f060332f6080910080304121e09035b32af019f1f3a050402ac07180238050401b70a020501c00137030401cf0108019f1802201805045b32af01b7072317060401c90117180a06011106070a0301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b516a018f10300704010e0a0f08070830090101870b00,513) else (if page<52 then (0xb1d100106050302d90804200c040307030819010e0f1f060432fb11060a16110e070401830201be140c030e090502080b021001d010080a07063107090201a71a090633050a070102f5090808010e0905031f0a030a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f06030109100f080a0710010e0a032f8502d9220315080a060806200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17020807410101870b00,480) else (0x1f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050638019f09100f050501c10e0109140b060501c1010610090603052f8501bb01c303063801a8100b04190604018d0401c308040d1007036001900f09073106056001900f091820060502ee03020309180f050408030d0c03190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201c31a020501bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b70711071130060332900104380104170104080104280103201d020402cb0c19052205035b319602d00702201f070331cf030e1008021e011e090301af121f17040301f72ff001f00f09010e18090f0a0302ac2237030402d9082003050708090729050609100f11081006045b34b01702200f060502e1200709070503100f39030412200706080a01870700,500))))) else (if page<58 then (if page<55 then (if page<54 then (0xa0e111108050502fa010602ee010602e501063e010601ff030e0b2a05063012020601d80a02063801073f0307030606070709040301c0330507040201b7182a030312061a1004030609060b1e0106070201cf080a1a040502030e10010e0f060402b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a072108020711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401c020020505051008071118070401e10e0907040301d007021e021d02050d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c2004035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807180a01870900,463) else (0x1ac019f1f112f050301c00f1107170503019d2f872d5d01c048081001180a010c10030503042c1608012d31f00c08029d010f070b06010707090f090d14120101d7091e010513060101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c070804300602029e1e0a0e121e06022f8502d90109073806031a02b1061207030213080402ca0e01240420060302c910111e040333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e02080705050910010a041106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401b70107019801a618022f050401c0210e030402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d0709071201870800,480)) else (if page<56 then (0x2b00f09030d08071929090102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060202d22f8502da10181808070201a80705020a020e28080302b00e010907090f070402b00e0119040602bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f02080903070402a5030701c107073b04040a0e0208071206047501a9172a07070707022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e23060202b10e0a1e12110602080d100f2005035b32e001d03304020f07032d32f901df030501af3002050a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060201c0350a050c071801870800,497) else (if page<57 then (0x1e0180703020c060101d70910030501e007090f033506022d2501f8070702080f0231150b022fd81b2702a303050817201a0a03019101ac142803050f070201ba01c31d1104032d02a4500a0e050201c3041910030c06025c018730fd02ca030408090d0b12220c03018d0401bc04120a04100b0902018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a09020283111e0f0109060302d7021e2103050907010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090f0c0301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d1004050401dc040c040b060301d6070d130a1506040401af2d040c050a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a001c03c3020101eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e8010302e920020234b11a17030234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b01870800,544) else (0x380810030140040c03010838020220010308180202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906042f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f030402b4102807090711070130a22d02a4501110060102c9102f030501a201b20e310e050502c42807030d050334ff0d1241040401c038020418070804290504029c3f030e1007030e0801380707070310010d08012e309902b13311070510080201c020180705050201c0201f03020c01880700,510)))) else (if page<61 then (if page<59 then (0x1902f302072d02df041a010306070201e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030807020a030229080a1802070503018e0c00101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c0202201c020230100202300103100c020202bf0409131112050504090101c0201c030201c0300c030401400103200103100202018d040001e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c0201c03030e060101c01b24040d0501019f1c41030401c0201c030908060101c020020501c719100f0302018c0700080840030108043c030138082003010804020202021c030120101001890400,406) else (if page<60 then (0x29045d01c00702054908032904253801c304070a3f110a0204872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050130a203a9040d040101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f030204080601038f0f0c0102070204019009001e0240030110043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c0301040408030120200202201e0202319601f0080718050230010310100202300103100e02030101c020100e01018f060001b001e0100f040401b001e01e030501b001f0020601e0100e01050438070102b510290e012106014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020708018e0800,468) else (0x40021e030140041c030101ff090310251b0601319802c9270303080403210318060231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d3297020402f70908030233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022010020202a40f05042c0f090310090102cd04070128050302d108190f29050202cb0d01090f100d1c080202bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f08012f861902b10304019d2f872d5d01c05011070240010320020e030101c03f03060813060202c03c03090705024001032004020201c708111c03050202ca07110e0239020c080102fd2f8702ca0708190f2d0b0901030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a09011018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d90818081007060202060202019f303003030404020202b81f021e1f050332fa1206020f0f110905020801910c00,447))) else (if page<62 then (0x2bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040207052b29040302cd1721030301ab110722040402d9010502d5010501e9010501c5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c090808035b30fc6b46019a031c09040416290c0132cd0103018731ca4003022020020230a1010401f72eac038a03033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020430a31a02f0070920060101f0030c091b1d1f01910800,415) else (if page<63 then (0x1c0201f03020401980700200102080102024002011030020133b5180803012001030204040301201e020238080202180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d060201b70c020501c0031d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b0250308043501940700,395) else (0x2af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d2005020201023801f807111f11011e08012d029e0650040210010232ef07090f072908070202c9100f190710060101c0350a09040201c03f0302040f060102af28020602cc041904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202ca07111f040302bd10080729050202cd1b1d030207031e031d18060202d90f121704020f0504100807190703018b01c02602171110070202d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d0704060211090202d9480c03024001032004020202d9010501e920180304050131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301f8050211040202bf020407030e060201e01f020501f80703020c30060133ac2802012d7401a90304111b2408022e02a80c030c031a0a09110a015b01f72f8502f52e10060129042501f80304112c130d0a0202be37040606040c070202ae370414080401980700,489)))))) else (if page<75 then (if page<69 then (if page<66 then (if page<65 then (0x40010201fc0309182105020401020220020133ca020c090d03201d08010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c030501202002022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc030908300502019f5d020301c0201c0201019b060003b1010102b2010602aa3c02010918060102b2024105090212019a080001f80703021348060101895a33d7030333cf08020333d4031047040131d101f807050c050302b007070a0e050230f701f80f0b0c41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b010533e6010402ab1107030333d710060140050101ff030e030d3f060120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b5339301100402020e020202cb09070303040c020202ab2808043001990600,385) else (0x400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030160019c0328280d03070103ac01020202019d030001e01c03030638060101e01c03030e050201e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020101e1010204110709070231e801e103041e033d07015b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e01110f24060101fc03041e1f21019b0700,444)) else (if page<67 then (0x2ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102b8050307170a130d080102b81138030301c0012f01070705070101c0300807030201a4070035b752020120023e030102023c0301200838030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301040c1001a104006b46019a01021c0908161a0a01018b01c31c2003060602018b01c03f06031806015b30fd02cd0408091f19080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305021a02b118270404018b01c31c2011050302cb0e092c0c070901a008001e0240030102f03c0201200103020838030102a20d130b35050120010302100202080830030101e00502170128060102ea2102023e0220030103901c02014001030208180301018b01c03f05040811019f0800,462) else (if page<68 then (0x1f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a8070008010202400201380810030140010210010202080201300e0202380103080802020806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e0807060201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c18042501a40700,372) else (0x2d34b8020331e8010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b0601083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b04110f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b1060502310a060202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f0419080201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c01a80700,420)))) else (if page<72 then (if page<70 then (0x41002010e01013c010201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d10090134a60a031817090c0701019d3290020402e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010840040110010308023e030110010308043c030102bf010501e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d040231d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e060135c1202001a90400,403) else (if page<71 then (0x32b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d070101f00f0a1806050201f00f0c18041906012801c80f090304090f03160a01030c0903090c0c1408010503050410080f07020c091305030c0602040809100b040811080101090503060a0e120e0901030c0903090c140c080101a90e01090714060313029d020801c107070121050413029d0e01091806042d01f00f09011703130802083901f00e0109180106090313029d0e0124050432862d01f00e01091b040f0a0a0107030509031804110802018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc0303150402100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618231001ad0700,462) else (0x400102080202013801f807070a100f11080202b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b304003501fc03041e1d02010901b20a0002c950020110023e030102023c0301100838030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb300709040101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f020501f906050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a05030c090304060b0602070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c0907141d01b00800,434))) else (if page<73 then (0x1e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d0601319702b026030502b0071f0202021c070101f80703022b050201f807062a040202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0301b70900,496) else (if page<74 then (0x380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f70103432eac03900301022020030102f520080e040101fc0102110729060201fc03040d111f060201fc01022107190101bb08002d2ff4039103014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c050233b2010532ab010531cf01f80d1b0402319902b10608040332a601fd0c031905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c102001b80700,488) else (0x1e00711030201e010080704012002060301100c020208080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc030908101b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff030601f808090e0217060103d92f8602cb0304080c0d01160a0101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c01c10600038a010101ff0302040830060101ff03020418050201ff03020c102001c0070002043c030102f0010202080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e01bd0400,404))))) else (if page<80 then (if page<77 then (if page<76 then (0x5b01042d34b00203015a33d6030331e0010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac010502a40718030330fc02ea070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e005130711050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e0208030110100202100e020208080202080602030101e01002043201c607210208060101c7090001b001e0100e010504070101d709030d0b040301c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c040801c50400,332) else (0x1004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e021003012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc0700101004030101f00c030301101002020c0202030101f00e0101cb040001895a33de03022d34a8020301e333ce10030234aa010402b7010402b007092001c90500,380)) else (if page<78 then (0x1892eef0202432eac02f0030118010101fc030c0c0a0501020201db030030f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001e330fd5201f80f19060101f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f806011110050102b7041b0401d60500080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e01d10400,346) else (if page<79 then (0x2d34a8020301e333ce02030808020234aa010402b7070108040110040401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010233cf12020234b10103018934af020302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e1040031c219020101ff030204081001e0070002041c030102080202040418030103900102021002020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f8502f001db0300,335) else (0x282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d020002020401f9040035b00101358701012d358502012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040030ff02d9020102020c03010206020204040801f1040002040c03010208020204040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa080801e90500,312)))) else (if page<83 then (if page<81 then (0x1c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c402c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101ce02b7020001e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb02990200,284) else (if page<82 then (0x18f0101018c02fd02000195010101910101018a02fb0200019d01010199010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a40101019c0101019702ed020001af010101a8010101a402e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c802c90200,288) else (0x7603a7020001900101018c010101870101018301017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b010101970101019302fd0200,280))) else (if page<84 then (0x5c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a0101018501017e03a70200,224) else (if page<85 then (0x2101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901013501012e01012603f702003f01013b01013801013301012f01012b03f102004101013d01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f03d10200,220) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012503ff0200,238)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5493 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5493, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1566,0x6a7049411808804001f20f207303901520980448184074030,32,0x4b80f3803b0be309f455384ea0ef904860ab830f0cd6199e0b9c03d000810f421e470a09552a9e4e4c7040c540eac2b8894b06790fc05574a5a939b⟩,
⟨1566,0x6eac49410007c83c81d00a904c018407c030,62,0x61088fd25481e849a805ea268a55388f381c617c6445c79a90dd1cbc396c30f139f27384e747e205f412e430d890f921c2522227c608923024184f7093e9489286a50189fc85fb2ae80020704087a10f225548ff14c32a5a54e03eb0dce23f4385062a0ae2225e4a5833c87e02aba5580ab287b0⟩,
⟨4583,0x1baa12507e02000f907903a01c80a5,10,0x90e13a024a0437486e11fe23f4385062a1296⟩,
⟨604,0xdd56b2049410007c83c81d00e405482600c2030,65,0xa2920b04adca5a8ee626ae3e708ba825c0b801c04928120c050c28d01e7154e243827880ac84fa09f64e804ea0bc70a563f280e50bd81df20ab8881898219a2335866782e72164396c8f38955001047f8aa793931c10530ca6f95012a0e546ca9687d60eac37388fd0e1418a82b8889792960cf21f80aae9560⟩,
⟨646,0x49410007c83c81d00a904c018407c030,22,0x7e2089f130c48c09280de82762097030f095510f247f88fd0e1418a8530ca9687d6225e4a58ab287b0⟩,
⟨646,0x24a07c83c81d00a904c018407c030,23,0xab84ea02e71b8c39780f1861223cc0a18ab015650f604a5800414c30fac1d586e711fa1c28315033c87e0⟩,
⟨646,0x12503e41d00a904c018407c030,19,0x37188f30fc7249e4d989ab02861c1047f8a6195012a5a1f586e711fa1c2831508979296⟩,
⟨686,0x3b00f30700364190098,3,0x3f1c9b31356⟩,
⟨1566,0x69b049423108002600b0028,10,0x78f01b80dea259caaa8955001021e470a0c54⟩,
⟨646,0x9281f20a904c018407c030,44,0x25462f3058707cd0c6a27884ea061e2ac055948ac1157055c25c0a3b146717be17ecaba155f039207289bb114f22a24bd05e402860010382043d08791c2831504aa95012a701f583ab0ae2225e4a5833c87e0⟩,
⟨457,0x9281f20e905482600c2030,47,0x4a0c5e80b150f6618dc4f109d42ac051d8a33953f2aca18785ef8c362ae84e6c8ac11572abe072415701ca26ec453c8a8937525e82f200040e082a021f583ab0ae2225e19e43f0090411fe4a58441828610f2385062a0955⟩,
⟨1566,0x375624a0fc06d835010007c83a017c0a903f00f0060020,17,0xcd11f4a396c8f990d2243e17b061b087a10f225548ff12961b9c47e870a0c54⟩,
⟨1968,0xdd56a734da24a08003e41e40c805482600c2030,26,0x7e211ee130c48c03808de82762553812e04fb2aca14acab6095523fc47e870a0c54298654b43eb0756225e4a580e4955d⟩,
⟨1566,0x6a734da24a08003e41e40c805482600c2030,49,0xec40b804d744c10cd1199a13eca5c13472164396c09e94d329a44d5c86914060c3c17b061b15740f602750004087a23fc4e4ca61952d1b9c47e833c87e0120823902e80883050c21e470a095503923f28a8087d6225e382062a1296⟩,
⟨1968,0xd3609282000f907902f8152098,12,0x1e3634b00dc096712aa002043c91fa1c2831505711296⟩,
⟨2272,0x6b244940f907903a010007e03080f0060020,18,0x5dc88e027424f709d885ec17da55b0ab291fa10f421e470a0c5412aa1f80a9687d6⟩,
⟨1566,0x24a08003e41e40c805482600c2030,17,0x61e0f602410ab008e00392220c43c8e1418a823fc472028612aa4a5833c87e0⟩,
⟨1566,0x12503e41e40c805482600c2030,28,0x5a20b9c4ea0e5e03c618488f3061e0010530c3eb0dce23f42b88ab008e00392220c43c8e1418a823fc472028612aa4a5833c87e0⟩,
⟨604,0x9281f20f205482600c2030,29,0x5ec04b843708f30cad1cb6371866b061e11c021e88ff14c32a5a1f586e711fa0cf21f8047208ff252c220c14308791c2831504aa81c9⟩,
⟨457,0x4940f905482600c2030,18,0x6e311e6055c493c12e01c91c1047f8a6195012a5a1f586e711fa1c2831508979296⟩,
⟨604,0x4940f907982a40c2030,26,0xaaa954e2ab606b0aaf89c4204000207040bed191233488fd0e1429441f589fc957417d82dfc77c8d0e0392315094b07e0⟩,
⟨604,0x334424a07c82a40c2030,52,0x243839245f18bdf24dc557c5870a3413ac02ac1ec00fa0b500f3810001ac0b3c0808aa68008298654e06e70d66200c44bcab28bed27f2504caba06120cac322466911fa1c2852883eb154f272638204aa8bec16fe3be468701c918a84a583f0025c⟩,
⟨457,0x24a07c82a40c2030,28,0x24382f4c6568e4918042f7caaf955b2aaa553812e156817da40348078cd216fe35980e4912f1b9c4a588fd0e1418a81f80a6187d6⟩,
⟨604,0x19d112507e03300f905402640e0030,27,0x49047ce1304130a39005f48d9119a64018aaf87122ab61bf4aaa895523fc1f80aae95601bac35988fd0e141df2343862a1296⟩,
⟨646,0xda709281f20e804e02640c2030,38,0x145806512e440182f6032325404f7004380fa0b5008002cf000823f421e843c8e142ac03758aba0bec1df21f8020003ce2a9a553812e0b7f039254b4a5107d61a1c315094b0955⟩,
⟨651,0x6a6c4940f904e82640c2030,46,0x2e805fb0b8441008160f6b1468011880882e709f832247c70fd41c1047e843d08791c2852b8a9c0dd60aa04fe4aba02020010184820003ce2a9a553812e01c92a5a52883eb095517d82dfc77c8d0e18a84a583f0155f⟩,
⟨646,0x353624a07c82640c2030,32,0xdfe27501919304010e03e814301ac0b3c0a2c5f4955f001055806eb13f92ae82fb077c87e0079c5534aa7025c16fe0724a9694a20fac343862a1296⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨604,0x24a07c82640c2030,40,0x27b817b02fd89720f122f2035e82e905d6035417501610dfe556c1430400079c5534aa7025c285055d05f60ef916fe343894b007a001047e843d08791c2831504aa87e0294454b43eb01c9⟩,
⟨646,0x3753a6c12503e41d006101f00c0032008,23,0x17e46169431254009b40b08ae30c201bfc168929610f421e470a152d0fac072412e00f90010315028e8955⟩,
⟨651,0xcd109281f20e80480184060029,41,0xc2d254017e457194310230055013682a902c221e843c8e140fc003e46ea86112abe556c14303f6079c5534038155d2ac03758aa793931c10002077d152d0fac147427d825c12aa4a5862a01c9⟩,
⟨745,0x1bd6dd4ec8758f9d012503e41d006101f00c0032011,32,0xc7251945771433186a2bb02fc929e185a2bfc950054715c610f4226097017d855d0704087a10f238503f00dd50c2254b43eb051d12aa4a5862a01c9⟩,
⟨651,0x66884940f907402400c2030,56,0xf421b24479877d184e07042fa0bec253c1ea42fd8aff254013142a38ae30bf2040c0e31489286a501817486fd05163754308955f2ab60a181fb03ce00e03be477d000810f421e470a07e02a9e4e4c704152d0fac5574ab00dd60392315094b154d0a3a13ec12e0955⟩,
⟨745,0x1b22d646a6c4941c80c805801d00d8064828013a09104001c40c2019,15,0x151c314062a14d828d05338c701a9c382094b051d12aa557c6680c54⟩,
⟨745,0x37af9a212503f01f20e803080f8060028,52,0x146838900f48ceb154606dc97592ed15c60ba447405f60f542fb03d485fb10f41f80a4c94e72ac455a06ea86112abe556ca9687d6286a519c77e86fd2aba048428e88791c2833404ea013d280c255400404fb04b855806eb12960dfe07241458c54⟩,
⟨803,0x1b22d646a6f34424a0e4064029811c08c03a01920a0048818407e019,29,0xc700b3c0d206a703250a8e150c571806e00c2116413205d00982239043e129610f403e4604955f024214744aa800810f238506680c54⟩,
⟨745,0xdebe6884940f90740184060028,58,0xa5c10260b7e40d8934134808b406dc3789291113e22609758ae3113448c090612a027b84ab093e82e90646275009e8efd289a504ca03087a10f247f88fd0e1429325364a7380f900100a2c37e955d2ac037586ea86112abe556c37f952d0fac147427d825c12aa4a5862a01c9⟩,
⟨803,0xdd56c8b58f9d012507f03f01c007e83e41d00c904c0244060028,32,0x1ee23e2483690db204a49dc93292680de241009d2089a26904870948889f0fb64bac918120c25404f70956127d10f247f88fd0e1418a84a58ab51562⟩,
⟨736,0x1b22d4d892844a0fc07c83dc19209604702200e206102d0160060019,25,0x2430c5e29b01700a671c16089490f889c1c10002c03d000810f247e870a0dd60392315094b051d12aa55a8ab1155f⟩,
⟨1014,0x1bd6d4de7404940fc07c83a01b20c90488184060019,49,0x14650c7e50cc63885f123cc49401700c72297252d857f8d2719d635a09a407af25d64bb45718e0810f247f88fd0e141bac3754308952d0fac147494b01c919a011784728c2d2ad425c05f615742ac4557c3f0095504b803e40040c54⟩,
⟨736,0x6a6f3a024a07e03e41d00db06c032412207103080f0060019,28,0x248031c817014b9296c349c6758d680f5e151c9b00aff23fc47e870a025c1baa1844aaf952d0fac147494b01c912e025546680c54⟩,
⟨651,0x66884940f90740184060028,55,0x22245cd94840f6450bc2ff0a7114e817b84418c35253c0b805360a671a9c0fd84728c2d064655c04b815630a562fb0aba02e91baa55a830895622abe556c37e86ff10f421e470a07e029b2539ca9695380fac5574ab00dd60392315094b051d09f609704aa828b⟩,
⟨721,0x6ea04940a804c0184032008,11,0xb442a2155b158c557c60695622ad4382062a1296⟩,
⟨646,0x334424a07c83a00c2030,39,0x5501548ae32abe4a80927955b185a17c414302d12ad817e4aba14310230045c13682d602c20a2c03d087a10f247f88fd0e14252c1f80a9687d6039203e40040c540a3a13ec12e0955⟩,
⟨651,0xd63e6884940fd07c8184060029,36,0x56c487c9da92a1098a2b8c6050264027a046caba02b80550046016b0161252c01e88fd087a10f238503f0152d0fac03e40040c540a3a13ec12e095517900a18ab51562⟩,
⟨736,0x1baad63ea734da24a0748184060019,3,0x14ac9829562⟩,
⟨745,0x5c022008003881a00c20300178080022005,2,0x60044c⟩,
⟨651,0x6b1f34424a07e83e40c2030,60,0x4580f38533955b05d21b243be85f6110617d061b07c812e0487c44e0898273c2fa4915122925f24bdc98209d4027a51d8a1a940627f255d017006ff05165588704000b001021e843c91fe23f438503f0152d0fac5574ab00dd603923150aa6851d09f609704aa8bc8050c4ab094b13dc⟩,
⟨651,0x334424a07e83e40c2030,40,0xe2252e4a0b140f2862488c157826d05ac05840cd922925e814e837f95550394556caaf828b27b84ab003d087923fc47e870a12962a5a1f580e480f90010315028e84fb04b825545e40286⟩,
⟨721,0x34d99a212503e40c2030,23,0x17e4616943105a2045c13682d602c2184037f807a10f421e470a01c901f2002062a051d09f609704aa828b⟩,
⟨646,0x19a212503e40c2030,43,0x2f4c23e033c25f24bdc035006113a81b24137013d0f2c23fc472087c05f2501861705fb2ae80b80aaf955b05a20a2c143051d01f213ec03d000810f421e470a09550fc05574ab00dd60392315094b025c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨651,0x24a07c8184060019,41,0xae32540046c61682a905c017e46ea957428620ae008c011704da0b5828e80f900f421e843c8e1412aa1f80a9687d602c21bf4aae95601bac4a580e4800818a855a8ab1155f2ab65554aa70286⟩,
⟨96,0x375424a07e83e41d009d0488184060008,47,0x282815b0fc7243e487060880602460483095000081c1047f88fd14ae2a0254b43eb025c2ad4558893e92ac27b8302478b9441284c0abc3a387e01baa0ae0aaf955b2aaa1bf4aa702862aba55806eb1296039221e470a0c54⟩,
⟨96,0xdeb09281fa0f903080c0040008,55,0xc6861a89e2243e27509509305056e01802fa147228621330a1214220bd001d415789700e8e2fa8aba007a001047e843d08791c2825543f0152d0fac55a8ab104fa0516553c9c98e0804b830246ea82b80dfa5574ab00dd6252c31500e4955f2ab65554aa70286⟩,
⟨96,0x9281fa0f903080c0040008,33,0x5ec12e423983a38bc805180abca1a942800c0375415c11fa10f421e470a09550fc054b43eb06fd2aba55806eb0c54252c0724aaf955b2aaa553814313dc⟩,
⟨117,0x69bb3a224a0fe07001fa0f906d82f813a091,11,0x49a09520f4220da3c688ff11fa1c2831509561296⟩,
⟨652,0x6c8b3a224a10e04701fa0f906b035017c0b20540260122061010006002800c,34,0x8c290c3254649b85870a341ede0ca40a80f87099801d49a40955001047f88fd0e142a9e4e4c70414d92a705574ab00dd618a8557caad955524fa4ab094b13dc⟩,
⟨694,0x6f5c4940fd07c8184060020,58,0x2f509720d5c1af461b068b260a2f2095012eb051850d4a14141310f425540b095622abe556c145806100cc01c012e154f272638206ea9229113e21e4948875c243e48a84ea02d800c01bf4aae807a001055806eb01c92aaa553814312ac2a5a1f588ff129627b847e870a0c54⟩,
⟨96,0x4940fd07c8184060020,53,0x140e0518508c975868d25402eb49818bea2ae80ad890e075c2522227c6ea922a2452275003802d800cc018403013dc255801e843c91fe23f438503f0154f27263820a9687d604b8058437e955d2ac0375894b01c900103150aaf955b2aaa5538143028b⟩,
⟨651,0x6d3b64224a09402000fa07103400c0052020,18,0x2348ba90d7a1af05cd80660d161a4015791fa10f421e470a0161001031504728955⟩,
⟨652,0xdeb6c884940f90308168060020,35,0x5c84f10adc13a84c142f3828b2ae025c43a3956317d430b4aba095500101f80a9687d60dfa5574ab00dd618a84a580e4956a2ac401809e9155f2ab65554aa70286⟩,
⟨694,0x9282500f90748184060020,30,0x35e85fb0d164c145e411fa10f425540b0956200c02750182155f2ab601e800406fd2aba1f8043c8e142ac037580e48c54252c5554aa70286⟩,
⟨647,0x6f5f75624a07c8184060020,33,0x474182001982f60287105c220c47f88e410f817ec8fd087a10f238504aa952d0fac058437e954e050c5574ab00dd6252c07240040c5400c050d415b1428⟩,
⟨694,0x6f5f64424a07c8184060020,39,0xd003b106ae00c22e6c2fa068b055e55c034809700e8e558c5f50287286a50a0704087a10f238504aa87e002c21bf4aae95601bac4a580e4800818a855889e9155f2ab65554aa70286⟩,
⟨96,0x364424a07c8184060020,48,0xf0a1f2c4f1076b173627502fc8968260a51c8a18947e0bce5090a11828b2ae025c43a3956317d40a306169574056c4f4843d08791c2825543f0152d0fac1bf4aae95601bac315094b01c92ad45588aaf955b2aaa55381430060⟩,
⟨96,0x24a07c8184060020,4,0x50e55d0ab60060⟩,
⟨647,0x37afb2312503e40c2030,48,0xf862e486030a3c0d201d0c6ea8bed02c21970a3b0a341c48334067585c00b8a52643eb065813a80c10a14155f00f4002037e955d0fc021e470a15600d121954030095504b8553c9c98e082ab65554aa702861bac072462a1296⟩,
⟨651,0xdebeeac4940f903881a00c2030,49,0x68a1e844ab046807c502da28f08fd087a29b219708428a341c48334067585c00b8a52643eb065813a80c10a14155f00f4002037e955d0fc021e470a15600d121954030095504b8553c9c98e082ab65554aa702861bac072462a1296⟩,
⟨651,0x6f5f75624a07c81a00c2030,52,0x2418257c90e0b9b175e4c105f4828b0d6a1a2c8fd087a2a5a0584ab10a341c48334067585c00b8a52643eb065813a80c10a14155f00f4002037e955d0fc021e470a15600d121954030095504b8553c9c98e082ab65554aa702861bac072462a1296⟩,
⟨117,0x34dd9a312507f03f01c007e83e41e40e806482600c2021,17,0x12f10cfc4a8003a92ac2a9c195432c154f210a17002e289552726382062a1296⟩,
⟨652,0x37afbabd7b6b1c4941f808003e41d00e506482000fa06e030811007c014,18,0x4408aa3090e30d89758ae3243e48f4918122a10f247f88fd0e1418a84a58a4493b1⟩,
⟨652,0x6f5f75624a07c81c00c2030,70,0x4778a67186c34e095691e6051801b80330bb317680a7c5cf89b917d221e80b095620ca01970a449568181230b84af807517900a2c9e902872a7054b4a6c8a341c48334067585c00b8a52643eb065813a80c10a14155f00f4002037e955d0fc021e470a15600d121954030025c2a9e4e4c704155b2aaa55381430dd60392315094b0955⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨694,0xdd5eb2353624a0c804041f20c905002440e206f,8,0x14e8299c61b0d38255a479894b0c54⟩,
⟨651,0x37afbab12503e40c2030,68,0x15464bac336924124600ad83ea0c1012c428f039c895d14900a305210c2e00ea2f2014591fe23f45364a9695380cb851d8a419489146838906680ceb0b801714a4c87d60cb02750182142800f4002037e955d0fc021e470a15600d121954030095504b8553c9c98e081bac072462a12962ad04f48143955f2ab65554aa70286⟩,
⟨647,0x1bd712503e40c2030,52,0x17361f0cab80a3c0d201d1cab18bea05164f481438a341c4833404ea030428ec50a003d08791c281f80a4c87d602c21bf4aae95601bac072400415622abe556caaa954e0d12197032c0ceb0b801714143065500c0255412e154f2726382094b0c54⟩,
⟨117,0x24a07c83240c2030,59,0x1a34a12096a28e451c43e68a48148428f06168a3400ea38909818cd010f23850a4c94d92a5a54e03eb0161001055a8ab106890cb8196067585c00b8a1954030095504b8553c9c98e0817d430283a393d22abe556caaa86fd2a9c0a18aae95601bac315094b01c90fc055b0aba0287⟩,
⟨96,0x12503e40c2030,79,0x4ec487e924a1ac4487c78a94d0186a2b8ca5b017002f42b3457f8ec00f6601707a1147228821a28a1214262844278816c01e30608275003a87472ae04f48605156317d455b0aba028719d635a084285c00cb019542e2868900c055a8ab1155f2ab61bf4aaa954e050c0970aae95601bac0724a96951629b21f58aa793931c1001e8004087a10f225548ff11fa1c28315094b07e0⟩,
⟨117,0xd900928190061,9,0x1ca1a1c557c77c956212aa4a580040c54⟩,
⟨368,0x12504a01f00c804c01a0060029,9,0x17d02f0255494b000810f247e870a0c54⟩,
⟨457,0x34d824a0e004001600a9050027412208e,14,0x75011641c30480869690961e4047f86678d2b252c47e870a0c54⟩,
⟨604,0x1bd7d646a6f3f824a0c802c014009d0488238110071,9,0x77503463a8051a0e181c5025540040c54⟩,
⟨646,0xdebeb23537a6c12503b817c0ba05802a414009d04882380e203a,14,0x69f9164298a3b20a4d949904b8555845d0dce23f438506678c54⟩,
⟨647,0xd63e9b04941910b004781f00be05902c013008804001840a0028,28,0xc7212702ee05d00a8c17080dc04c61b803e94a6706ee293225540040e0810f247f894b06801b9c1bfc8fd0e1418a813ecaa71555⟩,
⟨646,0xd3609281900be050027412208e03401840a0030,46,0x3c787c30f1628d012e0e28050e47b88ce828623f455949f1941728ce557c0e5000817a01ecca3b15590dea333c37f8170285017d0340155516fe50d4aba13e21c104a5843d08791c2831504b80be800ea1f800300955⟩,
⟨604,0x69b04940c8050027412208e03401840a0030,28,0x4b84638696919a13124808143129623f43850ab293e3039400204aa86f5199e1bfc0b814282ae84f885bf8be800ea1f800300c54⟩,
⟨646,0x1ac8d4de74049411e048823c0c2019,10,0x2ec0a670b8414c06778ceb12aa21e470a0c54⟩,
⟨321,0x1a6c125032014009103401840a0030,32,0xa0205042d885070b50167812e028609f61a00aa715551c104a58ab293e312e0504ca0b94672ae84f88aaf81ca16fe2fa003a87e000c0002062a0955⟩,
⟨604,0x4940c805482801380910368184060018,41,0xc2e255c1e14672076b146817d82f68ceb02a016a026704cc0cb04a588fd087a10f23850aa795522aba5580ab293e312e0504ca1a957427c407280040c5412aa553827d8b7f17d001d43f00060⟩,
⟨647,0x3643a9bce889281f00a9050024411c08003680f0060020,26,0x9570ce4185c28d03c281a30ed617d82f69296001047e843d08791c2831504aa955d2ac055949f18be80fc050d4aba13e2⟩,
⟨647,0x3643a9bce889281f00a9050024411c08003781b4060020,27,0x28d06720a46255c2e6061b07a00f4217a861708e411ca0a1c4aa929623f4385062a155d2ac055949f18be80fc050d4aba13e2⟩,
⟨368,0x24a064028012208e03401840a0030,58,0x3c60ec80f1e1dd0a6c87c303463a803450a341c3042146720d2d0b8019e82e282871c105568aa9155f03942f403d98dce23f438506678f35252c097037e954e09f655740b8142816fe04f44ea01412ac055949f1800818a850183e694762ae84f884b80be800ea1f800300955⟩,
⟨321,0x125032014009103401840a0030,33,0x79e0b90299c2e00cef19d605c0aa704fb027a27500a087b32aa45574ab0156527c625c0a03143528ec55d09f101ca16fe2fa003a87e000c0002062a0955⟩,
⟨321,0x9281900a004881840a0030,53,0xaef0a8c18e431a8a40146838a0a5a02860242530c27d8ca01cbc333c6e706802a9c1bd437f955513a828103a50bc80282382043c91fe23f4385094b15602aca25c0a03141728ce55d09f113d21812557c0e50b7f17d001d43f0000818a825549f18060⟩,
⟨321,0x4940c805002440c2030,63,0x12602b505d0150215182e101b8098c37007d28f9521a21baca6294af299c1bb8a4d949a293226247150ce41a56333c6e706f50c2013ec0c506802a9c555467789d414ce28d04f10a6c14782a4c0a0887923fc47e870a12962ac055949f194172ae84f88aaf81ca16fe2fa003a87e000c0002062a0955⟩,
⟨321,0x24a06402440c2030,31,0x275009e9555099c0ed878b8f1b0d12050422c1296001021e470a0c542aa45574ab0156527c62dfc4b80be80fc02554a0314352ae84f8803a8060⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨192,0x19d112503200c2030,40,0xec402200600335079c13e809e89e213a82f14aaa800827f25018a3b05f40caa05045bf954f2aa45574ab0156527c650d4aba13e21c104a5843d08791c2831504b80be800ea1f800300955⟩,
⟨157,0x37af9d0125028413009004001c8074030,11,0x27405d8596076c002043c8e1418a8501827d954e⟩,
⟨157,0x12503200c2030,79,0x54e495114b5255c0e009d90c3617982e7c44307d40f64419c1c60a340ec6011813709d4012811303be8a9f098a0b7809e80f9079c35a0842809d038207181800964020613ecaa681bc1148553806005f40caa0504ab80c0927c2557c0e5148928ec50d4a0313f912e02dfcaba0be827c401d4704129600f400208fd087a10f2385062a09550fc0553caa9155d2ac055949f18060⟩,
⟨192,0x6b1f4d99d012502400c2030,72,0x142436fc8941124186c2f305cf88860fa81ec81c600bf1b9244fc6e7078907ca38208ff11fa252c0274a3b1489038250d42629059060001e80de0ae3012811301e7026e01f225c002302de020613ec0e3154d0caa553caa9155d2ac055949fc8008153e229043d08791c2831504b2154e16fe2fa03f00955280c55d09f10ef92ae04f849f18060⟩,
⟨321,0x1b4ed4de688494090030816c06002f,63,0x2bc489193b2143e30d85e60b9f25bc22183ea07b21790299c1c602e9017e47e804e94762912080894b04c501280d94129844c079c419c51a00462a9a09b816f010310f421e40e314061c2803e427d8970060019545bf89552a9e5548aae95602aca4f8c9fc957427c42fa077c87e000c001e80040c54⟩,
⟨192,0x358f9d012502400c2030,82,0x7168ec020560c4488191051b864ab861b08f0041e4fb889f8cd61b9c0c4c36481412ab60300ab80a9f27c2002c8ff009d291217d00c508a412c808082f090851c104a586b411fa098a130482c830000f406f03be81c1286a09b816f010310f421e40e314061c2803e427d8970072802509fc957427c411301e7154d2a9c002062a065516fe2fa077c87e012aa553caa9155d2ac055949f18060⟩,
⟨192,0x19d012502400c2030,56,0x4522f2053482e9017e33586e7078907ca556c51b155f01800e50023009408982b8c16f03ce1ad007040e3010309f655340de154e001600208fd087a10f2385062a009d12e04fe4a03143528ec55d09f1065516fe2fa077c87e012aa553caa9155d2ac055949f18060⟩,
⟨321,0x334424a048018406002f,31,0x2a7c0a0896402ba002043d08791c283150a03157427c419545bf8be81df21f804aa954f2aa45574ab0156527c655c09f000602abe556caaa80c0⟩,
⟨349,0x1a6ece889281a80cf064827c11c028,31,0x4d3481b0fa519d03af486887011304396c72f14d1296e530c1130c831ad042144aa8e08001600208ff12961b9c47e870a0cd6227c1bf47058c54⟩,
⟨368,0x92813c090030816806002f,32,0xa8c057027d03ce0170170000408791c2831509fc94062ae84f8832a8b7f17d03be43f009552a9e5548aae95602aca4f8c030155f2ab655540600141⟩,
⟨604,0x125033c12008e030816806002f,58,0x2660ec002421c044c10a9f1cbc52dc56194c3044c05746418d68210a05c0704129600165018aaf955b2aaa37388fd0cd6227c1bf40b60008285003002d405f60f2c19545bf954f2aa45574ab0156527c650d4aba13e210f421e470a097017d03be43f0006012aa382c04e8c54⟩,
⟨647,0x69bb3a224a07e83c019e0c905e027c11c028,34,0x8ba127a207c40fc75e8701220647984c10cad1cbc52dc9ac15382a36530c113015d190635a084289551c104a5800580081b9c47e870a0cd6227c1bf47058c54⟩,
⟨604,0x92812006102700c005e00f,70,0x81211031bf229645498c360b1a18e42eb04980938127457184c002b80f382ee00b80b800a1c57f825c14ce47f88fd009d27f25018a0b94672912556caaa87a20eda1ddc2fa14351c1025c094b06fd02d80020a141574018017f43cb065516fe2fa03f0154f2aa45574ab0156527c621e843c8e1418a825549f10ef900c005041ca038c⟩,
⟨604,0x49409003080c005e00f,69,0xec32578531061b11322248449437093b211de2ed06b4108517982e7c5cc05c0074c1f503e707b207100dfc536025c07180e50704129623f42828a3b14892ae04f649f005fd227c1bf40b600082850027406005a80bec1e5832a8b7f2a9e5548aae95602aca4f8ca1a957427c421e843c8e1418a825c05f40ef90fc001804aa8141⟩,
⟨651,0x494090030813c06002f,20,0xd6e2e601ba07b20f3c29b05f407e028ec55d09f10ef900c003003cb095510f2385062a025c⟩,
⟨647,0x34dd9d112503f41e00cf06482f013e028,3,0xa1c6790c54⟩,
⟨321,0x24a048018406002f,48,0x9800f381b400b802e017001438a67051609700a085fd0eda1e580b60777001002749fc9417285017d032a8b7f2a9e5548aae95602aca4f8ca1a957427c4382094b087a10f2385062a097017d03be43f0006012aa556caaa80c0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨349,0xd3767444940cf066832413e028,16,0x1cd84ae4a7392de02ba320c6790e0b1ad037388fd0e1419ac315089f06fd⟩,
⟨368,0x24a07302400c2030,64,0x276430b885f8785179853103e590cb0dc22ebc9d10a0a28ec55c09f0155f227c1bf45360a6702ba17000e088e4280c172051a01a30ec417d0704129602d01af42f50141286a19544b811fa16fe0020a14157427c4553caa9087a10f2385062a0955013a5574ab0156527c6556caaa80c017d03be43f00060⟩,
⟨192,0x12502400c2030,60,0x8e82e9404587cd06801e0c5cf93ab02e029b0533815d0b8028d00b401c10346058841706bd11c81d882f505c8028255c0aad93e02aaa03002fa065528ec50d4a14140612e02dfcaba0be827c43be40040e08252c47e843d08791c2831504aa87e02a9e5548aae95602aca4f8c030009d⟩,
⟨321,0x6d3b6439d112503e01dc0e70668324152091,23,0x4ae47e60e6c26be43b8a8314ec1cce43886e3913e1e6a3820687129619a03d409dc0dd223f438507068c54⟩,
⟨321,0x6d3b6439d1125039c19a07103281840a0030,34,0x23c0762174e1e0c03307cd02d80abc5df86fd028221e843c8e140fc05574ab0156527c602740600970285030380b3000818a82f403d9095528ec55d09f10060⟩,
⟨368,0xdd5e6884940e706682a014008e03881b40ca06102800c0050020,52,0xa9c11647ca0d6b098c385462f90671d42299c3d5079e0f2c49f436487ca0f062ee8ab4155d2ac055949f1806019a03d406e911fa1c1a0274a0307b228ec17d0a1a95741c1021e843c8e1412e0255407c84fb1a1c030094b000818a8557caad86ff⟩,
⟨604,0x3757a9bcd109281d00e7066828011c071037818406002f,28,0x293c43987120a67186c1ea83cf07a10f2c21e843c956527c60180687129619a003006e911fa1c28383462a009d12e02554a1a9574⟩,
⟨140,0x6eaf3a024a073833415007103281840a0030,40,0x1180d003be86c904b82e945e407cd02e00a18aad86ff23f45574ab0156527c60180a0b87b228ec06280040efd09f655382fa06801a1c0300a1a95741c104a5843d08791c2831504b80955⟩,
⟨140,0x369db21125039c1c80cd03881840a0030,30,0x57181b71cce33ac6e38ce51e6a023077e8141173e255400408791a1c4a586680f5001804ee06e911fa1c28383462a009d280c55d09f10060⟩,
⟨321,0x6f5f6fa24a07903400c2030,27,0x176053485c20a6033bc6758ce50c20556c27d955f1dfa1a00aa713e127c0255443c8e1427c6018004e8d0e0180315094b1417⟩,
⟨368,0xce8092823c118048823c0c2051,13,0xa81036e14c06758955001021e470a04fb2a9c343862a1296⟩,
⟨604,0x1b21ce8092819a09e03881840a2030,39,0x52bc745949a0b1a419c7120ea10a0023a83d505fd150217302e801b70b84002043d08791c28334004e897012aa50d43400efd09f655386870c54252c05c0a0b94062ae84f8803000c0⟩,
⟨368,0x1b21ce809281ce0cd03881840a2030,43,0x16a02f6859e2112317c6308d68210a0970533955b0dfe33940b80efd03141a00aa709550010382043c87e02aca4f8c687129619a03d4006013b81ba447e870a0e0d18a80274a0314172ae84f880300a6c⟩,
⟨604,0x6c873a224a073833c19a0a00388184060024,47,0x317c6b404cc0b8016902e406bd09f605b03458131177e1bf4672800810f421e43f0154f2aa45574ab0156527c6343894b0cd01ba447e870a0e0d12e02554a141435181c55c00a0957427c401809dc0f50013a33bc0600c54⟩,
⟨140,0xd9089281ce0e406681c40c2030,54,0x1d3045a0a102b8c52c86fd0262133807f0f171e362608344825c14ce557caad955502e029b00b3008c173e3038ab80141286a50a0a03157427c4002043d087923fc47e870a154f2aa45574ab0156527c6018022c0d0e18a84a587a8009d01804ee04b80955⟩,
⟨305,0x1b201250284122061,17,0x5020b840ea478d895510f2385022c04fb2a9c5554aad955f2ac4343862a1296⟩,
⟨321,0xd9009281ce0d00648278122061,27,0x399c37586f50dfe2b8c03c01b700f4002043c91fa1c2833409dc0e0d21ba14e827d954e2aaa343862a129612aa556caaf9562⟩,
⟨140,0x9281ce0e406681c40c2030,42,0x3d514311c4809b416b011702c2526437a8c5d044433ac6b40141026203e427d86802a9c5554aad955f2ac402304b8000b00f4002043d087912aa343894b0cd01ea003006e911fa1c28383462a009d⟩,
⟨140,0x4940e707203340c2030,24,0xd001840aaa8ce52ab633acaaf9574028204c4ab113e417d02fc804613b80fc001806870c54252c3d4004e80c0⟩,
⟨321,0x92819a0c9054828013e091,17,0xfa82932339471c8ceb1ad0421470411fe19a03d406e711fa1c28315079a9296⟩,
⟨140,0x24a07203340c2030,31,0x14bc67285d0111817080a0861009f63bf4a0b86802a9c55d0aaa93e42ab655b4aaf93a8274402304aa88791c2801806870c54252c3d4004e80c0⟩,
⟨368,0x1a6c12503941a00c90620278130061,15,0x53b0705112522701bfc57180780370255403d000810f247e870a0c54⟩,
⟨368,0x33a024a06682780c2030,47,0x221c61b0546255c06dc51587aa291250d4a030b9b264249f44b815742ae017f45f413e227c25588aaf955b02e017402e1000810f421e470a09550fc04f8c0300a511ea02eac95d008c013a1a0027d954e1a1c030062a1296⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨604,0xd90e740494100066818407c030,27,0x28ac990927d0f5417f443d08791c2829447a812ba01180274aa706801a1c030062a129612e02fa03f00955286a55d09f10060⟩,
⟨604,0x6b1f3a024a06681840b2030,67,0x28ac2cf0c2e17980cbc192833c067201a803086c904c81e5826088e404b82bc461b08870a8c150caae95602aca29447a812ba01f217840a08f1b02e00274604818a173655c09f093e317560230a0994890be825c05f407e0286a382043d095502425018aba13e22ac4018034004fb2a9c34380601296001021e470a0c54⟩,
⟨604,0x358f9d012503340c2030,43,0x53c8511149a20ce389075093210f5417f4260845904b850d4a0309702ae82fa09f1156210f421e470a09550fc001806680a511ea04ae8046009d0d0003e427d954e1a1c00206758c541e3605c00601296⟩,
⟨368,0x19d012503340c2030,47,0x404c8034f286c25c0a118bf202fa4f905e2157405ac045c29301610c201bfc29d155b2abe09700a08f1b02e003e427d86802a9c01e800411fa10f421e470a09550fc00180505009d08b034380600c54252c29445d5808c⟩,
⟨604,0x4940cd03080c0040019,44,0x15c611b065d85fb1c7253b08860e60224a44f879a86fd023003e4004087a10f225548ff11fa1c285548aae95602aca4f8c687129619a031507a8009d01804ec004614062ae84f88ab1155f2ab655540b80060⟩,
⟨647,0x334624a066818407e030,36,0xdfa05043468f1b02c417003b585d012aa4a5800408791c283150aa9155d2ac055949f1809d01802f545dc0b98175602303f014282ae84f88ab1155f2ab655540b80060⟩,
⟨604,0x24a0668184060020,43,0x44f889186fd26424ec80b605fb0bd40a1c27d825c001047e843d08791c285574ab0156527c6027468700c018a84a584b80bd517702e605d5808c0fc02554a1414352ae84f88ab1155f2ab655540b80060⟩,
⟨140,0x12503340c2030,39,0x1a400b086fd0282170027d851d0b8a1a2412e14282ae84f88ab10bd52abe2ee0aad8b982aaa05c05d5808c12aa002043c8e140fc05548aae95602aca4f8c030009d1a1c030062a1296⟩,
⟨321,0xce889281f00a8040014009a030,27,0x2e6034687c302c22efc37e800810f2385062a155d2ac055949f18bd5181c55c09f007e0285051d8aba13e22ac4557caad9555⟩,
⟨368,0x33a224a033018409e030,40,0x243a30d88770a7417a01ec87068b98175e51d8aba13e22ac4438889f0f3501804a586e711fa1c2831500a08a3c12e02f54607157027c0557c3f009551468556caaa808c2aca4f8c030009d⟩,
⟨368,0x19d112502740c2030,54,0x6e192ae186c30b84780a4817681f2c0b807c014ce34e078b90611c1051d8a44876b034655d09f11562001021e4aae9560227c39808fd0e1427b2334062a0f35028228f04b80bd5181c55c09f0155f0fc0255451a155b2aaa0230ab293e300c0030094b009d⟩,
⟨321,0xce889280c2030,54,0x533862a1a9c1518571863514800484266065802e053b0871113e1e6a37380a0815028ce504ca031574147825c09f10bd52ac4303851a155f2ae0556c9f0155512aa0020704087923f438503f0154f2aa45574ab0156527c6018004e8d0e0180315094b008c⟩,
⟨368,0x1a9bce809281f00cc06482440e2061,44,0x1da24c18a7d14ee1ea2382ca5b94b514ce2bbc3150aff162a151831c863514800a180908efd28ce505ca03157427c428f0ab10a342abe55200040e0810f23850ab293e30d0013ecaa70d0e18a84a584b80955⟩,
⟨604,0xd36092819e0c905802a4140091,18,0x4460fba19ca08887a88cef1c162554005800810f2343894b0cd01b9c47e870a0c54⟩,
⟨647,0x6eac494071030814009c030,49,0x12ae0b2030d82ee0aee0a8c443431c8635185c4f480a80a4002ac29a45090e0823fc47e8ab293e312e0048429d04fb2a9c21e4a09946704b81bd40c509550010385030806801dfa55d06870c54252c556c0b8014101180180060009d⟩,
⟨651,0x6b1c2c00f807002000c20500278134040019,4,0xa8c18a09f1862a⟩,
⟨342,0xdd58928380071030814009a030,53,0x6de176823f04780c36255c0724297828b0f641e783cb059e0ec630b83d681500346055850504fb2a9c504ca0b946728ec522477e86100be850d44b80e0810f421e43400d0e252c1bd40c5157412aa002070a0c542ab605c00a0808c013a01800600287⟩,
⟨457,0x1babd9089281fc07203881840a0030,29,0x6de17681ec84780a7411c81f2061b05ed10f21f800300a0a013a1a0068700c0252c25c0a3b1489031455d04aa81410010385062a0287⟩,
⟨457,0xdd5ec8758e24a03881840a0030,43,0x18e45380aec185c2b109570dc3039244fcab80c0927c238209f18970024214e827d954e10f2519c37a818a12aa002069586102ab605c0046009d00c01a008fd0e141dfa55d06870c54252c05040600287⟩,
⟨342,0x6eac494071030814009a030,35,0x531472f14db179005583d68cd028ec17d0a1a89701c1021e843c86f5031425540040dce0c2055d0aad817001180274030068002823438060129623f4385062a0287⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨342,0x375624a03881840a0030,5,0x1c92ac428d80ab008c⟩,
⟨394,0x49417007f82a40e2069030814009e030,48,0xf961b7c4af0a4828d051f8616946328c4519c31512ae15cc370c70407e027ce28284b80a361594048429d155b02e0255434004fb2a9c0504687000810f202303ab0f351a564a588fd0e1418a804c49f100600180450004e8156⟩,
⟨457,0x9282e016107f01c40d2061028013c060028,21,0x6de17681ec84780a741106521061a946128ce255443c8e1418a84f9c505009d181a4f880ab0060⟩,
⟨647,0x6c802c00e004001840ac0500278134040019,5,0xa3e0c6a2a802a4862a⟩,
⟨394,0x12505c0152071030814009e030,34,0xe4818a0f5a17d0a1a1466050e28d856513e202ac048429d155b02e0023004e8060001013ecaa709701c1021e843c8e1412aa1a000a08d0e0180315094b0756⟩,
⟨394,0x494071030814009e030,36,0x178806283d694730be850d0a331464050e382043d07e012e04f8851b0aca02ac048429d155b02e0027403009550d0013ecaa701411a1c030094b000810f2385062a008c⟩,
⟨342,0x24a03881840a0030,57,0x7a00f122e442390aaf097c29203e19427284a09903e687ce0bc405f416b052602c22f1037f8ce51ea233bc534818a146c04c49eb0c0d15944f880ab007a23f421e83f000f912e0048429d155b02e0023004e806012aa1a0027d954e028234380601296001021e470a0c54⟩,
⟨342,0x12501c40c2030,34,0x67286101dfa55d06778aca27a4284851b0a6c14782a4c0ab01210a74556c0b80955001021e470a156527c6018004e808c0d0013ecaa701411a1c030062a1296⟩,
⟨96,0x9280c2030,40,0x50e28e45348b8304b82f7069586f50dfe0484aad811828ce501851b155f2ae804c4ab113e417d02fc80ab04fb0d0055380a0808c1a1c030004e80600010382094b087923f4385062a07e0⟩,
⟨140,0x9280e0030,15,0x2cd418c0bed17d0255403d000810f238503f00b7c00c0382062a1296⟩,
⟨157,0x24a0640180040019,10,0x571851a0a7015404aa955f166e382062a1296⟩,
⟨192,0x34d824a07902a4132021,18,0x8650d780dba3224330064519a434384aa8e08252c47e870a0c542a9c55543ab0689⟩,
⟨192,0x24a0548140060021,36,0x59a0b5c57184fb0d1003003e687ce0cb801e8004154e2aaa556caaf8b3713fa25604aa87e00118510ca3b157427c42df0ab80bfa16382dd49f18e0818a82da094b0060⟩,
⟨192,0x12502a40a0030,48,0x294a08ac64489b10b3c0b081ca00870124025016a8335079c334868704fb013a0300005807a001047e870a154d2a9c5554aad955f166e25b84fe895812aa1f805ba808c16384f8c9fc94432ae84f885b40b7c00c0382062a1296⟩,
⟨192,0x928152030,40,0x2a063f2ca4d83b91c5033bc79a8ccf1a1c29a41db03ce146c277c22109dd018055d04ac096e27c44f8c5b4095510f247e870a07e016f85534aa715552ab6557c59b80601c10315094b008c⟩,
⟨78,0x928130030,32,0xe1e2dd44ac01290c9e01380aa0ae305ac14e829c04fb00f421e843c8e142a9c555404606ff03900300aad955f166e1f8003009551c104a580040c54⟩,
⟨321,0x1b4ed90ebd02900f906c82640e20680248044010005,8,0x39e2a9002b00e1201a403c5718442⟩,
⟨342,0x1250124060021,66,0x9310fef0fa64258a658d8c2a7a54dc5e601ab294a42147e990610f9a1f387e904010cc2198032e068923fc47e8ab5044216385088a39142402822dccaba142816ea5104a13030b10f238505bd07100e580b5003d06ff079c3438aa6954e2aaa01380e400c02ab6557c59b87e012aa02305be00601c104a580040c54⟩,
⟨140,0x928092030,53,0x8a20ce13342cf0c2d146c021c4bc060e04a60fc80ab014116e64fdca209574284c50a05ba8b7a08841cb0185871010f23850ab50b7c2a9802300e407e012aa154016a03ce1a1c0138aa6954e2aaa01e800406ff0180556caaf8b3700c0382062a1296⟩,
⟨78,0x494030,18,0x6ea895813700230687004e03900300aad955f166e01803f009550010382062a1296⟩,
⟨96,0x6c884940f905402640c0048,16,0x7a43f9097d843b2aaa2758aad92a92abe256059b89551c10315094b004e⟩,
⟨140,0xd3602a0120031,5,0x154d079c553821d9555⟩,
⟨192,0xd646a6c4940f907903c41920990390184076010,72,0x11de30d42628a671f4c08448cb0dd017184fb4a0a148422c65034a098e9802a03a7451a0e1217565498a75139a2928534ca98152e2a5a157491192411ac217001cd0f9c1f2c3f647ea09841ab03f9097d92a9001600208ff08230c9820043fa0806009c25542a80d6623f4385077d154f27263820aae95600f324018aa7154d079c343862a1296⟩,
⟨321,0x6eaf591a9b12503e41e40f0064828413207003080ec048010,49,0x10bf264254b85f18a34185c49046b0815002883e547ce0f960b800e686ac0fd91fa826104c2800810f421e48ff064c0fe41fd002709550aa035988fd0e142a9e4e4c4180e08200c55341e7130417d2557c77c8d0e18a84a58a099574⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨192,0x9281f20f20540264090010,63,0x127c10a07ee0d6a173c4488160175e30d861713692a644ab4956098819983f807f20d9102825224a1693042ae82fa440180c002c21bf4aa7154d079c002c00411fa10f421e470a07f20fe8154077c87f910601f94aae89551c1001808030cd313a855806eb0c092abe556c0460d0e009c375494b0c54⟩,
⟨321,0x1babda76b235379d012503e41920bc05002640c203b,36,0x1ae22c5453385c2118223bc5d785d2182230d86171369100854c895692ac131233307f00fe41b2247e870a08010fe801384aa900619a64c1077c8d0e18a84a58a449574⟩,
⟨321,0x12503e41e00c905402640c2011,30,0x7d00f0099a3f647ea01412826115caba0be91006002032605500fca1fe4aaf955b01183438aa706fd08242554027155d2ac0375862a1296⟩,
⟨96,0x4940f907902a0132048,78,0x8ce121f186a45782e78e98185a3a7493c8e1218442eb4a751539273454f82a994842ae85250a98152e2a5a50342ae83ea244649046b080f00b843e707cb0496099a3f647ea0984130635607f212fb25520504aa706fd08240300803155f13a8556c046006010601f94aae95601baa3758004087923fc193040087f4100c013870409550aa035988fd0e141df4343862a1296⟩,
⟨192,0x24a07c82a4132048,27,0x207caaa889213a850d4a0995602ae82088ab28bec17da40185bf912f16d044c443c91fa1c28200402709551df2343862a1296⟩,
⟨96,0x12503e4132048,38,0x7d40dd3130854b47350fe41ff64bec43f102019a61f945bf89c82abe2750aae89c413704f3c9be955b2ac001800460dd601802554704087923fc013868712961acc47e870a0c54⟩,
⟨192,0x1bd7d9167444940a804f0270120018,40,0x153e057c2a904630aba170023380fa2a9a0e681e7016107fa1bf4004087a10f2385032608010fe41fd0a0994172a9e554841807e512aa5574ab01565166e557caad808c009c382062a1296⟩,
⟨321,0x37afb2212502a0142099,21,0x3ea099a17081e9154e01803f647ea08791c281930400804e12aa15406870c54252c5574ab01565⟩,
⟨324,0x49423005402640b6048,31,0x32f84e4864215fe193040094672ae84f8866992fd17d01fe44aa955d1df22750ab01565166e38209e9155f2ab602306870c54252c01389f18060⟩,
⟨342,0xdebe74049419c05e028013c09d04a01840ae011,20,0x161c3db0319858d070215481b78e0810f2385062a064c10021fd00270955252c505ca3385c2⟩,
⟨381,0x1a9bcd109283380f8078832414009d04d02640b401f,36,0x1b1a4b880a98ae30c7218d42238b0e14683db07b591fa1c281930400804e12aa5594a33957425fa30249f1820227c43be40040b372abe38201e7154d1a1c315094b0f8e⟩,
⟨394,0xd646a6c49416007883a01920a004c81700a001f,18,0x6c692e214ce176057186390c6a47e870a064c100201384aa8b372abe382062a1296⟩,
⟨427,0x6b235361cc07883941b80ca06481840a2011,3,0x28cc2238a93⟩,
⟨324,0x33a024a0540278132048,69,0xa330c80290056e818a0c6006ac8229049206605f45cf81b3153e05580a214a729e652c0a550d701f1c0fa42cf03ea0b8447e843d08791c28208c32608010fe42018a3388300fca334c97e8be80ff22554aae89d42ac05594ab813e1028255d09f1820227c4018077c8008166e557caad808c009c38201e7154d2a9c343862a1296⟩,
⟨342,0x6eaf34424a11203c41b80be05002640c203b,28,0xb1a3db02aa8f8e119608006170c3625544aac84b14db296047f88fd0e1410461fd002709552ae820c070402021a1c002062a1296⟩,
⟨381,0x1babd4de9bb34424a11283c81e20e806482f8140099,35,0x46b4a6f12e01c8842589550200015c32241f494a423fc208c32608010fe4201802709551acc47e870a14132ae8334c1010008166e557c70403ce2a9a343862a1296⟩,
⟨324,0x19d012502a0132048,60,0x162a3e8447a858d173615544b488cb185c30d895512ab161c42580ab14db296c05f484281440404553800411fe104620043fa0d6623f43850a41948910601f9497e8be80ff22554aae89d42ac0559459b8e0827a455c09f0955f2ab6023002701412ae84f8877c8d0e18a84a589f18060⟩,
⟨342,0x9282020bc05402640b8048,51,0x128810a05cf11221ad43f70b9802c025a44658c2e186c4aa8955800b23f421e843c8e140fe41540a169483291220c03f28be80ff2255459b955f2ab602300270e08028255d09f10ef91a1c4a580b086fd02885574ab0156527c601800040c54⟩,
⟨381,0x9283800bc05402640b8048,49,0xd541fbe2a4c7c7063915c60300589880e210a42580ab11fe23f43850411855028ce554897e8be80ff2275059b8e0827a4557caad808c028255341e703fd02885574ab0156527c655d09f100601df22004326004e12aa343862a1296⟩,
⟨381,0x4941c005402640b8048,31,0x36f472200c0130e2620830817d12aa47f841185501acc47e870a155d19a62750046004e2ac055940a0957427c43be46870c54252c4f8c0300144⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨394,0x24a06e82a0132048,37,0xfa1210a0300644937b20925290a5a0d8f29b653640be8b0e1c1015406b311fa1c28334c4ea15602aca4f48aaf955b011801380a0957427c43be46870c54252c4f8c0300144⟩,
⟨342,0x24a05402640b8048,57,0x11ad1468055832001501f302b8c1cd0e3f1c8c3224a5214de29b653640be800823fc208c40305501acc47e870a141328ce553caa90cd325fa2fa03fc89d4166e38209e9155f2ab602300a083fd02885574ab0156527c655d09f100601df2343862a08010c9801384aa9296⟩,
⟨381,0x3757b22ce889283300f106482a013205d,45,0x11aa29bc391084b12aa185c05482d990851f300e680600e3f191200208ff0823100c15406b311fa1c28504caa7955219a62cdc70413d22abe556c0460d0e18a805041fe955d2ac05594aba08010c9801384aa9296⟩,
⟨456,0x1babd91674449421d0e003c41500a004e02400ba018,28,0x185c4aa82d98dbd073403008ff11fa1c28208caa79552166e557caad808c1c1031501fe955d2ac05594aba08010c9801384aa9296⟩,
⟨324,0x12502a0132048,69,0x8cb185c30d895512ab1b7a17002a905550b1a3db07c7106103905374a5794a6294652880be8a9f02be20980ab018a2a9a0f380b083fd0dfa05100a08b372abe2fa041809d42ab61fe43f2808c0010382043d087923fc47e870a08230c9820043f907f4009c25542a814172ae84f8877c8d0e18a84a58aa9155d2ac055949f18060⟩,
⟨342,0x9281f00a905002640c205d,61,0x47808562ea40b3039a173055382d98bb9040030b89ad12aa211e2fa05bf800810f421e42a8157427c43be4687154f2aa45574ab015652a5232246690d76092c44ec96d8f911aa654186bf0e0826be1fd44aa8d751b1035e07d411fe101c2b8494b13e31acc37386be11fa1c283150411804e⟩,
⟨381,0x24a05002640c0048,60,0x85820b41e700f62a9a2e7caa713ab2aaa30b89ad155b17a44aa88478bf82abe2c704ac0b37001021e843c87f22ae84f8877c8d0e2a5235d824b113b25b63e446a995061afc38209af87f512aa35d46c40d781f5047f84070ae1252c4f8c0300d661b9c35f08fd0e1418a80510411804e⟩,
⟨381,0x1250280132048,61,0x8dc17522f305cc154e23982ee41000c2e26b44aa8847863c17d005585bf817d22764b6c7c88d7626be54a0a830c891aa636207d41529101c1fd46bf0d781af835d457080081c1047f8411864c10021fc802709551acc4f8ca3394832ae84f880300ef91a1c4a586e711fa1c2833480a20c54⟩,
⟨394,0x37afa9b12508c02000f807883301920a902e014007601f,24,0x25c437b40a9882815c618e431a80081046193040087f4009c2554a338b3727a43024aaf93e31060382062a1296⟩,
⟨96,0x928132048,65,0xa6707b246e425a93a61480290c0c504470b80165c1cd059e02a054f451a10e2193e36b88aa93d220424f8459b955f13a8556c4490fd91fa8260c4c2817d19a437380a2154f2aa45574a1a941728265580aba156527c44f8c0300ef91a1c1540004087923fc47e870a082310021fd0403004e1c1031504aa9296⟩,
⟨324,0x1babcd189281e20a905081840ba048,66,0x1b705c00708190082c8e3e14ce37b42660e0d23722b4009093a61480290c0a90a34235454f4a7614c321c4327cab10df322743358aaf93d913a8556c9f015552a9c002043c91fe1046193040087f4100c01387040060130a260c4aa8dce23f4385062a13e322624a58aa795522aba55809e614062826505ca339574⟩,
⟨381,0x6c8b591a9b06601840ba056,3,0x290051a155f⟩,
⟨456,0x1bd7d3769b334424a0548284130061,7,0x3bb02cf0efd0b5655544aa9296⟩,
⟨324,0xdd589281e20a905081840ba048,37,0x11ad21c444e89e914c325c037cc0be955f13a8556c0e4012109f60510a031574001021e4411864c100c01387040060130a25546e711fa1c2831509f19131252c5574ab013cc⟩,
⟨305,0xd900928142061,2,0x988ef9⟩,
⟨457,0x6c8b58f9a212503f014209803081740b4010,8,0x185a16cc28383a909f64a58ab50131⟩,
⟨532,0x369db2212508c044221d0db03e41e40e8054828413009103881840ba05a,54,0x1cd04590b665004616847008f020c03f2154e039205982630b9f1f4a4ec460811f322b803f877f8efe1e2e002043d087923fc19303f90dce2ad404c46ed91fa1c28208c571154f2726382062a155d2ac05594219804e2abe556c3d809851308255494b1532⟩,
⟨604,0x6f5b58e24a118058023c10e07c8324152071030817403e019,21,0x20e14d80da431b85dd095a3820005800810f2385062a064c10021fd0571129608661e480270955⟩,
⟨604,0x1bd6d63e5dc4940f907403241520a104c01c40c205d,39,0x30b47e105b30b6c164412e146327da5050a01140008b819303fa098513062554ab5013119ac530ca620dc62a644388411804e1b9c47e870a154d01f213e8aa793931c104a580040c54⟩,
⟨532,0x6ea84940a905081840ba048,53,0x3a608b4141ca03025c01f213e81e702142ae02bfca6214c32ac64bc473090e21b8c3358aaf843313a8556c5f6154f2ac01ec08978ae222624e4cab290b1139e4f88ab600081c1021e843c88230c98013803009851308255494b0dce23f4385062a0131⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨604,0x12503e41520a10308174090019,38,0x7e294c31b8c44f44ea0a342ac0556c17a05ad05ea55541d302f208b4028407c807a001021e843c88230c980138030098512aa37388fd0e14280c55d010a13931c1031505711296⟩,
⟨647,0x6eaf4da24a08003e41d00a9030817409001d,21,0xfc5298637184ea0c2e2ac005482d985b412aa0020411804e00c037388fd0e1418a8504caba155b⟩,
⟨652,0xdd5ec8b53624a0fe07e035210007e83e41d00db05482600c205d,22,0x4790c21182205f461b12a424183f1490511fa1c28315040087f4009c255494b0b0e291255d0ab294c3⟩,
⟨647,0x1ac712503e41d00a905081840ba048,60,0x7020da431b84b50bb42a7c55d8c2e051854f4a99082610604bc48710dc609a82750aae956027a455945f684330b800f3882c8f1709980a1c43c88230c9820043fa004e130a25546e711fa1c280510a0b94672ae80850571112f09f4553c9c98e0818a84a58aad95552a9c13ec12e0060⟩,
⟨652,0x1a6d07c83a4152048,6,0x8ac13d42aca55804ea113d⟩,
⟨604,0x9281f20a905081840ba048,9,0x2872abe0a30aad95552a9c13ec12e0060⟩,
⟨647,0xd916b1c49411e05082600c205d02d00ec030010,21,0xa9f0aa416bc2ae84cc0b803c5c78d83ce09f413ec4aa929610f2385062a154f2aa45574ab01565⟩,
⟨324,0x4940a905081840ba048,39,0x11681d305460a0e03e4143955f104c20c0aad95520fc85554aae83b62ac010ccab28be827c60970a0b9406028855d010a01310010382043d08791c28315032607f4009c255494b0060⟩,
⟨532,0x24a0548284130060,16,0x2aaa0ed8aba155b08b04f88aaf8b3b166a2cdc5be0e08252c21e470a0c54⟩,
⟨456,0x34d824a07c02a4142098,11,0x55380e415552ae84f8809882142aba5580ab293e3⟩,
⟨604,0x33a024a07c02a4142098,21,0x10590b3c06f077e85ab2a9c255494b000810f2385062a14062ae84f8809882142aba5580ab293e3⟩,
⟨449,0x6c875379a212504001f00c90548260120061,33,0x6421bda2fa02a30ae303820718004064c10021fc84aa92962aca5018a1a94672ae84f889e910e2227e55c09f0955f27c6208c0270dce23f4385062a04fb⟩,
⟨449,0x66884940f806482a4142098,35,0x32ec7a80a3402a014201d48458038213ec004098512aa4a58ab294132ae84f8866b14ec21c444fcab813e12abe556c0e413e302620850411804e1b9c47e870a0c54⟩,
⟨695,0xd4d89282300f80740324152091030807c032014,32,0x1ea0371419b0aff1a9c01b8030854615c6099022d04ad0010382043d08790c98200494b09552aca4f48aaf93e329d84388411804e1b9c47e870a0c54⟩,
⟨695,0x12503e01920a9050826012205c,51,0x2fa08d507e41468118c0a804cc056e03f82e00f171e36002032607f2100c38204c28955252c5018a09957427c4553caa9155d2ac055949e910e21b9c530c731913f2ae04f84aaf955b03904f8c8fd0e1402620850411804e19ac315012e01c1⟩,
⟨394,0x12503e01920a905082600b8018,51,0x62822385c0146841648d504cc17d002ac21983ce09a813e8004064c0fe42018704098512aa4a58a09957427c4553caa9155d2ac055949e910e21b9c530c731913f2ae04f84aaf955b03904f8c8fd0e1402620850411804e19ac31500e082b7⟩,
⟨696,0x6b1f34624a0b004601f00e806482a413c09804801840b8019,29,0xa930c7237142ee0aff0a8c2b8c2e0011d0010382043d087910461930400804e252c25546e711fa1c283150aa9155d2ac055949e913e3⟩,
⟨717,0x1ac712503e0142061027813403c019,22,0x1458447074c05400040e0818a81930400804e252c2554a0994672ae84f8809895522aba5580ab293e3⟩,
⟨394,0x24a07c02a4142048,59,0x11a028383a60fc810cc5f411aa14680b345338c831ad0178415c00f903140adc0e0825c29864388731913f2ae04f489f08cd62abe2750aad81c82aa45574a339413280c5580aba156527c44f8c00408230c981fc8403004e1c1026144aa92961b9c47e870a0c540262051010a0060⟩,
⟨449,0x9281f20c9054828413e098,28,0x23e645706e008951f14416443c8983225e4450871113d29865310a630dc61cc2438c4c28955252c373866b0823009c47e870a0c54⟩,
⟨456,0x358e24a07c83241520a104e02600b8019,59,0x2e3046c8c0a17d851f8616957428025000a030459177213189cf8fa5276247cc8ae0eff1dd03f08704087a10f2193040087f213062610ab50131042844c457100f90010328c8ff14c329883984871898512aa4a5866b153221c444f4a5e94c71b8c37388fd0e1418a8208c02701c1⟩,
⟨456,0x1ac712503e41920a905082600b8019,57,0xb04184815f82ef021109800c501d303ce10141de43c904330c7618d45f6146328fc4fb4a0a157428045004a001406023a3c5c2db01c803824388871913d001601e8004087a10f2208c32608010fe801384c289551b9c47e870a156a026208509c98e0818a844c45711296⟩,
⟨529,0x69b44940c80548284090019,30,0x1d3045a05e65018aba156c2aca10ccab0013f13a801e843d08791c28193002709550288085003013931c1044c4571018a252c03e40040c54⟩,
⟨456,0x358e24a0548284090019,16,0x5e414e8aaa8211039003e44aa807a001031500a2021400c02b880c51296⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨529,0x4940c80548284090018,36,0x8c6133007f05c01e2e3c6c1e714130fc810ccaba0bed2ad85594ab009d413aa002032607f2009c25540a20214226213e8aa793930314382062a12962aaa553827d8060⟩,
⟨695,0x37ae24a118088443a1c00db06401f20f205482841300910440170030014,30,0x70d8cf506ca47cc196115c09983bfc78b91fe23f4385041189851308553c9c99413152618d4a3388010c9801384aa8ae21c10315094b0214⟩,
⟨695,0xdebea6c4940f907403241520a104c0170030014,53,0xbe32574439851a0e6c186c55947058bec17da11402238433079c0adc2ef0a930c7618d4a33864c100204c410a113115c413e8aa78ca323fc32aca6194c41b8c3984871898512aa33582e001c109f64e4c704129629d84388411804e1b9c47e870a0c54⟩,
⟨695,0x6a6c4940f907403241520a104c0170030014,58,0xb30471173e503c9d88c1008c620c08ae04cc0fc83bfc78b955d079c5580ab804332aca558c5f6156c2ae80adc004087a10f219303f90131042844c4aaf84fa2a9e55388710ca319ac47f8871898512aa530ca620dc61b9c47e870a0823009c17000e084fb2726382062a1296⟩,
⟨305,0x1a9b12502a4142048,52,0xc76519c2ed1574153e2fb05f68433079c3c5c07f00fd056e2bfc2e0134721c4070497690e32228084414615552a9c13e827d81c82abe0020411864c100201384c289551b9c47e870a013102880850030113115c444bcaa793930314382062a1296⟩,
⟨305,0x12502a4142048,17,0x10e30f602758aad8131031437388fd0e1418a8208c0270060130a26104aa9296⟩,
⟨324,0x1bd7d3609281500a1,7,0xed821d955510f2385062a004e⟩,
⟨394,0x24a11088743fc1de0e406d81e60e80530284090010,59,0x157426604981e2e17781e705c002b8046c0aa0ae3186c270483a8d6c19a213186e00fa8001021e88ff11fa0c981fd003009851308553caa9135626fa4d989e793d023e45018a0b94e0166e557caad81441c101bf43f383b62ae842c443c8e1412aa0138aae95601bae04c494b0c54⟩,
⟨394,0x9281f20f30648284090010,69,0x464099803f82e010751e2e3c6c1e704fa0236055057189c11ba633540c512fb17da1c603f386fd076c0020704087a10f219303fa004e00c0260c4c2154f2aa45574ab00dd7279c4f40a96950e2a745500910936626ac4df4a0314d32a645380a9714ea2a6048a44c2895523fc47e870a0c54252c4f48aaf955b028855d08588131⟩,
⟨324,0x4940f90798324142048,43,0x415461592a4186641640dd01bc07fa11600c50b372abe556c0a214062a745424aba122121624f409b3137d26ac0020704087923fc47e870a064c10020138030098513062554aae95601bae04c494b0c54⟩,
⟨394,0x1bd7d916b1f3a024a0508260022008,20,0xb3c02c482c8a9f0378229015f9413280c002043d08791c28255459b8e0818a84a5822c154e⟩,
⟨177,0xdd56c8b58e24a08c04001f20be054026003a011,53,0x6e20c724810a9f0af018445188233152d0aa65038a06936b0ac216c40588ae3153e071845202bf23f421e843c8e140c9820043fa0b37181255a8ab100702a9e554841807e51c1003e427d954e0dfa1048aae95601bae4a580040c54100625540270458⟩,
⟨177,0xdeb6c8b53624a08003e41920be0540270130011,38,0xa93153b23a04a8c99112e0161c30b405700ab03fc5038a0080b10b3c0020411864c0fe42cdc704156a2ac4557caa706fd2aba55806eb929618a8200c22c07062ae810484aa804e⟩,
⟨442,0x8c445210007903c41d00d006783241740b0,2,0xa9311ab⟩,
⟨449,0x1b22d646a6c49416006601740b001f,13,0x62c0bb428d00be864c100201384aa8b372abe382062a1296⟩,
⟨456,0x19d0125058023c09e03081600ae011,15,0x18dc1c085da06de382043c8e1418a8193040087f4009c255494b05c2⟩,
⟨529,0xdeb6ea42000f107403941a00bc05801840ba055,4,0x236230b455d8b0e⟩,
⟨177,0x1b22d4d89281f20c90540284130011,67,0x46c8997921f0bbe2c5431d8211173e06c854f81c80a8e1268a31941425c412b4a0114012800299c2e101bc07d0416405895702ac61c184019574031413ecaa708300dfa1f94038041208b000208fd087a10f23850411864c10021fc83fa004e130a260c4c209552a9e5548aae95601bae2cdc7040c54252c55a8ab1155f⟩,
⟨456,0x4941600a801c00c205c02c0130090010,11,0x29ac1dd063b0c6a382062a064c1002013894b0955⟩,
⟨457,0x6a6f3a024a07c8324142048,66,0x97795231c6c46cc7a001c9039028d05f6063f02a01f88a319455281c0408a011403280212b417905c22ae0151c78d95632606117c2db03cb079c55d01ca83a909f655341db154e00f4002043d08791c28208c32608010fe41fd0027098513082554aae95601bae558859b955f1c1002c46ea8144252c31500988060⟩,
⟨529,0x1ac712504001f20f206482a00ba05a02c00ec052019,48,0x186a22049db0bd021ce383490e0dd227562eb413d04b1153a2af460812fb08e05210aba02a928025000a03024305ac03e403d087a10f247f88fd0e140c9820043f907f4009c25546ea8b372ad455880b080081060382062a1296⟩,
⟨449,0x6c8b591a9b12505802000fd07d03c41d00c904881740b001f,12,0x237c070431f8e0818a8208c3260801009c4a584aa8b0e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨449,0xd4de7444940f907903241500a104c01740b4058,44,0x28c207046110c2d0aa816cc2ae9303100a13302e015741e2e3c6ca0a1415282e0f3814384fa09f6084470a07f4130a553caa90b372ad45588aaf80b11baa1bf441807e712aa0138aae95601bae382062a1296⟩,
⟨449,0x6a6f3a224a07c83c81920a805082600ba05a,29,0x15701e28558c40295741e2e505c1e7028709f4151c57181c1130a553caa90b372abe38200588dd50fce2554027155d2ac0375c94b0c54⟩,
⟨529,0x1b22d63e7444940f906482a014209802e01680b2010,33,0x15701e28558c40295742826118c26600fe0b803c5c78d83ce09f413ec2a38ae3001019303f909852a9e554859b8e080fce2554027155d2ac0375c94b0c54⟩,
⟨532,0x1b22d63e6e849409e04e02600fa05c02d00ec048018,26,0x54f855208ea5050a07940d08c615742e004cc09f621e843c8e140c981fc80270955166e20c0704129601fc553c0040c54⟩,
⟨695,0x37adb4ed916b1f3a39ba12503e41e20c9050826012205c02d0160076029,41,0xa9f09622b0813d047001e8500412182d6042830a09a412eb25da3c5007f0f5319a03c5c78d807a10f421e470a064c0fe426144c2154f18120584004070d0e12255402708301c10315094b12fb⟩,
⟨456,0x37adb4ed4d89281f20f106482840b4048,58,0x8d9132f243e177c53383a6162a28e40a806400c7618d40e4146328aa5038a0114032802090c27d03ce00e00adc03d000810f247e870a08230c9820044c289842a9e554859b8e080fce1c6037e955d2ac0375c0270955042207040e480b12abe37540a2129618a804c403012fb⟩,
⟨695,0x37af9ba125028413005c02c00ec052010,23,0x118c26600fe0b803c5c78d83ce09f4046c0aa1413280c002043d08791c28315032607f2009c255494b154f⟩,
⟨449,0x6a6c4940f906482840b4048,25,0x1c8100a55c0ab19574056e08440e095522abe02c46ea814400c01bf43f381c912aa0138aae95601bae04c494b0c54⟩,
⟨456,0x3645ac707c83681b20c9,3,0x4d2097592ed⟩,
⟨529,0x3591a9b12504001e40f1074036019207202d80ec03a014,32,0x23a630b43211530118c5188233136b0aa65038a0695740ac211a023388230c9820043f907f4009c255459b956a2ac4557c4180e0818a84a5855d0acd⟩,
⟨696,0x6b2353624a07903c41d00d806482840e405b01d80a4032010,23,0x126825682ef074c084407c807a001021e843c8e140c981fd0027098512aa5548aae95601060382062a1296⟩,
⟨696,0x6b2353624a07c83c81e20d8064828413007202d80ec052010,17,0x211099803f878b83ce09f40ae097d800818a826144aa92962a9e5548aae9560⟩,
⟨269,0x19ba1250470142098030816c030010,7,0xf3808684fa252c002062a154f⟩,
⟨177,0x353624a07c8324142048,41,0x3a608ce0bbc07c810d28265018aba08050570072057f81c110601f9c37e81c90162302459b955f1c1001e8004087a10f2385032607f4009c255403015522aba55806eb8dd502884a5862a0131⟩,
⟨324,0x1a6c12502a0142098,21,0x2ef0a7417081ca84fb1e36553804606ff0876555403d000810f421e470a0c540c9801384aa9296⟩,
⟨449,0x6b1c4940f80540284032010,31,0x119c2a303a61060046c17787e70dfa0ed803d087a10f2385032607f4009c2554aa9155d2ac0375c59b8e08252c5018aba13e22ac403e40040c54⟩,
⟨394,0x4940f80540284130019,22,0xc502d307fa070403d00080c98200402709552aba55806eb929618a84f8caba13e22ac4557caad8144⟩,
⟨269,0x24a07c02a0142098,39,0x118c26600fe0b803c5c78d8287079c04343f383fd2a9c13e827d818a282e504caba13e227c6002032608010fe401384aa954f2aa45574ab00dd72ac42cdcaaf955b0288382062a1296⟩,
⟨177,0x928142048,11,0x2c44ea010d2ab60510ab00dd702624a5862a0060⟩,
⟨305,0x37afb22d6389280b403b012007c03a014,20,0x153e15480af855d08c6002043d08791c2819303f9004e12aa2cdc4180e0818a84a58a099417⟩,
⟨324,0x1bab12503e41e80f206482f014007a03081780b2057,18,0xa6f10982446222047d8acc15c6382043c91fe23f4385062a08230fe801384aa9296⟩,
⟨394,0x4940f907903c41920bc0540280122061,2,0x5c28f25⟩,
⟨449,0x6c8b591a9b12505801f20f407403641920a004e8244110070,29,0x115d1d4053646398e1d213e425831f880e02b62b8c004087923fc47e870a08230c9820043f90806009c255459b955f1c1031508309296⟩,
⟨457,0xdd5ec884940f907403601780a0030816007601f,14,0x61710a00ba420383fa91fa1c28315041188010fe801384aa9296⟩,
⟨324,0x37afb22d4de7444940f907a03241500a004e824403e018,38,0x2bf05520288136c0e485d814ce34dc0e0930417d220140c5106110f23850411956209ac2cdc70407e7073c104837e8955009c553caa9155d2ac0375c94b0c54282e519c9e9155f⟩,
⟨267,0x6f5f645a9b12503e41920a8024007c030014,34,0x9884cc021605103fa00b1166e557c4180e08079c104827d154f2aa4304023c01610dfa00203f3954e09f60180027155d2ac0375c94b087a12aa21e470a0c54⟩,
⟨457,0x3591a9b125047013e09c0488220090018,25,0xe28146852640a80d1a099800208fd0e1410462018027095500c002c459b955f1c104a58aa795522aba55806758c54⟩,
⟨647,0x12508701f20f407903a01b00c9050027c13a091,16,0x1d70490044d152d29b221e48ff0823009c35a08fd0e1419d631508309296⟩,
⟨267,0x37afb22d4d89281f20c90540120030014,64,0x26462b689568a9f1e2a23206740d272a1852d01438160185c428069b81c126082fa4402818a20c2072467590850b80042c608047823f421e843c8e1410461fc8058956209ac2cdc0b0800810601f9c704039e079c104837e954e09f6255402704fa2a9e5548aae95601bae4a5862a00602826519c9e9155f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨449,0xdd5ed3b645ac712508742500f9064828013e09d0488220052008,30,0x5d982a6255a0a9458a8f1503902ebc6740d2718ba52d043d087910021fd0027095502c200209821562210a382094b0d6823f438506758c54⟩,
⟨263,0x37afb22d4d89281f20c9054012003c018,60,0x54a041c4b0015b0c7e28d084b0e2a1c6e34e0a9694d92932070467590850b8021e48ff11fa1c28208c32608010fe455880b0839e2850519c033080517d2062883080fe021600209e903ce08241bf4aa704fb09f4553caa900600162135859b955f1c102554027155d2ac0375c94b0c54⟩,
⟨263,0x1bd7d916a6c4940f906482a0090018,48,0x198238dc7a80ae314681fd44af921c173e4e949ee13b10288041c5f488050314418407f010b27a400208fd0e14104602c4ab104d6166e557c704039e079c104837e954e09f6255402704fa2a9e5548aae95601bae4a5862a0060⟩,
⟨267,0x6c8f58f9d112503e41920a80500244110070,32,0x18e6458ca4d8d3118f848847a992fb24524f3c9e7136626fa4d5843f0bed1baa21e48ff11fa1c28208c4030e080fce2554027155d2ac0375c94b0c54⟩,
⟨263,0x6a6c4940f906482a0090018,50,0x521021418e22bfc51a1061185a072063b818a1e4c3c947a99303100a55d008393d202160f381cf041202c21f9c37e954e09ac13e827d800823f438504118806009c255403000b1166e3820ab515622abe553caa9155d2ac0375c94b0c54⟩,
⟨267,0x1b22d4de7444940f907883a01500a004f027012208803f81f40b0019,31,0x16780a805c0281c0450a008a34023631dc3f386fd001021e470a08230c982004403004e12aa2cdc70415522aba55806eb929618a84f48604955f⟩,
⟨267,0x37adb22d4d89281f20c905402440e0048,50,0xa3185a20bbe50082cf05c2036e55380858c35243e49406388c7c20c249fc0e40ae3185a06287928f5321422fa898182052ae8002043c91fe23f43850411864c009c255403000b1166e382094b156a2ada55a4ab1010719a031509e9155f⟩,
⟨324,0x37afb22d63e7404940bd0500244110019,22,0x23285070b841678636898820c247e870a08230fe420180270955166e382094b00f900103150a09954e⟩,
⟨347,0x1bd7d916b1f3a024a04e0244110019,21,0x14991a3416f42e103650a060cc4283859e23f438504118806009c255459b8e0818a84a58a09954e⟩,
⟨449,0x37afbabda76c8b58e24a07c832414009f04e82440b6014,29,0xb9b01ec22444178c3611e84ab46170f152140072057f800823f421e843c8e1410461fc83fa004e12aa2cdc9821562210a382062a1296⟩,
⟨449,0x6f5f757b4ed916b2353624a07c83241780a004f8274122019,28,0x269031c490a0ac30c7e1fd454f8547038247e8411880101f23340a338121280c1930027095500102cdcaaf8e08252c21e470a0c54⟩,
⟨394,0x3645a9bce809281f20c905402440e0048,53,0x5d6186c0e4431c92ad14ce127424e03690bb80b8c69b84ad04e8151c57185c2036e07040ad930417d82fa40c501442a9c21e470a08230c9820043fa004e12aa01800589562166e38206eb929601f2041c0040cd018a84f48aaf9406282e519ca44810b⟩,
⟨267,0x1b22d4d89281f20c905402440e0048,29,0xbea1e4a14dc571812e02361bf40c51428280c042c004087923f43850411864c009c25540588b372abe3820aae95601bae4a5862a0107⟩,
⟨394,0x1bd7d916b2353624a07403241400910388164076019,21,0xa6c0c72299c41308281a6e151c57188230c9820043fa004e12aa2cdcaaf88301c10315094b1467⟩,
⟨449,0x37afb22d646a6f3a024a07c832417809102c015809003b,30,0x561934818e22a7c90a01b70c7e18503fa800810f247e870a08230c9820043fa004e12aa01800588b372abe33404180e0818a84a58a031467⟩,
⟨394,0x1bd7d916b235379d012503e41920910388120076019,34,0x7150a93293c18e49808826105006282a381c1050c04840a21467282e501800408791c28208c32608010fe801384aa80b1166e33409e9155f1060382062a1296⟩,
⟨449,0x1ac8d4de68849416007c83c81920a0048816c0a004f,22,0xa4f0e37198a16787a805b1146818e431508230c982004027095519a02bfc5380b372abe382062a1296⟩,
⟨457,0x24a07c83c81b40d0064828012208e,7,0x52787150cc5104601386680c54⟩,
⟨532,0xdeb6c8b58e24a0fc05841f20e806c02a00e205b,19,0x1fdc6168af2186a4a8094f0955009c55a8ab1155d2ac0375c94b0c5418122bfca3f1462⟩,
⟨449,0xdeb6c8b53624a07c83241500a004881c40b2019,57,0x471155c29200b201d306920d081b28e86293c54c810a0a0d02fa28d07a801c9050c5124a0a146328c451840e08a6c14ce2bfc69b85440a86151c571887a10f2385041187f2166e03e400413d210601f88704154e0dfa1c6002709552aba55806eb929618a84c0caba155f⟩,
⟨457,0x1bd6d916a6c4940f906482a0140091038816c0b0014,41,0x121f0fea2bc863e00f5042851884048a6c185a299c8500d3703902bfc00411fa10f421e441187f2166e55a8ab10cd0181220c03f109552aba55806eb8e08252c4c0caba155f101c013870a0c54⟩,
⟨532,0x1b22d6389282c207d02d0160064019,19,0x2a7c09081b128045198a319462001021e843c8e140c981fc80270955166e382062a1296⟩,
⟨647,0x6f5b645ac8d4d89281f20d8064828012207102d0160064019,26,0x54f8a6e0a2e18d810a0a6c185a299c8500d37104619304008955166e382094b156a2ac44c0caba155f101c013870a0c54⟩,
⟨696,0xd916b235379d012503e41d00db06c834012208802c0120076019,36,0x11344ddc9bc94dd2a5e1fd4a4e949b20c238a82cf02860204505025694000b8406dc638800823f421e843c8e1410461930027095500c002c459b955f1c10315094b154e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨267,0xd916a6c4940f906482a0122048,49,0x624186a13149050459024230b4a01021428c618fc7a882b803900a1c0e481c1260655d00c508300dfa1f8838c010b23f421e843c8e140c9820043fa004e12aa02c459b8e082ad45588aaf955d2ac0375c94b00f9020e00206680c54⟩,
⟨394,0x3757af6d6389281f20f30540280122019,41,0xf1e255820106171085090e0cbcaa705c200dc018437e845a0486046c552854e00f447e843d08232aba55806eb80f926ac4d989e78121280c55d0326004e12aa002059b8e08252c21e470a0c54⟩,
⟨449,0x6eac4940f907b02a0140091030816c0b0019,34,0x4020f1e210a23d0197954e0b84131403086fd08b41164121811b1c1001e88fd087a10f23850411864c0fe801384aa955d2ac0375c94b00f900103150a031574⟩,
⟨267,0x6a6c4940f906482a0122048,58,0x51a0e2314782a4c2cf154d22dc18e4aa70c2e104c2314234082810601bf430987e20e302fa47928ae303822ba80c51467282e504c9e7937d2ae83754ab6156b021633408ff11fa1c28208c32608010fe41fd0027095501622cdcaaf8e082aba55806eb929601f2041c0040c54⟩,
⟨394,0x3647a9b12503e41920a803800ec032008,46,0x58208c6179830b88e80e06104c1908575054e15c6549412192212906519ca0312fb25524f409b3137d26ac55d05f68dd52ad801e8004087923fc47e870a08230c9820043fa004e12aa2cdcaaf8dd71060382062a1296⟩,
⟨449,0xdd5e6e84940f907903601920a004b02400fa076030816c07601e,33,0x5c01d7e33d4101106123e0534c84f1223243e4820608088810522318004087923fc47e870a08231002201841415741060382062a08f40fe801384aa9296⟩,
⟨449,0x37579ba12503e41e40d8064828012006102d80ec032008,34,0x4638888186c4260a6f122327b849f461701c111e8131425684c604c820a0a03157410f421e48ff11fa1c28208c32607f4009c255407c80081060382062a1296⟩,
⟨457,0x37afb4ed4d89284622290f807202000f207883a01b00c905402400b6019,39,0x11f40970b9f0dc44b200dd0e0a23a018e432108261050519ca14140623f421e843c8e141046193040087f4100c558859b955f01f2002041807e512aa0138aae95601bae382062a1296⟩,
⟨532,0xdeb6eab58e24a0f807202000fc07883a01b00d006481d80b803b,28,0x240030d49d2087d25902f405e60e0a23a2474043c91fa1c28208c4008806009c382062a0955252c54cca9f152d26d630b4ab51562⟩,
⟨532,0x37adbaad646a6c49410007e03e41e20d806482800bc05b01d8070032017,48,0x2320469894305902130487c9040c3511825210a3086420428131425688791046193040087f42aba558094e123924704c0c8ff11fa1c2854f85760b3718282318616956a2ac454cca96936b2abe20180270e0818a8255494b0aff⟩,
⟨647,0xd646a6c4941f008c84001e20e806481f40f405b,19,0x47405e606421608518ca3f14022802208c3260801009c25545760b372abe382062a1296⟩,
⟨449,0x353624a07c83241500a0048016c032008,59,0x30d49058aee162a085013202871828231861681c92a7c54cca98152d2ae0485c91c90a104224dac94e15632606081440181c103902bfc43d087923fc47e870a08230c98201859b8e082ad455b4ab495622aa403e400413d2181206283fc87e512aa0138aae95601bae4a5862a155f⟩,
⟨244,0xd916b2353624a07883b40fa07002d00ec032008,49,0x27a09620eac3520a9f088e23704b10635148428d09900bcc100251f8a15940328c6500807a079918121df05cf80f501f2500443d07f210605588ab815632ae850181218547166e382003d000810f2385062a064c009c255494b155f⟩,
⟨244,0x353624a07c8324150048,74,0x2e00dbd0228553861a8201243c4258a9794de2a4a548ca9411d001e84ec45cf80f5185a55c085086402ac64c0c102880328c655d0a011401280c090c4070547038230249e9018a10601fe43f28070021603e4083807a001021e843c91fe23f43850411864c10021fc8027095500c002c459b8e082ad455b4ab495622abe553caa9155d2ac0375c94b0c54⟩,
⟨263,0x1baad63e7404940f206c027c122070,13,0x153226d63c785f50205252c002062a0823009c55b4ab49562⟩,
⟨263,0x1ac71250320150048,43,0x167823386212ae8041c15d0e0713a42b8c121812105ac14e807c84fb1060553803c008c0dfe1fa040e155513a801e800411fa10f421e470a08230c981fd0027095500c002c459b8e082ac0375c94b0c54⟩,
⟨267,0xd4de7404940f105402440b2048,28,0x293c32f87160aff050c151827d954e00c002c459b8e081bae4a589e914172ae84f886680c5425fa55889f180f41ea6041caaf8ae3⟩,
⟨276,0x37579d112502a01220700308164090019,19,0x4b829b8955001021e48fd0e14104601380589406285055d037e955d2ac0375c94b0c54⟩,
⟨267,0x6a6c4940a804881c00b2048,52,0x186c22046400bd0175e474435a88c2093e2b302618acb09b6045041807e70dfa042ca938f2315c621e843c8e14104620043fa004e12aa02c459b8e082aba55806eb92962ae04f84a1694892ae84f886680c5425fa4f8c7a98be801e85588083955f⟩,
⟨276,0x6b1f4dd9d112503e01e20d80668324140091,16,0x293c53b063b0cbb104620180270e0812aa4a586680c5425fa55889f18f53⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨276,0x6b235379d112503e01e20d80648280122058,24,0xc5028e451a011414ce34dc411864c100201384aa8b371c10315094b155d2ac0519caba13e225fa55889f1955f⟩,
⟨276,0x6a6f3a224a05402440e0048,49,0xd39212c4aa893e8c2e02c02b0c54f8ad00228185041801610fce1bf4004087a10f247f88fd08230c9820043f907f412aa018059b8e082aba55806eb929627a455d09f112fd17d05588407010b27c603d0083955f009c02c470a0c54⟩,
⟨267,0x353624a05402440e0048,40,0x26b43174a94935f29323c903fa8e2c19c605106758d6809f606dcaa7011402164bf45f40955252c002043c91fa1c28208c027006001624f489f194062ae84f8807a156219a0041caaf8c54⟩,
⟨276,0x9283b00f806c8350178048,14,0x9af87f51f982b8c4aa8e08252c47e870a0c54009c018005893e3⟩,
⟨394,0x674049411807c03c01d20d006482f015009d04882380b0048,27,0x4d6c62e0c97212c1fd40db880e12aa002043c91fe23f4385094b006027c65278a94949929ba527471500b119a03150411804e⟩,
⟨267,0x1a9b12502a0122048,54,0x24d84ad0b8423202a3018a1976045078b150329d252bca5a149b293452647150f5002b60510143017010601bf43f1071809ac2fe00858cd010f23850411864c0fe801384aa80b1166e3820aae95601bae4a5862a13e3280c505caba13e201e8041cab1155f⟩,
⟨324,0x1a9bce80928150048,62,0x8de8a3429bc1b8822390960c7223082090826105013141e70a9f210a0808081954d057e22900de154e10f421e48ff11fa1c28208c32608010fe802c459b93d2280c519caba13e200e00180aa79552001020c03f28e0825fa2fa03fc810b12aa5574ab00dd7252c3150027156227c603d0083955f⟩,
⟨244,0xd4d8928150048,65,0x14de1bfe42585cf908511842300414064208fa1300262854615c604b8132011b01f213e81e703fd0dfa051097e8be810601fe43f280700216519ca1414062ae055d09f093e227c603d0083954f2aa45574ab00dd7001021e843c91fe23f43850411864c10021fd0027095500c002c4ab10b372abe382062a1296⟩,
⟨263,0x6f5f757b4ed90892843a10107883a014c0a004f81fc0bc03b,24,0x21d436e85e80baf0b1a304447c88f50aaa2308465883010021fd00270955296852248428e0818a830b89551296⟩,
⟨267,0x49417e03f819c0c204f,10,0x477889110f2385062a08010fe801384aa9296⟩,
⟨263,0x37afb22d4de7444940f104f82400fe048,59,0x151822c88d5105e12f85d480f61736042c07c84d4020e30b853892aa14ce36f46418d68001021e843c864c10021fc83fa095500c002c459b8e082aba44348ff13d22986397866b0dce23f4385062a0823009c44f84ea15602aca5554a03148927c45588aaf957027c044c494b00f4⟩,
⟨302,0xdebed3b537a6e12508c03800f106482f013c09003f81d809e048,43,0x151808e8af609a830b846112aa212c4a446e58bd0175e23e047d010b14e2002043d087923fc208c32608010fe801384aa806001622cdc7040dce23f4385062a1552280c52249f11131252c03d0ab1155f⟩,
⟨324,0x1ac8d4d89281e20e806482f009c048,23,0x4b1008a0e6c14b2382c9710a6723fc5588aaf8cd629d854188710823009c37388fd0e1418a844c494b00f4⟩,
⟨263,0x1bd7d916a6f3a224a07882f0120048,56,0xc84399c54f8ae303661fd4706888e105e30445cd8baf025c042c0a201072ae030d89f013e22262423c004087a10f2193040087f212aa02c4ab10b371c10557488691fe252c4f48aaf8e5e19ac438889f0823009c2750ab015652aaa373807a11fa1c283150a339489⟩,
⟨302,0x37ae24a030816c0a003b,13,0x639104c20a032608010fe801384aa94671060382062a1296⟩,
⟨324,0xdebec8b58e24a07c0140076019,24,0x2be18d417b0a9f0a8c04b803d087a10021fc8a338830024219300270955280c002059b8e08252c21e470a0c54⟩,
⟨324,0x6f5f645a9bce889281f00f006482a4130090,38,0x8e815d15c6299c51a0a5914d828f0549814409f40f383f2043317d0002043d087923fc47e870a08230c9801384aa9562166e557c7040c54252c1d58aa795522aba5580ab29406⟩,
⟨263,0xdebec8b5379d112502f0120048,23,0x4258407082215c405100838060016244344ea15602aca5554411804e23fc47e870a0c54252c03d09e9155f⟩,
⟨170,0x1a6e125047023009e04e0260120058,19,0x2a826604d4079c170008e815c038c002043d08791c283150326004e12aa4a58aa79552⟩,
⟨170,0x6f5f645a9bce88928120048,55,0x133014581501526299c51a0ded232c46a80a20ae215c602a86de919013104184083946728265018004064c100201800588b37221a4f48aaf954f2aa4557464f88061c1025548ff129621c4530c72f0cd61b9c47e870a0c541046013889f09d42ac05594aaa80f4⟩,
⟨170,0x3645a9bce88928120048,51,0x6840ae1122079c49f493f87790f2410cc6e10dbd101c2fac4110ae22262558c9f115740154530c8710e5e221a44f866b155213a85574ab013d22aca002043c91fe10461930400804e252c255403000b12ac4557c6e700f423f4385062a1555⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨170,0x1a9bce88928120048,69,0xa9c062e058043f8c2e186c23d095611221b843ea0a6414c318200cb872f0474097c131403082e708f635a084282f608b2090c09080f902b813e81e707790f2410cc5f6954f280c0a305711131272655d09f1956c0154555403d000810f421e48ff08230c981fc83fa004e12aa01800588b372abe382094b0dce01e847e870a0c54⟩,
⟨263,0x1a9b1250460120048,50,0x4440af615dc30b861b12aa211e42581010dc822aa4f849f184c515944214447854615c4040c45201bc038c002043d087923fc208c32608060162558859b955f1c104a586e700f423f4385062a04fb00c010cc1e7154d2a9c02a80270955⟩,
⟨170,0xd4d8928120048,17,0x113117d84f88aba1406020e10cc1e7154d2a9c02a84aa9296009c5588aaf80f4⟩,
⟨263,0x3755ac712502a4140091,13,0x80e1a58208857113d227c455b094b11fa1c2831500271562⟩,
⟨324,0x1a9bce809281f2048,32,0x26ec425872f14d9298638e084281b7225e2b884aa80081c1021e48ff0823009c01806e70ccf1a564a588fd0e1418a85018aba0107015403d0aaf80b1⟩,
⟨349,0x35379d012504040b0048,55,0x18f00be8e2a1c721bb84ea0eb810461d586e7146702424f480ad8ccf2ac00a18ab29417166e38203fa93e3028834ac6b401b7182011d017b007a097c116432614062ae8041c05500f42abe02c48fd00f909f65538030000810f421e470a0c540fe401384aa9296⟩,
⟨349,0x1a9bce809280b0048,41,0x6ef298a2750a6d8f1f1e343c780ae87f5101c06dc4aa800810f247f8411804e0eac3738695929623f43850a0313d202b613ecaa700602ae8041c0588ccf01e83150055155f2ac055949f18144⟩,
⟨368,0x1a9bce80928200048,46,0x3b187790f2427504478d381eb604b85338a930c5438a851a0d2d19c821e48fd0e1410461930400804e12aa333ca339560050c55949f194172ae8041c07a00b1015415180ae8b371c10315094b155f028813ecaa70060⟩,
⟨394,0x3757ac8d4de74049410105e028013a09104702200be05b,18,0x4020c5c2972170861b0aef0bb82bb88fd0e14009c2cdcaaf8e0818a826244aa9296⟩,
⟨417,0x34d99d0125064417c0bc0530280110028,10,0x40206ee293c255494b11fa1c283150411804e⟩,
⟨449,0x6c8b53624a0c8058014009104702200bc056,16,0xc7205f45498e281c54208c3260801009c255459b955f1c10315094b1565⟩,
⟨324,0xd4de740494048,46,0x4ea01a11bca07040c5098902e015180ae82862ac0056c9e9156527c6051009084fb2a9c002043c91fe10461930027095500c02cdc70407561b9c333c695929623f4385062a1406282e519caba0107015403d0aaf80b1⟩,
⟨347,0x69b43220b00548298110048,7,0x4f8c4e7028c1cbc5314a4f149b⟩,
⟨349,0x3647ac8d4d8928202048,38,0x47e087f056c1d884ea155d2ac021e440087f4291255d00ad95550288333c6e711fa1c2831504118c2e255830d895681070154557c05887920ef22fb489893e3252c03d04aa804e⟩,
⟨349,0x1b23d4d8928202048,29,0x80a11ba18d4584815d186c30b85f692ad25582b8889893e30c9820043f9004e12aa2cdc7040c54252c519caba0107015403d0aaf80b1⟩,
⟨368,0xdebec8b5379d112503380fe071,24,0x159818c431b812e11dc29b03f2064c10021fd0027095528ce5224aae956014e22cdcaaf8e0818a84a585339565⟩,
⟨267,0x1babdbe6c8b5379d112506402020c9050024411007f,27,0x28d04af8c7625543d4c5f581701736042c40309552ac42cdcaaf8e08252c5224aba155d2ac055c05338d381046013862a1565⟩,
⟨267,0xd4d8928202048,53,0xa34148434d43198ad01588184c53607e4185c2fa095712ab186c042c53394ec1a70438889f09d42aba4f80ab008222aca057432608010fe825540301562166e382094b14672ae8041caaf80b102b655540a20ccf015437388fd0e1418a803d0411804e⟩,
⟨349,0xd916a6c494048,41,0xbeb27c034ec0b80ae215c630d8a61880e29d8370c72f0f1f1a70438889f09d42ac04f48ab28e082ac434ac94b1574020e557c058815b2aaa051066780aa1b9c47e870a0c5401e8208c027010b⟩,
⟨170,0x6a6c494048,45,0x11941a7038087e3939a26ae4ec47900e3c1134493ca6e15302a0a547ca6314c72986370c72f028c225e44c49f1815d0216056caaa81441a56333c0550dce01e8382043c91fe23f4385062a12961046013803000b1⟩,
⟨244,0x24a07c82a4110048,13,0x14c31b8c392c6e711fa1c283150411804e00c0556c4eb00aa⟩,
⟨267,0xd918928150048,23,0x2b8c4e901541baa1bfc00411fa10f421e470a0c540c98013894b053a09f65538aaa806012aa556c05513e3⟩,
⟨267,0x6c8c494048,7,0x3d066b010b27c631504eb00aa⟩,
⟨244,0x12503e4152048,5,0xf419ac31504eb00aa⟩,
⟨324,0x24a10e83e414c048,58,0x84f121f255a4ec49918e0c273441846918d271906088c62e8d1a2a1852d000591fa1046201805883cb08762758aa68ae30a9e055008584c604c80b588428e0819d6170817786ff01f221e829d04fb2a9c018003d000810f238503260955252c555404600f42ab602a80270c54⟩,
⟨349,0x928380100050027c122088,13,0xf1a18da47f88fd0e14104620180270955210a382062a1296⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨368,0x12508701f2048,58,0x5388a69118252242a38c36185c55d047a12ad255808100ae8d3829b2526441188010fe8042c40e07e8079610ecaa685c205de3c944eb00b1011814e057181541c10131413202d60dfe03d003d053a0c98013894b00f909f65538aaa955b01540180004087a10f2255470a0c54⟩,
⟨244,0x9281f2048,37,0x149e1008346c44e1061028834680b810850b840bbc04606ff01e801e88fd087a10f23850411864c100c01387041296016203e40040c540a7413ecaa7155500c02554aad80aa⟩,
⟨324,0x49421d053827c122048,21,0x149e1008346c44e0879104602c4aaa955b015442148308d1a100c0138704095523f4385062a1296⟩,
⟨368,0x9283220ff04f8274122048,22,0x62e015d10085374a4f149d12aa47e870a004e01625554aad8cd013ac02a88428e0819d631508309296⟩,
⟨324,0x24a10e827c122048,52,0x271a3c787648f7f1ef645909678ea91d4038a82de817025784d547ca0fa727344c8c7060fa81906088c0a20ebd18ba348c6938d1a19d635a084285e1001600208ff11fa1c28208c403004e1c10255494b00b12aaa556c66809d601543150a5a150c⟩,
⟨368,0x92845021d08083fc1f00f707903c01780a904e81840ac054,21,0xbe81588559c57f8aa4268a41789cd12151aba35808ff1296299c226044f887923f44a4470a0c54⟩,
⟨368,0x24a10e8274122048,68,0x198e4eac7ca0e9218b41b988648e9c22c846387338cec1b924b6444a139202e047f840300f42a52178009085430a702b8c70401b82988531872f0cd02a8e227c78f929110424388411913b1b9c34ac37f82ef0b8403e443d053a09f65538aaa807a0010193002711fa13ac4a58058888c0288018043c8e1418a82554aad80aa⟩,
⟨258,0x1250874122048,53,0x7920ec62fa03c301020a0445902cf0c6f02e05244a620e5e1bca44ec6e706ff0a7012b417785e015c6170844601b8028801e843d087923fc47e870a08230c9820180270e08252c02c407c80080a7413ecaa7155500c02554aad80f419a027580550c54⟩,
⟨324,0x1250270122048,53,0x1413066655d05f402041c580d940ae8ceb0a7016f42e10ae305e00bbc0aa06ff103834fc8b2059e18de01e88fd087a10f23850411864c100c01387041296016203e4004053a09f65538aaa806012aa556c07a0cd013ac02a862a14992920530ca6c8102⟩,
⟨120,0x24a05402440c2048,38,0x9705492ae82fa054982041c5838a80ae8ceb00f007e837f87e810384a5803d000810f23850411804e016214e827d954e2aaa01804aa955b01e833404eb00aa18a85264a6c8102⟩,
⟨120,0x1250360122048,36,0x274c11f886e91391bc8396872f0dce00f0274829c0e0810f421e48ff11fa1c28208c3f9004e12aa4a5807c84fb2a9c5554aad8060001003d066809d601543150a618102⟩,
⟨120,0x928122048,36,0x1d7005746758d6826ac1fd40db935202282b8c03c106102885404a6c810219a04a58004087923f4385062a004e0162275829d04fb2a9c555403009552ab602a808580f4⟩,
⟨96,0x494048,63,0x29a42a30c8314e220a061b14c311844aac72f0be817ba42583761574097c131422b842c086635a0842854f19ac37383ab13e202060f380dc896701182cec77c807827cc03d0085853a09f65534aa7155513ac556c05500b100c00020704087a10f247f88fd0e1418a8208c32608010fe801384aa9296⟩,
⟨120,0x24a07c0260120059,25,0x12e09a8278056e01c402402cec00408791c283150326004e12aa4a585050060280c55d09f10ef92aba5580ab293e3⟩,
⟨170,0x24a07c0280120059,26,0x9709e013e62cdcaaf955b0fca0230570807812aa382094b11fa1c283150411804e00c055d09f10ef92aba5580ab293e3⟩,
⟨177,0xd6389281f00a004c82400a003b,45,0xb9b0d840b2425109ab159e131002d0a9f00de057c0ab01650c6a18dc004087a10f238503f90060285a510ca33955d2ac05594ab813e127c618503fa0801015420c0326004e12aa2cdc7040c54252c55d09f10ef9⟩,
⟨244,0x6b1c4940f806782a014009f04c824011003b,60,0x118439104d58223153e0b0c70781b303a01b143630baf173005a80c00bc20dfa01bc005800810f421e441187f2141450a0a21955d2ac055948428d6823f43850810957027c24f8c30a07f4100202a8418064c009c2554aba13e21df233c8aa7154d079c11040588b371c10315094b0060⟩,
⟨244,0x1a9b12503e014009f04c824011003b,25,0xebe1fac35f007a0cf214ce27780588823100c01384aa80602aca4f8c8428d6823f4385059b90212abe382062a1296⟩,
⟨258,0x4940f805f02a4140099,18,0x7c892db26be54186a98d881aee35f86bc0e08252c47e870a0c54104601385050060⟩,
⟨244,0x9281f00a004f8264120088,15,0x3d0aad87e5011804084aa804e2aba5580ab293e3210a382062a1296⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨244,0x4940f8050027c120088,65,0xdbf186c299ca5a0ace0c4c530c54f8c9e02be45540b286350c6e2fb8ab8061407fa110421993e02abe20c01e7154e0394135027d01c6167603d043d11fe23f4208c40087f20fe820187040a0a2ad2510ca33954f2aa45574ab0156527c604780550060280c55d09f10ef9001019300270955252c21e470a0c54⟩,
⟨267,0x4940f804f0260120058,48,0x153e057c2ed01650c6a18dcab806140882557c9f00830079c17000e501bc09a813e80e30b3b1c1021e840087f20fe82828a2194672a9e5548aae95602aca4f8c08f0060280c55d09f10ef9001019300270955252c21e470a0c54⟩,
⟨244,0x4940f80790280120088,71,0x176854f88c2036646b49da86c5175e2e60a5394a20fea05a80c00c8920c21bf406005c02a9c55341e70a340882277054995700c2802c49f08b372abe2fa0418155b0ff21f9404601020216203807a011e015400208fd087a10f23850411864c10021fc83fa0806009c382062a0955252c0180a0314282ae84f8877c95522aba5580ab293e3⟩,
⟨258,0x3591a9b12508c043a10007903c41d0051,14,0x51a11ad13b82a4c4118806009c25540300b372abe382062a1296⟩,
⟨276,0x6c844940f8079028413203b,57,0x152099a46f42e00a670bb4189854f815f02ca18d431b89f3025c20c0004087a0c981fc8030144328ce5548aae95600aa03f6459b957002045320a618da3104647e88aa93e102824084aaf8e082ab6224843c8e1418a820040271435282655d09f1098512aa4a58ab293e3⟩,
⟨324,0xd916b1c49416002c01580a001d,12,0xb5e2a7c31a88090c9820040270955166e382062a1296⟩,
⟨265,0x4940f80790284132090,52,0xb8004240a289f30288189853391bd146805402cb811402045320a618da322aa4f848108b372abe556c7ec8892028215400040e0810f247e870a0c541046193040087f2009c0180a09943528ce55d09f10ef92aa45574ab0156527c626144aa9296⟩,
⟨244,0x24a07c03c8120088,62,0x5cf8ddf08fa30b8587005a17aa02cc0558441086655c02340c09079c4f8026600fe2abe135027d025c20b20728090010d021601e016d8b3b0212260c4c280f400f4002043d087923fc47e870a0c54104619303f9004e12aa4a585050060280c504ca21957427c43be4aa795522aba5580ab293e3⟩,
⟨267,0x12503e01e6090,33,0x8211afc224804602020394556caa7155f27c02dd49e913d9279e0020704087923f4385062a08231002013894b0955141401809f19413286a55d09f10ef9⟩,
⟨276,0x6c8849410007903c41ce0d006682f0140058,17,0x11ad29bc53649da90960fea47f88fd0823100c38204aa9296101c013870a0c54⟩,
⟨170,0x12503e0132090,73,0x5b3073430b8830927d022818ec46109ab153e0b0c0d981d00d8a2ebc5cc016a03002f0837e954e2a9a0f3851a044113b82a4cab8061401624f8459b955f17d020c0aad87f90fca02300550cd2021215400040e0810f421e470a0c540c9820043f907f4009c255494b0a0a00c050a0a2194672ae84f8877c954f2aa45574ab0156527c60b9c07a010b⟩,
⟨120,0x9281f0090,60,0x17301b0816484a213562b3c2620a9f02be059431a863700b41850220957010600f389f084d409f45538aaf81200094072803c0b3b01540b9c07a010b2a9e5548aae9467288650b4a0315602ae855949f113e30010382043d08791c28315032608010fe41fd00270955252c28280300ef9⟩,
⟨170,0x1bd7d910928130090,57,0xb9b0d840b2425109ab159e131054f815f02ca18d431b80e917d22b88898812e07fa11042198830079c553826a04fa09f60480a339443285a501843d08791c28193040087f2009c3be416d954f272601e0704129600f4557c0e5000818a82554505006016765574ab01565⟩,
⟨177,0x3755a6ece88928120011,9,0x11310dfa2f60209043312aa4a580270078⟩,
⟨244,0x12501940c205802800c8032008,21,0x93174a510000804702806500409e80f910f421e470a07f2009c255494b016603a001800040c54⟩,
⟨265,0x1b221250260120018,16,0x1620f38aa704fa09f6553c9c980781c10315094b155d2ac05594aba00aa⟩,
⟨244,0xda76c8b643ac712501840b405802800ec032008,32,0x93e0f9c25883ac153e1b08501805c10f41fd0027142c280050ac0c008791c2850940e782c6173603d04180e08252c5100a01813d12aa01800040c54⟩,
⟨244,0x6d3b645b21d6389280c205802800ec032008,12,0x101203d07041296009c518ca01013d12aa002062a0060⟩,
⟨267,0x1b221250260120050,37,0x1131178e1f9402c00f41012013877c82db2a9e4e4c03c0e08252c01e80e20c092aba5580ab295702ac655d0055155f03942828a319402027a25540040c540a7e04240300b3b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨170,0xd910928130090,58,0x873932d1c1e48709d58c100d8c2eb4238016a030005841d608300fca4ef88988a6717b0277822089e2021650aca129403280204f407c81092ae0078cab1957401545574ab013d22aca382043d087923fc47e870a07f2009c4a5877c80782abe07280040c5412aa28280300b3b⟩,
⟨170,0x928130090,31,0x55741fe956022624f305f68433079c553827d04fb02405018aba156c01542cec00408791c281930400804e12aa0180aa7939300f0382062a1296⟩,
⟨265,0xdd5eb1f4dc24a08003e41e60a803080ec022008,43,0x2a8c0ee0632185c49dc90595392a7c54b8a96924f17902c3858a82920c6a18dc57509f108ae04b81fe8441001038208ff11fa1c2831503260801009c4a584aa80602886519caba135626fa4d989e713d0⟩,
⟨267,0x6f5f58e24a07c82a00d00610280110076008,8,0x13e20b1c0970e0818a84a580301443⟩,
⟨325,0x1b2312502400fa061,78,0x8ea9523265e2f307d38c3603c8230c46091fe10464e4c6b311fa29124d589b302a702c21b180260a9314ce27784d58aa515d418503fa08010c984df40d987f21060382043d02c313c0042ca2181d0172c060043c8e14285055d039706fd2a9c55341e701092abe556c04607e512aa01380388a0a00104aa4ab6155d2ac04f300300c061baa44c45f68b7f015401e094b0c54⟩,
⟨265,0xd918928120061,83,0x23e05e80c3623aa3e98a9314d32a7654f499112a4185c0514587063b13562a9457502c30c2828d04f009dc1526042c0d981d00d8c2e5802602a703001cb80b086fd2a9c55341e701091060557c3f291f227a04df4603155b2aba01c46ea808c2ac05224a33944328504aa489893cc2ae82fb4ab600081c1021e843c88230c9820043f907f4009c255494b0a0a00c001e06b311fa1c2831505bf80aa⟩,
⟨267,0x3645a9b12503e41e20d005e02800c2051,21,0x1096235c203851a09e013b847f88fd0e14104620180270e0818a82554030156525524a589e9155f⟩,
⟨325,0x6f5c49420403e0114064024,15,0x2ab023a01d001f8073c004087a10f2385062a07f2009c255494b0060⟩,
⟨325,0x37afb22d3689280f806102800ec052008,32,0x153e057c4d582c1028a05f831a863715b804b843d08791c28193040087f2009c255450500602850510ca3388301c104a58604955f2ab605840040c54⟩,
⟨267,0x1b22d4d89281f20f105e02800c2051,2,0x858a93⟩,
⟨342,0x37afb22d3689281fa0f907882800c203b,29,0x13bb2406537884b0b0e101c18d456e012e021649f470411fe23f4385062a08230c982004027095514140180a3392a9252c4f48aaf955b⟩,
⟨349,0x6f5c49407d03901c00c205802b8140076008,24,0xdc61ad036102c903ae12884d58acf098818d80040e0810f421e470a0c540c9801384aa929600c050b4a219467⟩,
⟨192,0x1bab12503c4120061,58,0x9dd91bd1d9a46886788dd001804640aa7020220c228d008589dc02ba299c3130a9f101c18800ee061f185c055860493d22abe556c3f2814100e202309549131001038208fd0e1418a8208c32608010fe801384aa92961414018003c055016fe02a8aae95602aca0424a339574⟩,
⟨368,0x6eac4940a804801f40c203b,58,0x1cd106101f41fd407b121c17360a880c001610dfa5538aa683ce0882057454f01dc0c28187c5f48c092abe556c0a08071011800208fd087a10f2385032608010fe41fd002709551414018077c954f272601e02a80b7f01545574ab01565021250a0aba00c01060382062a1296⟩,
⟨382,0x6eac49409003e8184076010,47,0x23c8465888e186c3fcca618da317be557c54b955b0fde5554a36154e285450a4aa683ac079c21e48fd0e1410461fc85bf80aa290652243ab06140fe82004418064c009c255470401dc15c405c003c129600103150aba0060⟩,
⟨349,0xdebec8b58e24a07802640fa06102c0140076008,17,0x15d153c30245bf86140fe82004418064c009c2554704129603b8002062a0060⟩,
⟨349,0x375624a04801f40c203b,30,0x40f88922aaa556caaf815d08820b540bf082215c405c003d000810f247e870a0c541002013894b095500c001e00550109282650d4aba00c0⟩,
⟨368,0x37afa6c1250400152099,12,0x103e2248aaa88791c283150400804e252c2554a099435⟩,
⟨382,0x3757ac712502400fe06102d01600a0032,27,0x2b3854f015f02ca18d431b80081c1021e843c8e1418a8193040087f2009c255494b00601df2510ca33957417d203005bf80aa⟩,
⟨394,0x6f5c4940fd07802a4120070,34,0x7c7889511164570a6714c82988530c64e0da31bb62f7c810155f2ab605c08978cd210f247f88fd0e14104620180270e0818a82554055127d25584a589ee0078⟩,
⟨417,0xdebeb1c4940f905401840b203b,7,0x4b84f009f11c10315094b0060⟩,
⟨349,0x1bab12502400c203b,48,0x2a9a0f38aa704410dfa05f80c00c36175e487c90e07f50c2806845f4955f2ab60504046018a24fa30b80ae88300010382043c91fa1c28315032608010fe801384aa929600c03be403c0b7f01545574ab01565021250a0aba00c0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨192,0xdd58928120061,54,0x1cd05a208822b383190c361fe63224a618c9c1b462a8c5ef81dc2abe30b8aad900d201e06280b80822225e2b8866907e502ba0300a339574001047f88fd0e1410461930403004e12aa0180aa7939300f0382062a12960aa02dfc05515682aba5580ab28109⟩,
⟨349,0x6c8b53624a08003e41e20e805f02800c2051,25,0xecd19e846886e81162237a45fc5338a34021627784ee11fa1c28208c403004e1c1031504aa929600c055949e9155f⟩,
⟨321,0xdeb8928120061,58,0x5cd86c2059212884d58acf09882a7c0af824602ca18d431b815d0c2820380d0814128ce510ca16807a10f421e470a064c10021fc83fa0ef903c601c45050060001020c03f289552aba5580ab281091c1031509df15702ac6557caad808c22622f605bf80aa252c01e002700c0⟩,
⟨368,0x24a0b0036c17c09003081600ae050,42,0x51a0a42262230b48d9120a265e487c61a8a67159c2c5431306350c6e38208fd0e141046193040089551df4559408481e30010315003013be2abe556c0461131252c013803c0bd801802dfc0550141⟩,
⟨382,0x24c06901700a004e006,2,0x10d06c2⟩,
⟨394,0x334424a10482801200660308160048011,33,0x59e20c200b03fa81d024382e6c5d6895523f4385077c807114140180ab015650212002062a15702ac6557caad808c22622f605bf80aa252c01e002700c0⟩,
⟨382,0xd7a892814009003081600ae050,72,0x14f827681078a0c049a12d40e70092093e0b185d98bb4031405f8aa703ac00ac059437e942b27ec50fca2213ed28585138a0e817f28c8518ca31146102e02ba45669548001621e843c864c0fe83be40388a0a00c000203cc88300fca2554aae95602aca382060495702ac6557caad808c22622f605bf80aa252c01e0060080e0212013870a0c54⟩,
⟨382,0x92814009003081600a8050,38,0x77507f51fee48508078aff15462a7c0bf0ab312aa47e870a0823141455a0aae95602aca4f480848d98277c557caad808c226201385ec0b7f0154078c060007800104a580300c54⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<81 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0x1060208040808000fe01f803e807c00f601e803c807700ec01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x190031c06300c50188030c06100c1017e02f805e80bc017602e805c80b8016e02d805a80b4016602c805800af015c02b405600ab015202a005380a6014a029005180a20142028004f809e0138026c04d00990130025c04b00950128024c04900910120023c047008d011602280448088010e02180428084 else (if page<4 then 0x21c04300850108020c041408201030202040007f80fe01fa03f007d80fa01f203e007b80f601ea03cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c9 else 0x2a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301430284050009f813e027a04f009d813a027204e009b8136026a04d00998132026004bc096812c025604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a811302240444088010f))) else (if page<7 then (if page<6 then 0x33606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606240c40187030c06140c20183030406040c0017f02f805ec0bd017902f005dc0bb017502e805cc0b9017102de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0816002be05780ae015a02b205600ab8155 else 0x3ca078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c7038c07140e201c3038407000df81be037a06f00dd81b6036a06d00d981b2036206c00d781ae035a06b00d501a90350069c0d301a50348068c0d101a0033e06780ce819c) else (if page<8 then 0x44e08981128224044608881108220043e087810e821c0436086810c8218042e085810a821304240840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e6 else (if page<9 then 0x4d0099c133026504c8098c131026104c0097c12f025d04b6096812c825804ae095812a825404a609481288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228 else 0x55a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829105200a3c147028d05140a24144028505080a0c14100f405020a0013f827e04fa09f013d827904f009dc13b027504e809cc139027104e009bc137026d04d809ac1350269)))) else (if page<15 then (if page<12 then (if page<11 then 0x5ec0bd417a02f305e20bc017782ee05da0bb017582ea05d00b9c17302e505c80b8817082df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4016782ce05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec0a282ba05720ad415a02b305640ac415802af else 0x67a0cf019d833a06720ce019b833506680ccc1990330065e0cb8196832b06540ca41940327064c0c90191032106400c7c18f031d06380c6c18d0319062e0c5818a831406260c481888310061e0c38186830c06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f7) else (if page<13 then 0x7040dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00db81b6836c06d60da81b4836706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e else (if page<14 then 0x78c0f141e203c307840f041e003bf077c0ef41de03bb07740ee01db83b507680ecc1d902b707620ec01d783ae075a0eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039407260e481c8038f071c0e341c6038b07140e241c40387070c0e141c20383 else 0x81e1038206840c081610282048408080e101820284040806100820003ff07fc0ff01fd83fa07f20fe01fb83f507e80fcc1f883f007de0fb81f683ec07d60f981f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7))) else (if page<17 then (if page<16 then 0x356113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410 else 0x938126424c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08f811ec23d047908f011dc23b047508e811cc239047008de11b8236846b08d411a0098846208c2118022e845b08b4116422c00b108ae115822a845408a611482288450) else (if page<18 then 0x9c2138026f84de09ba137026d04d909b0135c26b04d509a8134c26904d109a0133c26604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a30942128024f849e else (if page<19 then 0xa4c149429205230a441484290051f0a3c147428e051b013a146428c05170516145828a85140a26144828885100a1e1438286850c0a16142828485060a0a141028084ff09fc13f427d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027384e609ca139027184e2 else 0xade15b82b6856c0ad615a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac154c2a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e429c05360a6a14d029985320a6214b8296852c0a5414a42940527))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then 0xb6a16d02d985b20b6216c02d781440b5c16b42d605aa0b5216a02d385a60b4a168c2d105a10b40167c2cf059d0b38166c2cd05990b3016542ca05930b24163c2c7058c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b88570 else 0xc14182430406070c0c181430206030c04180430005ff0bf817e82fc85f80bee17d42f985f20be017bc2f585e90bd017982f285e40bc617842ef85de0bb617682ec85d80bae17542ea05d30ba217402e705cd0b9617282e485c70b8c17142e205c30b8417042e005be0b7a16f02dd85ba0b7216e02db85b6) else (if page<23 then 0xcae195032986520ca21938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286230c44187430e061b0c34186430c06170c2c185430a060f0c1c1834306060b else (if page<24 then 0xd401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34486870d0c1a1434206830d041a04340067f0cfa19f033d86780cee19d833a86740ce619c833886700cde19b8336066b0cd419a433406670ccc199433206630cc4198032f865e0cba196c32d0659 else 0xdc61b8837086e00dbc1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a1))) else (if page<27 then (if page<26 then 0xe521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c50389870f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f30de41bc437806ef0dda1bac37506e90dd01b9c37286e4 else 0xed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ad875a0eb21d603ab87560eaa1d503a987520ea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a) else (if page<28 then 0xf581eac3d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b else (if page<29 then 0xfea1fd03f987f20fe21fc03f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f0804e0fbe1f783ee87dc0fb41f643ec07d70faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d887ae else 0x107c20f441e083b107420e441c0837106c20d441a0833106420c4418082e105820ac4150827104a2090411882210422080046081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b101220204038806100a200840088000ffe1ff83fe87fc0ff61fe83fc07f6)))) else (if page<35 then (if page<32 then (if page<31 then 0x1102220043f887b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f else 0x119c23344660156119423240d0812e1188230845f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d88991130225c44b089311222240447088d111422244440887110a22104418882) else (if page<33 then 0x122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fc23f447e08fa11f223e047b88f611ea23c847888f011de23b447608eb11d423a447408e711ca238c47108e111be237846e88dc11b6236846c88d811ae235846a08d311a4234446808cf else (if page<34 then 0x12ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918 else 0x133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c28984130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3096512c8258c4b1096112be25784ae895c12b625684ac8958))) else (if page<37 then (if page<36 then 0x13ba27704ed89da00c027644ec09d713ac27544ea09d313a427444e809cf139c0a304e689cc139627284e489c8138e27184e289c4138627084e0815b138026fc4df09bd137826ec4dd09b9136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0 else 0x143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de) else (if page<38 then 0x14c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145428a45140a27144c28945120a23144428845100a1f else (if page<39 then 0x15382a6c54d0a9915302a5c54b0a95152804085498a9215222a405478a8e151a05740858a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e817002fc29f053d8a7a14f229e053b8a7614ea29d05398a7214e229bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a61 else 0x15c02b7c56f0adc02282b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b385668acc15962b285648ac8158e2b140be8ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155a2aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d)))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then 0x16502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57a8af415e62bc05768aeb15d42ba45740ae715ca2b905718ae2 else 0x16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b29) else (if page<43 then 0x17502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b89171001d45c38b86028203000848b8417042e045c00b7f16fc2df45be0b7b16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a else (if page<44 then 0x17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba9 else 0x185c30b46160c2a1852309c6130c251848308c6100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb))) else (if page<47 then (if page<46 then 0x18ea31d06398c6f18dc31b06358c6a18d231a06338c6618ca31906318c6218c0317862e8c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f else 0x197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c8118fe31f863e8c7b18f431e463c0c76) else (if page<48 then 0x19fa33f067d8cfa19f233e067b8cf619e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce419c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc6198a33106618cc21982330065f8cbe197a32f065d8cba else (if page<49 then 0x1a8435046a00d3f1a7c34f469e0d3b1a7434e069b8d361a6834cc6990d301a5e34b86960d2b1a5434a46940d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe else 0x1b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791aee35d46ba0d731ae435bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d43)))) else (if page<55 then (if page<52 then (if page<51 then 0x1b9e37386e68dcc1b9637286e48dc71b8c37146e20dc11b8036f86de8dbc1b7636e46dc0db71b6c36d46da0db31b6436c46d80daf1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a362c6c50d89 else 0x1c2238407078e0e1c1a38307058e0a1c1238207038e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd0) else (if page<53 then 0x1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307250e481c8e39187228e431c8439047200e3f1c7c38f471e0e3b1c7438e071b8e351c6838cc7190e311c6038bc7170e2b1c5438a47140e271c4c38947118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e12 else (if page<54 then 0x1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d143a247440e871d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a else 0x1dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec81d8e3b187628ec41d863b087608ebf1d783aec75d0eb91d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c))) else (if page<57 then (if page<56 then 0x1e523ca07938f221e42041c78f0f1d1e383c6c78d0f191e303c5c78b0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1df83bec77d0ef900f03be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bac77500aa1dd23ba07738ee51dc83b8c7710ee1 else 0x1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a) else (if page<58 then 0x1f5c3eb47d60fab1f543ea47d40fa71f4a3e907d18fa21f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6a else (if page<59 then 0x1fea3fd07f90ff11fe03fb87f68fec1fd63fa87f48fe81fce3f987f28fe31fc43f847f00fde1fba3f707ed8fda1fb23f607eb8fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c1570fca1f923f207e38fc61f8604347e08fc01f7e3ef87de8fbc1f763ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf else 0x207a40f081d903a207240e081b9035206840c88189030205e40b8816902a205240a0813902320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffa1ff23fe07fb8ff6))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then 0x210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106c20d641a8834906820ce4198832906420c64188830906020be417482e105b20b4416082b905620aa4150829905220a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e else 0x218a431086110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c851109f213a427084d909a2132426084b9096212a4250849909221224240847108d2118422c84510892110421c84310852108420c8411081) else (if page<63 then 0x2210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434486810cf219c433486610cb2192432086390c6 else (if page<64 then 0x229445248a41147228c45148a211432284450489f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c8851109 else 0x231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b))) else (if page<67 then (if page<66 then 0x239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b2236246c08d791ae235a46b00dd11aa235246a08d391a6234a46908d191a2234246808cf919e233a466c8cd11992330465c8cb11952328464c8c911912320463c8c6918c else 0x242c485490a121324244844908120f241c4834906120b241248209039206240a48048ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ed23d847ac8f511e923d047948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf) else (if page<68 then 0x24ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217 else (if page<69 then 0x25304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924ce4998932126324c44984930125f24bc497492e125b24b4496492c1257 else 0x25b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d1299)))) else (if page<75 then (if page<72 then (if page<71 then 0x262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc80e412f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d9 else 0x26ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318) else (if page<73 then 0x27344e649cc1397272c4e549ca139327244e449c8138f271c4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac9358 else (if page<74 then 0x27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b else 0x28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc))) else (if page<78 then (if page<76 then 0x28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c else (if page<77 then 0x293a5270a4d949a29325260a4b9496292a5250a4994922922523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d else 0x29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e)) else (if page<79 then 0x2a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e4a7c14f729ec53d4a7a14f329e453c4a7814ef29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de else (if page<80 then 0x2ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a92551caa315452a88550caa115412a8054f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a909520 else 0x55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab19562))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 19, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5139) : wantedMask i=outRhs i := by
  by_cases hh40 : i<2560
  · by_cases hh20 : i<1280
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
        · by_cases hh17 : i<1088
          · by_cases hh16 : i<1024
            · have h := outPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := outPg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
          · by_cases hh18 : i<1152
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
    · by_cases hh30 : i<1920
      · by_cases hh25 : i<1600
        · by_cases hh22 : i<1408
          · by_cases hh21 : i<1344
            · have h := outPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
          · by_cases hh23 : i<1472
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
        · by_cases hh27 : i<1728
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
      · by_cases hh35 : i<2240
        · by_cases hh32 : i<2048
          · by_cases hh31 : i<1984
            · have h := outPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
            · by_cases hh39 : i<2496
              · have h := outPg2432 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := outPg2496 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
  · by_cases hh60 : i<3840
    · by_cases hh50 : i<3200
      · by_cases hh45 : i<2880
        · by_cases hh42 : i<2688
          · by_cases hh41 : i<2624
            · have h := outPg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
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
            · by_cases hh49 : i<3136
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
      · by_cases hh55 : i<3520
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
            · by_cases hh54 : i<3456
              · have h := outPg3392 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := outPg3456 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
        · by_cases hh57 : i<3648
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
    · by_cases hh70 : i<4480
      · by_cases hh65 : i<4160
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
            · by_cases hh64 : i<4096
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg4096 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
        · by_cases hh67 : i<4288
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
      · by_cases hh75 : i<4800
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
            · by_cases hh74 : i<4736
              · have h := outPg4672 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg4736 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5493, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank76650) j)) : ∀ i<5139, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
