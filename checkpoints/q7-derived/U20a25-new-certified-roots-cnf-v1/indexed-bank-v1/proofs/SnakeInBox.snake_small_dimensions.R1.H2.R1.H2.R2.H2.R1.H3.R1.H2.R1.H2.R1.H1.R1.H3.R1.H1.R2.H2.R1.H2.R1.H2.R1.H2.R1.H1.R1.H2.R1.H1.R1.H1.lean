import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<81 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x28d432eac02eb064238080f111f0b0304862f8602d3019012011b0908100a03019c31e128561107020f08210a0401c0201807040302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c008241804033782010603c00829130403019d5b2eab02bb552b4020080501c1021d030501c3041910040402bc30b502ec2c6e062a0c040f0a03019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b080304872f8503e5162009070708090304872f8503da08280908100702060b03048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c0303060902432eac02b301c02f100c05080203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf01a20d2505053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03012eef02ea40019104022eef03aa0801890c050101c0201c030905010402040300,583) else (0x3db2fb103a310542018070233815001901c03110602110e050c140b0d070230a40482020601b433fb01b629120e150808022ed41b02bb557208111f08031b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080106010102bd32a52060610607051d0f0a0333d973450107071f0702019d5b30e601801f280f0a1001150b0233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133d42018030301ca31fc10080187050233c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e07032c5b32ff01e007070a070431b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f0603049d2ebc03ee100f21071907210a0201c0300f031e050236ef03211304091c0702318a018040200404318a0180411f1805032d02a530e62f1008396008042eea1b02bb166a4020070430e601802f141d1018070203b1030809270503378a042503041404081d0705032eab028b3001804f0908100804019d0c40030d03150702048631d95040130c0809070a03091303050f00,547)) else (if page<3 then (0x1b532f4060c01910c0f1102160a022d02a5318601830434200704018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b032f8502bb01c106040501c00304190404019c2f8503a340180f1110080301c0011f010f050302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e8200204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030c050204862d31ac421b03422d0804019d30d35601a8011830070501b502d132b6360f1f0e0e0a090201c11628030332c202e901bd02260503028f2d33c60c0401a10604378a09200b040333b101b7071921050401c020020501c11f18030436977309030908010f07090301e1180608040231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c090101c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f100c050208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b142107050700,530) else (if page<4 then (0x37820c2c020214060102a5328804082f2029070201b401b501b42eef03950e1027092711180c0231884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a060201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a0236da0107038c182904061e060231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c3006022f8502b30180402027060236e605300f040336eb2b11031c050202a3301e02221d2848080333fa482a1d31083707032c0101b432a501806707052c09032f8502a3381006241d2910170a0434e807112004035a33de200188040434a601b730030401c02718030304862f86038b0a600d091708035b019d329b7c040431f12a562611050301b5019d32df38030e060301b402d22f8602db28080a4e38090432c6680a4f37050402e9019d172eef038b0a460f31090433fa721d310830060402e8019e3291060476060a080401c03008030401c1300707040336f22d0b04180c050700,608) else (0x318a018040200f091b070133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c030502601f060317220218080133d160100309062f0702019d31d3018d09010618120e0e160b0101e0130c032d050232fd28580f2005032008781f040301b7180828040232c63740492805032e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080201b532f40801883f05032c02d12f8602832001b7090718200a032d33fb01b7030533fb4202733018060330a302f043082810200f080301c001200e04035b33f93801c004042d35ae45030401c038020401b72819030435b235040807050301c039020401f1070106040301b22317030401c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a20030401b718020533b101be11030501c00f12030431a27a060838200117080302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c001162206050204872f8503ea0c38050336f60c14240403028e34e80722180304070231d95d2a09120d20070401a5130c11040a06070e0214050c00,553)))) else (if page<7 then (if page<6 then (0x31b8018002052eef02b33d4304052eef02b35d2337092f07022c0101b432a5018067070505270a02019d2f8602d337070921202709032f8502d308193f050501b501e46e2f8502eb090f30301f0a0331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005025b02e72eef02a338352350080302d3083523420e1f07021f014028040401e32c01cb31a82c0c300f2a16300b032f8502b301804017050331d908287215050301b7010535ab7d102808180602029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f0502019d17712dfe02a301982930080301c11e020401ef1a0807120e060201da071f0304030702021b050401d6030710080719070332c760020532c530300187040432fd28580827050433df01f8020534e951020634d43801a7030501c01f020501885b34ed0208070811080330fc019008292f050435823801a708090504048631d97b0c370208070302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33d901f0080724060220010232a96e0c0904020801020420020136da28020636fa081904060e1f0701019d5b30e672020c2f1808071a0b024330df7a064021060331850185241802021c0401170a0231e628100b0419060331e643040c0d0503019d5b30e672020c2f180f0a100b025b028d432eac02b30180370b2d091b050c00,602) else (0x35a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060101e001b43192473907082830090233d2303720040234a2200840381f0602318a0180083817050201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b0801019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114009032eef02b33d4308382033080131b87a060859050201f92f8503b3372a050231b86f0b0e1f31093208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a9303008187808025b30fc02a352022c103038090201f730cf018010313706022f853f02fc03053192740c2f180503030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060330cf02a3300818300f391f110a0231f32070082b050101805b150c030917070236e6240c14040236da301d0328050101f72f8502d318093f06032f8502d308190f306f07025b01f72f8502b33e423738080201b5019d2f8603b3271632070231b8018008382f24050700,580)) else (if page<8 then (0x2e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e0141050132f32112061a10056328090101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a01019d020849040301c020100f040201c0201e030301e0100e010905012c040802051d04070101b1020e020d053c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c30501300805130f019406012d30fc02b3423e019306012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d540450c0f5c060132f326020c67050332d47010370953060102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050236da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090136da15020436e303090318050236e6090310040336e3130903084806012d34aa0401830128060236da0105038c0c0c1c44050600,528) else (if page<9 then (0x1c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06011b02bb186027084018080230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e0702019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f080333fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201c0211707040301c01722060f0208070002a301c11e19072206013e01030e0103060220030101c0032c03041001e1070709071207013001021001021e0103060210030101c02018030401e10e0907050d06013801020801020e02080301300103101002030133fe1903050741060231a930019030080721070231d802d10188011c0c3011080201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b07060202d2192007041306031009020423050602eb20100806010181060800,546) else (0x1c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b035b33ae270201af050433ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e040336a10108634f290705090603019d31e10a1e582f0a0608090301a70e2311040401c030020501c12f0205019f0e2c030533d50c06018028050534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060201e333c620217f050533ce1107090117061f0212461107090e0235ab021c29371807060b15040e0c04192603020c0505019d319118680a373e070a070504180d0102eb33ac0a75070a07050401170b01019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a073007022c015a30fd03e909081522090204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c0333d0180801a1040401f72eac02b301c02018060332f004aa0d070907060201c01724041105012f854702ec40140c14070332f003f33803075a03a42d04080705100802318a01804020180c0602318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b907390402050c080800,617))))) else (if page<15 then (if page<12 then (if page<11 then (0x1c03305070402028e34e8020635af019b09030536fb041724040f06014330df7a064f1101170c090201c12e0907040301e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f107010605050301f00807030213060201b70c1e1e08070a07000180010103ad020408474006012d31f11302b4110f121806080a5e0c0340021e03011030020220200202380810030140020e0301380802014002060301328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070101f81731fa181012250950090130a403cb0f1018050261480c0305073507420f0f0b0233bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060201b501b530a303ce1b111512080202d231b850303707041e0f090201b5019d31e17e38030e070201a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c03008050334a807010801b2050401c031070721080600,493) else (0x34b875018b030536da0106038f0c41030436da113c030436eb010603a50106039d300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070133fa0920051b150602048931e1020604872d31b6045c4106032d30db1f1c04019c210c080235ea045c0305019f1c41030401c01b21030433ad01bb25030501c0201c03040301e11b0102090502048731e304253741080408090130df03d1040807150305080101c020100f03020c0700100b02002c01b532c53828081847084f0a0132dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e02052d5b2d33aa02019e08020f0f0a02039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f1207071f06013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e33807100502338f180191030401b7181217040332f004b7020534a80709031d0199060536ef380709070f0a0700,503)) else (if page<13 then (0x2f8502cc0231330201860702201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e0109060202b770040a0103060702018060100f050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060101c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020108180201318a6120105e0913070140010320010304020e0301043c0202202002023001031010040301240c0f0312050301c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c030906022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c180c0c00,452) else (if page<14 then (0x30a302cb0e013018101208022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a030202ea20203004022eac03ad022b040202ea202011040303ad020c1f61050131ba1f030204211e080a27500b012eef02ea404604022eef03aa083e4b050101e01f0302043806011b0f08693005012eef03aa085e2b050132ae01801f081948060332ae01802808103f090820090101c0300f03021c060102bc3193018f700402049d2ef003a9093c041d12080231e043121e2e11190701019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c03f03020418060101b402e92eef02d21806244f2e1105140c0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06012eef02ea4003032eef038a200189040231b10878030202a52dfe03a22071050231db40026f04022eef03aa1b030330a302f32f090c0e6e0702019d32e1300f03020b0908022eda03ae0180030301c0201f05040301c03f020501e01f02051a0619030204081008000180010104a05002016020400301018001032001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c060841370906010404080f0400,491) else (0x31d8724d0908050232e9018801211d1356070331922f431e111f38070302eb019c2f850395460f31070302e801b52eef02d21110013e1226200b0404861731c121011c0520361f11070c02049d31c90a0f0121097e06180a0136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030320200202200103101010030101b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e09380c022d01f72f8501eb01e01f09092f090233e9601f03112d060230a1028b01c03f07021807026e2f8502bb685820060302a5328604480f090810080233fe210f18040302e9019d32e009181611070303996e2eea1b02eb700f2a0707090f0c0140010320020e030132d05c643e0d050130df03d10408070c060236eb3c030907050220040c030101e00718032d05022eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b03034001032008020230e36e01986a040a1068500903019d5a2eac02bb019f21161a080302e902019c2f8503f51f0e09070902120e0a18060806012eac03b357200907060101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea20200191050132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d90a180719171277100a00,581)))) else (if page<17 then (if page<16 then (0x2d31cf01db0c091201680803020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132c51b02ce7c10201030080102bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c0301049d31c2200121018d0602049d31e2020602ea019d31d8071901211d7009022f8502b36120105e0602048731d82001211d29470802049d31c12101211d3937080233fe10201804022f071226041d121f0826110b0202e9019d32ec2b030e060234e9010331b7018f0203400103100103019d3397020432910186090818110600,458) else (0x1c1021d1e040301bd12110f0f0109070101c0201e010504060134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c01060399010603950106039018040311050236e3130903080930070136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c01060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0101862d30d002a32f11100807212b0903151b0908110332ac245c5f081a070107100c0b0101bb061f011b03060201b55b30fd03f01f17050209090136e3390314040303953804021209070701028e34cc1c07162b060231a7697720100502402817050518060301c0200117010605070101c020180703021407000180010102bc019d2f8703ba7f050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d1040110600,495)) else (if page<18 then (0x33cd10020332a008110751050202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d230401019d2f86028b01a808103f09200901019d2f8603a307700502019d329118106705022eac03a3102740050233c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d011731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a31708611006013288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030020104a82802014331d90661040238082003010180041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a2010603970106038f180601113006014331c7018040380606070201804d022f0404018040380601051c070101804038071105020180403e0305018078020601c0380601050c10070136f02907050207050e160900,461) else (if page<19 then (0x31b801b70c1d0f050230a402db01c0030335bc03072a0710060132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060203826840030230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070232e76818601f1101022d090203f02eef02db0f111f094e01180a0301c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f0908100a022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f1113050240010320040403010180601f060b35021908002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c0201803166f070133d6126e03012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101f80703023c050132c6681810301f31070101e51a020301f807113004013381285828180500,518) else (0x18732bb0180146b09020204300a0230fa01802503183f061b08020180403f060318060201807f06030810050701403c020220200202601c02023e01031e02020233e961021c113001040801403e02020180601f030608330702600103201e02023c01031c0402027c01031c020203014331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d43503210401038b3c0309181a060033ac01a702010180010134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140050108023e030108043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030134c2087803030851271f2805012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a06022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e111707012c018730d002b327190f081118080932101c0f0202e902a531b108282e1107021010190300,436)))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then (0x35af7c0606084f060134e801031c0440030103f0010204023e030120010304083803015b30fd01ea02880206330701200103041002020808300301038c0b060605202407014001020420020133cd7c010b08301f0701018040013e0a07130701101002012020040301018061021c03063803080104ac0102338f6030072a0502038d02420418021d0700328601022d31db018003012ef102d92018077d060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040103980105038d3c03111005012f8504ad02022eef0390019d030230a3039f1b02710502019d172ffa01c03f0908106022021c0c00202002021c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc030918210502402002020420020101fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e30051b0700,442) else (0x35aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050402a532860408400f09070335b03b450a300505359815019b030601c31c20030605030180403f05040401807f020602a601cf30030204080702019d319101804049050335ad0201bb030402ed30c0020282040203313f400a042f85028b01c03f0a071007010180403f0504090f0701019d319101804044040c0c080130cd0199100f300a0e07020180403f140409060130a3028b0198283f090808080901019d31d318267f0a070702070a010a760a3709152009011106200c000180010135d81e384704031e0240030120010302083803012001030210020208083003013e0220030134e8437e0a080d23070201fe01090522111f0701400103020818030132ee10317f050c060235ad019d200504081107011b01cd01ff0c271d060202100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fb3018d01cf020f130c09080330c001cf111f0504016908012ef002ae7b081c1c43070101e01f020501fe0105040830060133ac067d1f040101fe0105040810060134b1100f1e040001801d0200,517)) else (if page<23 then (0x2eef03bb2f030320202003010701090e02170181070202b126190908700602019d31d1180e2a072101471f0a014004020202021c03010180010340100202020e0202040c0202080810030102eb33ac0604360a3806080f0a0113381070040233840847090847190721090002e9019d3291181018600701019d319101801828015f07012d32bb6f2008491f070302860180600f10063b0701018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f090133e9600f100404018732bb6719280807090f090107010f0f0910030180601f03060b06025b32e7018060011e09080309020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b08010180601f0a080606025b32e70180601f1202042909010180400b34031e0601019d319101801828441c0701318a018708022f200602432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7601f06031a030912090130a102bb01802f18050330e601804304190502019d31910180404205030180403f030e050201f72eac028b018040480810200900,636) else (if page<24 then (0x8040321019b05022d34a107111020018f07023c010204042503002d3298029c2020390c24080236da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b402e92eef02d20810062426680a0201b70a260a040302bc019d31a9380a01ac030e080231c2027701051c1d11080301b70a300707050234c90f053408010605080101c030080703022407000180010132b801037131b102032eef02f04303032eef039023086f0501270414180a66060133ac5f0202400848030232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020428082f030210280202400315180307060332f5073208080709071101260b0225400201020e0202040c0202080830030131d702f21e7a04022f8503b302032eef02f04303032eef039023030332860104329c01052eac03ad0204570502712dfe03bb030332860104329c020c03032eef03b302040204084f04022f850104432eac03ea030330a3039a08482020210700,447) else (0x20703023c05015a33a026182f1029070101cb30a901c0032e303f070201f8072103020903021c20050132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0133977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff10018303037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002010207051c2105012020020101fe0118092017060140400202780810030104b4010240010308040c03014001021001023008020202080201300e02022d01b530cf5f01dd09011706240f580c03380103020836044405050280080a0f01070307190f082d04360e030801f7021f0827060308060227040036e1050a180623060136e1010603a20106038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e250200,435)))) else (if page<27 then (if page<26 then (0x1b432ee1010018711060236d30c20030101e334d70703021c1f0701319c435f030208100201020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050201f81731fa28082f0828080230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f0709080501029033cd07021048111628190a022d34a30711101a070529024f08070d01100206030101b42eef028b651b401f34080233d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b147040431c401c3350a1e050231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013488010434aa073119215f060133c6225e030101f80703023c280600,453) else (0x32fa02080b040131fb430c3a070406013490010201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c080032f5010402010320010231d8010502160a01ae04010180010131d7010502203f6f040101e333e60a0e0928016e080120172f680401203e12030202ea019d2ee902e6110f30090f080a03200106160a0e31070a5e07012e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c030101b52eef02b317081e020375090202e901b42eef02d21e053e181f0902019d172ed41b02bb01800a07021c380b012d35b8020301e334de020334860103358c010433d7018702030101b5019c2f8502db10064a27090335b10104039709020308200202021e0202041c20290400,430)) else (if page<28 then (0x1f72f9748585f03060f092a0550090d0235ad023c7f030606020180403f03020408070131f32071030235aa080801b0040335ad023c7f0403018041023c04030e0901090e0f0a07300900018001010e02400301020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d77808701804171d012f0a003390010232d301024332d102024332cf0180030101fe01091820050134ab040f0301338a01044532c70878082e0600018001010c0440030110010304083803011001030420020231d504781a0514200701400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d339002080b2c0600,389) else (if page<29 then (0x34ac350505174817100801018001030e161a020e0501018001034004020202020c030101b55b33e71f0505172102250413060a0e0133ac0104019d3291020431fb186e03023291183737040235b20816324e20060233c40104019d32a90204329367020333c6184f0303019d32e0020432ca3007090401400808310400049a010131bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c0a01860601018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f04022f85028b01a818013e060231a9301010012f08071221250b0201ff030607110f060230e601802f14040811070101f730e1019f0838110f092e0a300b00,543) else (0xa0b05020201070307060603060b06030c09012714161601338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b00018001014201014001010a010101a5080201780804030103d6010303d3010303cb040333040003ad041d0309050101804f20030501805f10090601053208000180010131d802c908420e7806012fa002ba3505050e096f080131d70390130f68050133c4185f03012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303902b030330a303a3020418181f03023291101018040233c6221540040110043c03011008020202060202040438030130a303bb1f162a050131bb1d038b1f040302d231da350505174827080110200202021e20030101ea01807f0603081f0701039073170301039001031f067a030203d931e14867040230a303a3224504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f03031030020230a303a34d1a10310600,469))))) else (if page<35 then (if page<32 then (if page<31 then (0x1fe01110d0a19060201fe011117081107070135a4020b013604060130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c3040878050133b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a080101ff111020360500,556) else (0x30a301042eac03ad026104012eef02ea401056050101b501b530a302cd0408513f26090102bb2eef02eb0180040231d702f24039250501029030fd02d15147081e0701338d03e9060b1505016a021405040135aa1030410a1820070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e67030202f03310570805010439020032c401800f10021f30070130a102b30180083820060131b8018008391f050103f17130cd3c1818103f09380a00018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140100202040c70030128019828170a07100304620a0140010308200202041c600301071a210707234f0701081030030132ae651b18281f2a070108200202101020030101fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d07370b00,502)) else (if page<33 then (0x31ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df2907114809011f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060232ee0e01291f1112070240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b070105650214040131d8074a0f122718084009000180010102043c0301040c300301019d329b096c040230a103a202660402023e023f040001fe01050408050201fe010c0530050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a3291041040050138010103ad2d32842410085007023c0402014002023d040035af7c06030401fc0303060830060101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc031113041906012eef028b018523183f060201ff110b050714053c0800348301012f850102432eac049003012eef02f001a0030101800101328d02713b0400,536) else (if page<34 then (0x18830cf02db183f390603104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b3102009050301c03f020601df20030204087007013302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b6509010d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f0902041e1a18040301fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f9262002180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30a901c02e11091848400900,524) else (0x18001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a4632080220010208010204100201701008030110100202100c020218080202080404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140200202021e600301028f33c90e6f040203060a0937284007015b34b60864023e060103105f04040202023c030135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070103d931d95047040235ab027b030335d80677030331cd02830816401a200702021e0202041c02021010020232f330660520050134b2101769040201b630a102db180f30391f080101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a0501318a0180083804023384500828122e170701318a0180082f040334cc03190c040201ff110b050714060103880c11030d13060135af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c0101890187339a050a12140b420f17100c022f8502b30180400f08060134b21001801807410600,488)))) else (if page<37 then (if page<36 then (0x20010310040202020204030132cd0180600d0a07060149090004820101018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b020302ad12020c2105021b10116f040135c1010301b530bd02c7030332f4104061040132f91b3203021b10225e0401338c08020334c6010401b501053393010432f41f020409160140040232ef07110e020837070234a9010533a1063c1e0402338e410751040131a50401d10b10123e070231dc01e107031e40060131a701e00e0a37120602338e092807090f06032f32fc090e22081007080a0a0201b5338c290807090f03073f0a0102db160140272a060140370228040101f80105020703021c050101b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800,421) else (0x1f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a1404012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050101f00c03030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020332f5010431d90801870302019d31d9503f040234aa50221d040233cf06027e0905022d35b0020333fe010333cf010432f50187020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037030433ce191f192126070110090108020e030132c6681810300f06030804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f080333c80e0109382a2507031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206490400,464)) else (if page<38 then (0x1e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b093503400801018633a320080711080722090231cf01e01e06013806032d339b010e090d0b031d1f0a0b0201e0100e0146050301f00e01054102390701020c090a0f0247384e090003b20102039a01021c01030c040180030110027e030120010310087803012001031040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c0410030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c45080130023e018c0311030409020d3d0c0202b510020d0918100c44090102c1010801f510020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d30404c0b00,494) else (if page<39 then (0x3a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406002d30d11a13029d0e0109019709010180010110021e03011004020202021c030110080202040418030133a304670302018730d102ca0708092a1e0803018730d102d108351c3f070233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c03012008020202060202040408030101d7181003020351070001f00f0302041806010180601f03020408070101ea01851d2e2f090107080103aa102f09040450070003af010210100180030120010310047c0301200103100103020878030120404003010e0220030110010302081803011e021003012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231f801072d31cd01e0100e0a060301e0100e010938404e0800,401) else (0x30a4038330370805012002060301200404030101b533a567070159060031d802ca0e010a1703111c48580b0034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104011c01010810100301180741370a05011e020803010401011e0102060257030001e333cf01a20301349c01022d33f101800301028f33d27926040135e818361c04015a2d33cf6b040756070001800101082002011e01011010020103db2eea02e508081150111e09022eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c010204040201018701b333ac090c04080601420a1c09030e0102550200349e01022d33f502022d33f3020233f30201800301070c0312040101e134e411030103940104038d071110040134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040331c202c419212d0402540800,427))))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then (0x5b01f731de0110212707045b31e701f00f09040407090f090d02080a0f0201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234b1130617210f0b070234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0134c2010333e76d020234f0066713040132eb0e32510402319902be1811380a17070201ff03020c040233de096e021060060001800101040418030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e080001800101181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c09011801012eac03a3102716050135af7c0f0c0a05011c0402011e025b03002d31a803f10301349d01022d349b02022d34990180030101b401b432ef060107120404041a031b03080a2d1101349501042f3493067a065a060001800101381850590400,522) else (0x34a30711070302040819570a013801032117184904015832f6110e02171948080101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005035b31e746019a031c06090199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040202b0030418070208070401e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108016b4001bf060308102808300a011f03020c121e0109082e0a011f0302043807030e28090133e7010433ce07121f3a050238182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f080302d131e017110f1f06045b33d617110f0a1507045b33d6100711200e070418070612190709050a0903011e0a0737050428080a27600500,600)) else (if page<43 then (0xe01010801020c040803010c01020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c20198020102ea0180020131d6038267030130fe02d208161a60060102bd019d31d33e1810370701338d010332e1010331d903ba2f030132ba20020132ac018018281f050102021c030102e9019d329118370502280102020e0202040c1061040034c001023497010233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd12018004013395010333d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c10086906016b01ff0603080f6107010810170960600600,367) else (if page<44 then (0x1e30103018833d7020234a90802022d358b0203018934af0203018833d502018004015b34ba79030134af020a0274050131c21f0169040135c1010335b1010433ce1002035d31f102be094005025d34b8202004025c31d701f00e061c200739090102ff30cf091006200a070907290b0131bb1b02ca0927103021080135ba6020030101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e0301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b20848030235b20104019d31d93003032e01e033ac03040328203f040131d908483609050132fa2b57030231d602d30828071040070202d12f8502d3080f084028080901100404690400018001010c010133d901800903010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a000180010101e333de404404010810650300,428) else (0x35af01022d35ad0180030133af01fc0d261140060133af01fc0d1244050231a22901fc1f0704023721090135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a0003840102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a204605017c02027b04001b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34bb027104012e35a2670301349e01032f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b10940377205000180010132f620402804012e01b42eef02bb170719490a150a0135ad027b10040102020c03012eab02f012400f09710700358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b10180700400,406)))) else (if page<47 then (if page<46 then (0x6a01e13f090406019d2f8602cb260a0f070208100a0401c00f120f0f05030401dc010f0405019d30c10401d20a040c040b090301c8070a160a150604309a02b31007201a0605272a1c45019808020617041c03170d0502ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca2117190404029f3807050418080509090212200601060b060302b61e122108060602550401d205051404070438050b020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103c4010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e0220060233c7070819011f32070135aa01020c0918202a08012eef039d022604012eef02da400804023386270406070723070101c038060121050102cb26190908101a070101c02018071105012ef002cb2619091806031c110803052d34da120707090f07022eef02d91a2f0907080b080101c020100f09050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072102018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c00,512) else (0x550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201990711100f050402b00109019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f0208072107022f8501b301c0172805030199070729111f060332f6080910080304121e09035b32af019f1f3a050402ac07180238050401b70a020501c00137030401cf0108019f1802201805045b32af01b7072317060401c90117180a06011106070a0301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b516a018f10303008031b02b2040105021a0f1102250b032f851a02e10f111f0603018d01c003130a07021608032f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d0505019d30c101c0030c070a100f090101870c00,528)) else (if page<48 then (0x819010e0f1f060432fb11060a16110e070401830201be140c030e090502080b021001d010080a07063107090201a71a090633050a070102f5090808010e0905031f0a030a080602080709081a020309090d0138010220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404330c0a0e090f06032f8502d9220315080a060806200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0020731ff01d010100803060401e010090204410101870800,475) else (if page<49 then (0x31e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050638019f09100f050501c1010610090603052f8501bb01c304190504018d0401c308040d1007036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e704031104040707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b70711071130060332900104380104170104080104280103201d020402cb0c19052205035b319602d00702201f070331cf030e1008021e011e090301af121f17040301f72ff001f00f09010e18090f0a0302ac2237030402d9082003050708090729050609100f11081006045b34b01702200f060502e1200709070503100f39030412200703040b1d100106050302d90804200c0403080a01870a00,501) else (0x1c0210e030402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e501063e010601ff030e0b2a0506301202063807020606070709040301c0330507040201b7182a030312061a10060502030e10010e0f060402b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e270108182106020711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401c02018030401e10e0907040301d007021e021d02050d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c2004035b32f901b7390f050301b709310e040301c0013703042f8502d911181907180a01870900,445))))) else (if page<55 then (if page<52 then (if page<51 then (0x3e01030e0103060220030102ba0509011829060202ba0503071e23060202b10e0a1e12110602080d100f2005032d32f901df030501af3002050a0e0208071907031f090101c0300807051d060102ba1509011127060201c0350a050c07060201c00f1107170503019d2f872d5d01c048081001180a010c10030503042c1608012d31f00c08029d010f070b06010707090f090d14120101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c070804300602029e1e0a0e121e06022f8502d90109073806031a02b106120703021320090302c910111e040333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e02080705050910010a041106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061217060301b0071831040401b70107019801a618022f09071201870900,490) else (0x1e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e8010302e920020234b11a173a04012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060202d22f8502da10181808070201a80705020a020e28080302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f02080903070402a5030701c107073b04040a0e0208071206047501a9172a07070707022d32f901b7390b042207013488010333d038020334aa0731030307020f1907192107012001023010020238010308082001870400,477)) else (if page<53 then (0x2b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906042f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f030402b4102807090711070102c9102f030502c42807030d050334ff0d1241040401c0380204180708042907030e0801380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e0180703020c060101d70910030501e007090f033506022d2501f8070702080f0231150b022fd81b2702a303050817201a0a03019101ac142803050f07022d02a4500a0e050201c3041910030c0602018d0401bc04120a04100b0902018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a09020283111e0f0109060302d7021e2103050907010801d80808080a050336080a01019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090f0c0301c1021d13040401c1022d030530f92d031d030d030c080304019b04081c1914070404019f3d1004050401dc040c040b060301d6070d130a1506040401af2d040c050a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a001c03c3020101eb0e0a06010707070201d709030d0b044201870800,578) else (if page<54 then (0x200103100202018d040001e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c0700080840030108043c030138082003010804020202021c030120100202380810030140040c03010838020220010308180202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c01880700,445) else (0x1c01f110f051d060101fe01091b040220010302040c0301040408030120200202201e0202319601f0080718050230010310100202300103100e02030101c020100e01018f060001b001e0100f040401b001e01e030501b001f0020601e0100e01050438070102b510290e012106014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602af30020502b80a290e010918070130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a17010906021902f3041a01030608080101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c0202201c020230100202300103100c020202bf0409131112050504090101c0201c030201c0300c030401400202018d0400,399)))) else (if page<57 then (if page<56 then (0x202002022010020202a40f05042c0f090310090101d009100305029107090f1910060201e330fd03a1090f05012f861902b10304019d2f872d5d01c05011070240010320020e030101c03f03060813060202c03c03090705024001032004020201c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a09011018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d90818081007060202060202019f303003030404020202b81f021e1f050332fa1206020f0f11090502080b0129045d01c00702054911070a0130cf02c60e0f0e031305080101bb14111f090301910700369801013590010102d268020101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d1007090a0103b2010201c0201f09040201c03f020501e01f03020408019007001e0240030110043c03014001021001020220018f0300,467) else (0x7052b29040302cd1721030301ab110722040402d9010502d5010501e9010501c5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c090808035b30fc6b46019a031c09040416290c0132cd0103018731ca4003022020020230a1010401f72eac038a03033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020430a31a02f0070920060101f0030c091b1d1f070140021e030140041c030101ff090310251b0601319802c9270303080403210318060231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d3297020402f70908030233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a201001910600,399)) else (if page<58 then (0x2af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0102b7031807112d060201b70c020501c0031d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c841020302dd010402d9010402d4010402d1010402cd3804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060102d90f121e0501940600,426) else (if page<59 then (0x201023801f807111f11011e080110010232ef07090f072908070202c9100f190710060101c03f0302040f060102af28020602cc041904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12170402018b01c02602171110070202d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e920180304050131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e018020401e51307030301f8050211040202bf020407030e060201e01f020501f80703020c30060133ac2802015b01f72f8502f52e10060102d2500709040102be37040606040c070202ae37041408050201c0201f0302040198070020010208010202400201103002012001030204040301201e020238080202180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2180601113001960700,443) else (0x401020220020133ca020c090d03201d08010818020102de0e0511040101b907190719060601202002023e01031e02040301202002022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402030101fc030908300502019f5d020301c0201c0201019b060003b1019a020001f80703021348060101895a33d7030333cf08020333d4031047040131d101f807050c050302b007070a0e050230f701f80f0b0c41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b010533e6010402ab1107030333d710060140050101ff030e030d3f060120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b5339301100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b06012028020130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d201e01990700,391)))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then (0x18b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f03e020133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080102a4301d0309070601202004030160019c0328280d03070103ac02019d030001e01c03030638060101e01c03030e050201e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020101e1010204110709070231e801e103041e033d07015b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e01110f24060101fc03041e1f21060140010201fc0309182120019b0700,451) else (0x2c8010402bd380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102b8050307170a130d080102b81138030301c0012f01070705070101c0300807030201a4070035b752020120023e030102023c0301200838030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301040c1001a104006b46019a01021c0908161a0a01018b01c31c2003060602018b01c03f060318060101d6019107050c27050c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305021a02b118270404018b01c31c2011070901a008001e0240030102f03c0201200103020838030102a20d130b35050120010302100202080830030101e00502170128060102ea2102023e0220030103901c0201400103020818019f0400,441)) else (if page<63 then (0x2d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a8070008010202400201380810030140010210010202080201300e0202380103080802020806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050302c91f19030302b30a022e0807060201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f804032004011801011401010e010102b00d23100c050102b82b0c090401400102380102040802013c01020404020102bf010302b445020202cd38040301a50500,392) else (if page<64 then (0x2b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d040231d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020331e8010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b0601083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b04110f080102b0010632ab01f807071a21060202c9031c0303080403180412060202b1060502310a060202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f0419080201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a070701a90900,424) else (0xc0440030101fc0303150402100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c010201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d100901019d3290020402e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010840040110010308023e030110010308043c030102bf010501e5020809073006012d32ab01f80106212f01a90800,377)))) else (if page<67 then (if page<66 then (0x1ff03020418050201f00f020501f906050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a05030c090304060b0602070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d070101f00f0a1806050201f00f0c18041906012801c80f090304090f03160a01030c0903090c0c1408010503050410080f07020c091305030c11070101090503060a0e120e0901030c0903090c140c080101a90e01090714060313029d020801c107070121050413029d0e01091806042d01f00f090117031308020802a90e0109180106080313029d0e0124050432862d01f00e01091b040f0a0a0107030509031804110802018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010140010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040801ae07006f32d201ad0300,488) else (0x31d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d0a0601083802023e010302a607031502190208080101fe0105011b05030501050c07032007080132a701fd0206063501040801400102080202013801f807070a100f11080202b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a0101380804030102f7010302f2010302ee010302eb010302e7010302e3040301b3040010023e030102023c0301100838030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb300709040101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e0504182001b00700,432)) else (if page<68 then (0x1010200301380802010401b9020001e3319702b00a020306022501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c050233b2010532ab010531cf01f80d1b0402319902b10608040332a601fd0c031905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d0601319702b026030502b0071f0202021c070101f80703022b050201f807062a040202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b007110e022101b70700,495) else (if page<69 then (0x1fc03180414050201ff0c1c080c01c10600038a010101ff0302040830060101ff03020418050201ff03020c102001c0070002043c030102f0010202080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f70103432eac0390030102f520080e040101fc0102110729060201fc01022107190101bb08002d2ff4039103014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e2001b90400,467) else (0x10010208010202200201200102080102021002011e0208030110100202100e020208080202080602030101e01002043201c607210208060101c7090001b001e0100e010504070101d709030d0b040301c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c0408030101e00711030201e010080704012002060301100c020208080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc030908101b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff030601f808090e0217060103d92f8602cb0304080c0d01160a0101fc0311130414060101ff040810140c01c10700,364))))) else (if page<75 then (if page<72 then (if page<71 then (0x41c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc0700101004030101f00c030301101002020c0202030101f00e0101cb040001895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b01042d34b00203015a33d6030331e0010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d001045b33ce1f030302b7010502ac010502a40718030330fc02ea070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e005130711050101e0180703020c060101e0100f03020401c8070001f806013001c70500,358) else (0x42002011e0101101002011c040803010601011c010218080202040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e021003012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060102cb030309100302040b09012001030408020202a103180d030801cd0700,344)) else (if page<73 then (0x2ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e1040031c219020101ff030204081001e0070002041c0301020802020404180301039001020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f0030118010101fc030c0c0a01db060030f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001e330fd5201f80f19060101f807030e10050101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f806011110050102b7041b0401d60500082001d50300,383) else (if page<74 then (0x8020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c03010208020204040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110040401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010233cf12020234b10103018934af020302be010302ba010302b7010302b3010302af0c0201e40400,304) else (0x1f4010101ef010101eb010101e302a1020035b8010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d020002020401f9040035b00101358701012d358502012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f704000402060301040401f50300,294)))) else (if page<78 then (if page<76 then (0x1bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d002c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101ce02b7020001e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f802a10200,286) else (if page<77 then (0x19c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c0101019701010194038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb0200019d01010199010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a40101019c0101019702ed020001af010101a8010101a402e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101ac02dd0200,288) else (0x6b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a0101018501017e01017603a7020001900101018c010101870101018301017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200018e01010189010101860397020001a003910200,254))) else (if page<79 then (0x2e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501015901015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007003c10200,222) else (if page<80 then (0x2b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04002f01012701012301011b048102003101012d01012901012501011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901013501012e01012603f702003f01013b01013801013301012f01012b03f102004101013d01013503ef0200,252) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015935c70200,88)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5139 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5139, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3529,0x4940da05f0280120061,31,0x3d506e490e11d823b8885610a81a041da449613fb27fc500c0df000816ca23ec93b0a9924c64ff49fc87651fce44f43960dd715dc2a6854a0dc8⟩,
⟨403,0x9281780a004801840b0050,53,0x193167c4b949709222052a4f64562124526f843147aa073f0f761ee885610a80ed21cf06ec8dd8037c01bc49607710e6021f49fd93fe280633d893b13fd27f21d947f38aee15342a506e4113d1bae2a6c0d5099b11f600206e4875315321cb06810b65⟩,
⟨403,0x4940a004801840b0050,22,0x98304270b42278c4ee0b3e2248064c0d500f31336002067b0b650b701d24396113d10fa23ec6ec8a9b⟩,
⟨231,0x9282c209003081600a0014,32,0x1ce19589590164260a00203dd0d0216ca16e047d873010fa4fec9ff1403163c4ff49fc87651fce2bb854d0a941bae1cb054c8ea31d4e064c89e8dc8⟩,
⟨853,0x24a04e02400c201c,17,0x13ec081014a41aa93ed2470375c67b0b65227a13906e413fb27fc500c54c8a9a⟩,
⟨231,0x24a04801840b0050,43,0x41948dc91f0167c26184ce09f90a7a263429c05a10b462550073813301e00d5475188a80326002067b0b650ed216e03a4887d1bb2500c54c926327fa4fe43b28fe7227a1cb06eb8aee15342a506e40a9b⟩,
⟨403,0x9282c006102d814007601d,19,0x139850512b10b4a1048279053b01e000202dc07490e781cf8396087d0ee233d85b2913d⟩,
⟨1032,0x928380198080036013a099,9,0x7d01d4644f43dd10a81a042d943b4872c⟩,
⟨231,0x12502400c2050,42,0x95b13090824064c0780355081043848a30a16122628040738cf6215842a068105b80e7806f80040b6511f61cc043e93fb27fc500c93b0a9924c64ff49fc87651fce44f43960dd715dc2a6854a0dc8⟩,
⟨403,0x3755ac70f804001e20e8068033c19a0b0,4,0x249247548359082⟩,
⟨1032,0x24a07302400c201d,66,0x2a309ae0a544ac889c0b4625904b1c59f10fb218e059483c9256158849143dd10ac215034086ec8dd8247033d8398087d24ec2a6c32b13ec27d60e1c1f813fb27fc4f0c7711212279e4f140c989861200255047f1403136a039c9318769037c00205b288fb15324ff49fc87651fce2bb854d0a94227a375c3960dc8⟩,
⟨1254,0x92843a0f907883a01ce0cf,8,0x1f42475467e90c5198442a06810b65⟩,
⟨231,0x928120061,33,0x9ad1d463c841aa840809cc4f0c0c9898612a8240047f09b501ce498c9fe93f90eca3f9c57701be1534500c54c8a94227a00205b287690e5823ec6eb8dc8⟩,
⟨231,0x494090,11,0x4fe43b293fd149829380738dd719ec2d9489e872c⟩,
⟨853,0x494060,17,0x13f327d84fe424c93fd0966293867b05b80e5821f449608fb1820039c5b2913d⟩,
⟨1032,0x6d3b645ac812508302c014807c83d01e20e804e81a0076008,30,0x2d289e50ed827b460f805b1eb826b46f90f211a041da42dc07490e7c1cb09fe81a506aa002043e892c11f63040073877119ec2d948a8113d⟩,
⟨488,0x6eab34624a07c83c41d00e605400ec052018,72,0x656158427710c70a924f3c60e13c5278642040f411c8120026d44aa005b0086104823680f408104b9098412b225224ae096412ca258e4b18966016524ac2b10922800b0f7442a068107690b701cf039f074c0e58102454f13ed247033d866386ee02920a9403b11500d1249d8a05140e28024ff40d28355001021f449608fb1820039c5b2913d⟩,
⟨811,0xdd509281f20f1074039c19e0cd,18,0x9e184e603261da439613fd034a0d54004087d125823ec6080b6522a044f471780e7⟩,
⟨1032,0x1a6ece889283e010007883a01ce0cd,14,0x80c103820ac420483987690e981cb067b0b6510fa44f471780e7⟩,
⟨1032,0x37559d1cd189281f20f1074039c15001d,46,0xb205a3140215709090549279e30709e293c3081024004c3032b12a8010c2a007ba215034082dc07490e981cb091c0cf602920a9432b13fb27fc331c03b1150163e4ff40d28355001021f449608fb1820039c5b2913d⟩,
⟨488,0x1baace8e68c4940f907883a0150018,51,0x97c8970f561bea438450b091314021cfc4d68df21e4211b420410c503d01a24a0507ba215842a068107690b701d24a040a9e27fa06941aa892c1820039c9f6923819ec1cc843e872c02920a9432b13fb27fc331c47d807600102d948a8113d⟩,
⟨607,0x1b2212503d813a058,10,0x39f8df21e4221f489e90a81a042d9439600e7⟩,
⟨1032,0x19d1cd189281f20f1074039c150018,58,0x9e68cb11bec418071790f90a92255059284110086106c23680f404be3314862925d0f761ee885610a81a041da439e074c27da48e00a482a50cac01d88a805850e7c1d243b885b819ec1fe4a0901e80e644fec9ff0cc70e584ff40d2800810fa24b047d8c1001ce2d9489e8355⟩,
⟨1042,0x6f5f6459d1cd189281f20f1074039815001d,53,0x11c8210249109e18da0196237d85f70c631e881524830041124ec42b08540d020ed21d3091c11500b0a1cf83a487710b7033d83fc87320e584ff42a000f01c5e255002182a500ec052432b13fb27fc06941aa800810fa24b047d8c10198e44f45b280e7⟩,
⟨1042,0x37579d1cd189281f20f1074039815001d,38,0x9e30e1627a02cfc87c00ea198a10484aa004301e01eec3dd10ac215034083b4873c0e5806941aa887d125830400738149054a19589fd93fe198e23ec03b000816ca454089e9412⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1203,0x364624a0a403e41e20e805402740b0029,27,0x255060f80541eb81a109390b1b198a34083b4872c034a0d5443e892c1820331c15288fb00ec00205b291501e4237c8073913d⟩,
⟨488,0xce8e68c4940f907883a0150018,51,0x1ce40a38b470512168486409ad04be12cc6f90f2108da104820407f926144b98a0901e821501eec3dd0d020b701d2439e01a127fa06941aa892c1820039c9f692380ee21cc843e872c19ec0524152865627f64ff8663913d11f601d80040b65⟩,
⟨649,0x49419108003e41cc0e4,16,0x1d3243949d1923f267a4cec67b10ac2150340849608fb1820039c5b2913d⟩,
⟨1032,0x24a0c803c419a09d,7,0x307c6f9113d16ca1da439600e7⟩,
⟨1042,0x6eac49419007c83c41a00a001d80a403a014,30,0x59f87fc05de01ec1930be30ed216e00d092b72598504821101490e781cb03dd87ba1a044ff40d28355001021f449608fb1820039c5b2913d⟩,
⟨488,0x674734624a07c83c4150018,58,0x4d1808e087a0bac277054906d837d8209046d01e810201448e2f12a8117802a004c0ff24b9896612bb256e504892c925224c62b780f411500f761ee868105b80e7c10249fe81a506aa24b060800e727da48e067b073210fa1cb0152865627f64ff8663913d11f601d80040b65⟩,
⟨488,0x33a39a312503e4150018,58,0x39f8df62248152459f841101d811b407a025f15422c442c287f9218a2b409280b1e24ec504813a0b020e9607a015281490ee21958399047527f64ff8663807621501eec3dd0d020b701d2439e073e0e582a789fe81a506aa002043e892c11f6304007393ed247033d85b2913d⟩,
⟨628,0x9281f20a9050014003e01d,33,0xbe817e445504c30b470a7c04f42b005a10b4642a068112b70a9a4c28a090dfa27fa0694004092c1820039c67b0b650e9228002dc072c10fa44f41aa88fb⟩,
⟨628,0x4940f9054828003e01d,23,0x30b43a9876824ec2c0848202742150340839613fd034a0d54004087d125823ec60800e716ca3f9c500113d⟩,
⟨649,0x33a224a08003e4152070,39,0x48046928e9820224f409d28ddc17524da89b4136926cc4d9493b0ba416042bd085607690e981cb067b13fd034a0d54004087d125823ec6080cbe215034087f38fe5227a2f500738b65⟩,
⟨876,0xce889282000f907b03c81d00a9,29,0x12011a4a3a6080893d0274a4da89b4136926ca2e9085607690e981cb067b087d125823ec6080cbe215034087f38fe5227a2f500738b65⟩,
⟨305,0x1b2212503e41d20a901d807c03a014,31,0x18102088d4028244d94807100b21581da454f0cbe215034085ea013119ec28003a4872c24ec4ff40d28355001021f449608fb1820039c5b2913d⟩,
⟨305,0xd9167444940f9054807c03a014,34,0x6ee136626ca0db05d20131199649d885610a81a041da43a613fd034a00204960c1017a8039c397852b12080d5467b0b650e9223ec3960289115209d043e913d⟩,
⟨305,0x33a39a312503e4138018,43,0x23817592e6256e5048490940a0262139c277072f0a56241014488a904e8152460d846d01e842a068105b80e921cf83a6072c27fa06941aa800810fa24b047d8c1001ce4fb491c0cf616ca28000f4113d⟩,
⟨628,0x674734624a08003e41520a0,34,0x9d30e991a7e30b451505a312080a243b485b80e921cb091c0cf6197c42a06810a001fca2f5098514121bf44ff40d28355001021f449608fb1820039c5b2913d⟩,
⟨305,0x19d1cd189281f2018,44,0xa92158069105a326ca24105d20b02168e48743b4115404e84c28a090dfa1be404c45ea0fe514003f9c0f41238215842a068107690b701d243a6072c19ec4ff40d28355001021f449608fb1820039c5b2913d⟩,
⟨488,0xce889281f0071,44,0x1384232c0a381b2029a16842d189150ff01dc43978922120833d83dd87ba1a0416e03a4873c0e580684a07128527fa0694004087d1820039c5b2913d25cc4c28a091286153c0d5449608fb27f64ff8a019287⟩,
⟨628,0xdd5ec8849410107e03300fe070,21,0x1b41104255067b07490e58500c93b13fd034a0d54004087d125823ec60800e716ca44f4a090b3f⟩,
⟨628,0x19d112504041f00a9,36,0x170038bc13a0b4722a44544454874c19ec4a189fd93fe28062eb057e81e8153c42b08540d0224ec4a1c9fe81a506aa002043e892c11f6304089e8bd401ce2d943b4872c⟩,
⟨747,0x24a07f03e00a001f,32,0x8cc1f1421f8a09122a16942d18560168e33d83dd0d020b701d2439f072c27fa0694004087d1820039c5b2913d25764c28a091286153c0d5449608fb⟩,
⟨628,0x19d1cd18928152018,51,0x417c7178954027611b46fa90b205d615246fc09b6175209d09b513652014310c5ea10ac215034083b4874c0e5833d8942927627fa0694004087d1820039c5b2913d256e504894313ed27e04fec9ff1403250e2bf40f40131153c0d5449608fb⟩,
⟨747,0xdebed3b64424a0340140076008,14,0x2d87f827fa06941aa800810fa24b047d8c1001ce2d9489e92e6⟩,
⟨236,0xdd5ec884940f605001940b0032,24,0x167e03b089200f40e7e097c00410a80f761ee8681073c0e5821f460800e716ca44f4a0913ed27e04fec9ff1403⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨876,0x1b22ce889282000f1074039c1a00cf0668298140058,25,0xdac20dc410c4fd876924ec4ff40d28355001021f449608fb182044f49fd93fe28062fc807387530e5834085b291d5⟩,
⟨236,0xce8e68c494018,65,0x7f606d8496846580ec13840a482c2898612a8240848008fe136a0bac0ca81ab158c2abc311862402ca054815287710cac1cc84940e9204e82bf40f413fb25cc4b309ff140e2824500c9429286250e04c467b00760f761ee868105b80e921cf039f072c153c4ff40d28355001021f449608fb1820039c5b2913d⟩,
⟨305,0xce889280a2019,43,0x2b100b2832b0cac49904c30289025a2550480090411fc068416200760b701cb03dd0d0219ec4b2495381be250c2a78a01940a281c5004a0912aa02564ff40d28355001021f449608fb1820039c5b2913d⟩,
⟨305,0x6744494019,38,0x7f3803d0e641d3c12c0131281c500458f928628144c18a0912a625540b1015204d3025633d803b07ba1a0416e03960a9e03424ff40d28355001021f449608fb1820039c5b2913d⟩,
⟨236,0x33a224a,7,0x3b024c81311820039c5b2913d⟩,
⟨305,0x9280ce050,63,0x41908eb90c821642d1847e09ee00ba24b84e001a903542b2814a90a81a041da4a0412f125ce4a900df0a2c0b461d242dc0ade1fce2b7402d874f0e5833d898312a609a65028152007625c64a9ca07140127fa06940d0928628244aa8095849927d803b060800e7227a21f40040b65153c0d5449608fb⟩,
⟨118,0x494050,45,0x5380a52232c12f8298218a2ac856201310b4633d88540d020b701d2439604d3054801d897192a7260c4a98a051286153c5038a009412255404ac24c93ec01d84ff40d28355001021f449608fb1820039c5b2913d⟩,
⟨118,0x24a,70,0x59f052d0ac22d188858529218e472092b054b08104f649e793d3248a37e49a013c4278a4f0c195906e032649907f38986025a2550480090411fc26d403b140e24ec500ca0081be250c50289831412254c4aa8269812b09324fb007613fd281006940d08a9e06aa3040073892c11f61d302dc07690e5842a067b0d0200102d9489e887d⟩,
⟨231,0x1a,2,0x2740076⟩,
⟨236,0x9a,2,0x7768076⟩,
⟨305,0xb,2,0x17380e7⟩,
⟨417,0x6c8b5ebac7cd1058010006102f01600ac020,10,0x2948f2d0a7228184e105a70a042a7c03b00e7⟩,
⟨488,0x6ea759197607c83dc1e40f107403941b60b704081840a2049,36,0x20864150438087812f82fc8830089b130c255089c107927f2242470e13f31e0e3c30787851c244c26d447f090027f64ff885690c8070e0fc05b313ea169401d807600e7⟩,
⟨600,0x3645af5d63e6881f20f707883a01ca0b704081840a2049,38,0x44d887820ce3c94611116812a838709fc851f27e614a427d8a180a7847c050301e816942a804da88fe27f64ff8a0192762810500085e90c8070e0fc05b313ea27d601d807600e7⟩,
⟨607,0x6c8b58f9bacd109f82fc0f106b024410007f03b01780b604c,27,0x21e061107c112a838703dd13f90a3e209049c93f30a5247c027d8517143014f050b13fb27fc500c5b313ea27d601d807600e7⟩,
⟨417,0x1b22d63e6eb3440fe078835810007603381840bc0560288124040008,57,0x37f03ac15a024b865613c61f8018b00890220059421300210f7414e448485291e1e489879681aa01e628184e1025f25b04a989641327168c4c24983130526084c280d088fe120824084c4890027f64ff8a019276281050004f4038707e000205b313ea27d601d807380ec⟩,
⟨607,0x69bb3740db048821c0c2021,8,0x10f0304028205df244c039c0760076⟩,
⟨417,0xd916b1f3440f907b83c41d00e505b819c0c205e02b0144092008,41,0x13932678250c60f8d851e4a45a08e409541c384fe428f93f30a5213ec50c053c23e0281812f85e9034209605b3038727d44fac55009b511fc0fc09fd93fe28062c9886409e8217a01d807600e7⟩,
⟨600,0x3645ac7ce8e6e84fc0fe07a03c41d00e506b02e010007603381840bc05b02c0130092010,46,0x7b835208c414083e38824257e4aa09841327168c4b2896312cc0cf4059432b00081f8438703dd0b6622d0147c49c838727d447c027d85170a78285c50b0a9f27f64ff8a041400239025509fc93f32806039c03b00ec⟩,
⟨628,0xda76c842900fe04001d80ce05e02c0124088037014807c010005,11,0x155c4111327168c233c96312cc052405943451408⟩,
⟨600,0x369db22d63e6eb34614807f03d01e20e8072835817008003b019c0c205e02b0144092008,47,0x415080c107f1b0e2e946848bac17a8195813a07ba17e406a84848e1c0a920e1c0040f0f0a383d309120b5e140c270812c09b507e024084c493fb27fc500093b09e8130c24008e4095427f24fcc9f6140311fc01d807600e7⟩,
⟨628,0xd3705202000f407883b01d00e505c02a410e06702c0124020008,4,0x53833601c70076⟩,
⟨488,0x3753ac807c83dc1e40f107403941b60b704081840a2049,4,0x3d048905500076⟩,
⟨649,0x1baad63e7441fc0f907883941ac0d006783341880be05c02c0102061,27,0x21c043c0f8c11363dd48338f0821cc4f3c9c013c520dc064c9fd93fe280649d8a05140824c85038a00940024ac47205a500ec⟩,
⟨417,0x1baad6385201f20f707302dc0c205e02b0144092008,50,0x70e02892270147c49c838722d013ec28b853c142e47c050301e804b026184aa13f927e64fb00d089e8219042f48568aa0136a23f81f8098912004fec9ff14032810499057f8904281c50045621256248a500093b140a164c01d807600e7⟩,
⟨600,0xd63e9b829010007f03ec1f20f107403941b00d706802e00ce05802480a0020008,20,0x27d60e1c9f60e1a0cac420413a125422104f189e993cf27a04f345ae10d924ac3c3c78080ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨649,0x6b1f4dda400a403f81f60f907883a01ca0d806b834016c08103381840b005502480a0020008,17,0xb4611304aa80cf828e0010195c32b064121fc3f8476187e204b02d28a041400⟩,
⟨743,0x6ea74dda4007f03e41720b604001d80ce06102f0154050008,22,0x2b1861d0f824b5c9681327168c4aa095212aa033e0a3800405de0c66195c32b064121fc3f8476187e2⟩,
⟨747,0x6eab58fa40ce808c42300f906d03601800ba05c02d80e006102c0124050010,13,0x19f1102195c6ef0aed070e4fac9f6136a00102d9003b00ec⟩,
⟨417,0xdd56b1c2900f907b83980c205e02b0144092008,55,0x33601c7065605d64da85b212aa27ae2cd0884126e22a0096017382890d62483c90389e8140c27083f885170a1c3c04787893812ae42a00d08a9f136a23f81f80902131224009fd93fe280650209320aff12085038a009245280049d8a050ac4164c01d807380ec⟩,
⟨649,0x1b22d63e6e81f20f107403941a00cf06682e81700a9043815c098010,25,0x1012129a0e1c82a0f0b244841fc8f80f0627904e5c8b4136626ca3dbc7e10cd81f0849d892b09f913f047200760076⟩,
⟨743,0xd3767473740db06002a01000680308144092005,11,0x1f2896a87ba259024240cf0f0f100421e003b00ec⟩,
⟨747,0xdd4e9bb3a20fe06002a010007603381840bc05802b812406e005,20,0x9d414b828705af08ac1f1c96a844825564c9c5a312c8258c4b300b289ed118c21e032b00e7⟩,
⟨811,0x369db22d63e7442900fe07c83c41ca0c005d02e010e08003b019c0c205e02b8144092008,43,0x419c8e1126e16684b300cf050e1270255c3dd02eb23e00b9c45f82920d1419581448008153e2a804da83f012042624a041264280027e44fc08c612a823f84c313f927e6240043c13fb27fc500c0738076⟩,
⟨850,0x3645ac7ce8e6e81e80f107403941a00cf06682e810c057,17,0xf8620303ddc82a116820fe47c09e38b5e16c64fec9ff140313f227e08e40076⟩,
⟨811,0xdd56b1f3a214807f03e41ee0e605d02e010006102f0144092008,52,0x209a21c07c40f8c21463dd49e488bf278a4f0c149106021021a280eb88aa0cac0cac144800806a42a804da83f012044fec9ff1264281c500492b0b2613f227e046301a11588261848011c812a84fe49f9940311fc4914a00127628142bfc4820076⟩,
⟨747,0x6eab58f9d10a403f81f20f707302e010006102f0144092008,49,0xc1013980bac7e107ba22d0002048491f0070e2d68780851c222240c8827832b239025509fc93f3154023f81f8090227f64ff8a01940824c82bfc482140e28022b1092b1245280049d8a050b2613da275c4fc89f8034201d807600e7⟩,
⟨811,0xd916b1f3a00f907603a01ca0d006682e00ae010,20,0x17042e545e9838b1dc43a4c7e1116824ec49584fc11f0244c27e41c38b6627d44fac9f60076⟩,
⟨853,0xd916b1f3a00f906802c0132010,15,0x2ddc5cc8bd307163b8893b1112244c0e1c5b313ea27d64fb00760076⟩,
⟨811,0xd916b1f3a00f907883a01ca0d005c015c098010,15,0xcac8e4095427f23a507f389cd06aa2818913140313da275c4fc0076⟩,
⟨747,0x1baad6385201f20f707302e010006102f0144092008,45,0xee0139843987878274279e255c8e413c52150241c4aa0908219049bc9fc82eb27e60cac4da88fe07e024084c4890027f64ff8a01926415fe2410a07140115884958922940024ec50284f689d713f0068403b00ec⟩,
⟨876,0x6c8b58e27e07c82e40ae04c,11,0x255c78790a8139842b47f08ec313da275c03b00ec⟩,
⟨417,0x6eab58e14807c83dc1cc06102f0144092008,54,0x4e60ee0235e253c45f8f08052443983451393279e19589e213c504e8064c8e4098612a8241c9fc8b4a27e60bac195836c118c27e04fc89d713da06844da88fe07e024084c4890027f64ff8a01926415fe2410a07140115884958922940024ec502803b00ec⟩,
⟨628,0xdd4e9bb3a39ba11283e41e20e807283601aa0b8054026410e07e0340124082010,11,0x4b305a3019e24de0dc48730c8f279e4d180040076⟩,
⟨628,0x6ea74dd9d1cdd03e41e20ec07403941b00d506802e01600a804c821c10007e0340124040010,14,0x2c5819e25b24b305a31080278a09d0004067b10f0419892b0656⟩,
⟨747,0x1b22d63e7473740f407883a01ca0d0067833410c057,8,0x22224fa81a90b6627f64ff8a018076⟩,
⟨628,0xd916b1c1f20f107403941b00b805402640d006102f815c0a2049,29,0x11f005ce09d083313fb27fc5020a0009a50ba227e44fc09ee239000201758986120025509fc93f328060cac1f808fe24ac26d45500076⟩,
⟨628,0x6c8b58e0f907883a01ca0b805402640d006102f815c0a2049,24,0x18200e1c17392241dc409d09fd93fe134a00201758986120025509fc93f328060cac1f808fe24ac26d45500076⟩,
⟨628,0x6eab58e0f907282e015006102f815c0a2049,43,0x25d80eb8b46070e0b9c3461224139809d0345065627f64ff8a0409a50a2a275c4fc89f813dc00201758986120025509fc93f328060cac1f808fe24ac4990a07140128002bfc482140a136a2a8003b00e7⟩,
⟨628,0x3755ac707c839417006102f815c0a2049,32,0x23e045a028e0fc2051209d017591c8130c25509fc93f3065627e04fc8aa0136a23f81f80900280650289320aff12085038a00940024ac039c0760076⟩,
⟨649,0xdd56b1f5360f907b83941a80b805481840a2049,52,0x129a0e1c8098f071e16147091213661cf03db43e990bd0f9e1f4889c10a80f742424788905424dc488083f9080032647204c30954154026d447f0900272e4f209eb8f6f1f084990a07140128000e389fd93fe2806502857f890407e003b00738076⟩,
⟨649,0x6eab58e0f907b83941a80b805481840a2049,16,0x6aa3a509f993f905120e387f389b507e04fec9ff140328142bfc4820076⟩,
⟨747,0x3645ac7d3603dc1a80a8,6,0x8f806af244c19609f98076⟩,
⟨600,0x6c8b58f9d013f05201f20f707883a01ca0d406802e01600a803381840b004c0248080020008,33,0x126e04b016204ab819f0586002085410660c66195c320920f217a481c35511f009320d5491313e727d84fec9ff140024ac47204aa13f905d6500c03b0131⟩,
⟨811,0x369db22d63e7473740f706a02a01000670308144092008,26,0x954017e2594304013b87ba05ce0524484838700103c3c9120b5e23e01abc345065607e024089fd93fe2806500003b00ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨600,0x6eab58e14807c83dc1cc0b80308144092008,40,0xc9a1ac41c391f027d6096091313e727d80cac14489e4138409d055009b511fc0fc0481098912004fec9ff140324c82bfc482140e28024914a00127628142b104d285d10a2a068403b00e7⟩,
⟨417,0x3755ac70a403e41ee0e60308144092008,57,0x586098c067c00412d725a02d1831986570c824aa095212aa09321ac4907828e27d81fc48f8032b0a1c3c0478789e41270255c4e110a806d842b487f0fe11d861f8812c05150ba226940d08a9f154023f84c4890027f64ff8a01940a28105000a071401158801d807380ec⟩,
⟨488,0x6d3b645ac7ce883e41ee0f107283501500670308144092008,18,0x854090903d03c3c8f806af0656195855013fb27fc500c93b140824c8500003b00ec⟩,
⟨600,0xd916b1f3a00f906802a00a8010,7,0xd544fc09cc138428609130076⟩,
⟨628,0xd916b1f3a39ba07882c40a8010,14,0x70e051f070e13ec29e0a17138427e09fd93fe280601d807600e7⟩,
⟨488,0x6eab58f9d107c83dc1a80b705401840a2049,17,0x1e815884914862940024ec5038a0082a50cac4fec9ff140328142bfc4820131⟩,
⟨649,0x6eab58e0f1073036c1a00cd058024411c068030816009804401b80a4028008,29,0x13401a124e5c5e9894702fc0c98954001025944b1c13b91c815884914a0012761e163c1c0a4800816bc4fc09fd93fe2806502803b00ec⟩,
⟨488,0x3755ac7ce883e41b60a803081540a2049,54,0x9cd8fa41b6033088ea8cfd051207a05f90e1c24c842a03dd098613120e1c57f8954121224001f8090411fc26d49fc82a50d141958a00140e280247ec912051c1e1e3c3078380f3035400205af13f027f64ff8a0189fc142c4fcc496140a00ec03b00738131⟩,
⟨380,0x1baad63e7441f20db05401840aa049,38,0x1e08141070e17686080878033c4a70965817e25ca015c0be01e813f824b058f93f3054a1a2832b1400281c500450b08021e5a48907a6000816bc4fc09fd93fe2806502803b0131⟩,
⟨488,0x3755ac7ce883841b60a802c0140092030,25,0x1911d8a4b2c43c12e502b20164152868a0cac5000a07140123f62858904000816bc4fc09fd93fe2806502803b0131⟩,
⟨649,0x3755ac7ce883841b60a802a8140092011,39,0xb894d84ec25941714015815a10f03b1424b84cf0a2407a01e08409054a1a28a00140e2802200879692241e98052432b09d7035400205af13f027f64ff8a01940a01ce03b003b0131⟩,
⟨811,0x3374100070836c1b00a004c82300c0010,14,0x7198bdf21504ed41bb0a7b16bc3c2c7878f0c070e489003b00ec⟩,
⟨811,0x36f9b21d3767441f20e106d82a00c005902a8140092010,30,0x3908b00247848e491e832b064c0040963815a0e6e21e0762835d092e133c50082a50d14503840101490cac03cc0d5000816bc4fc003b0131⟩,
⟨649,0x1baad63e7441b60a803001540a0049,41,0x11805b4125418d0c102596004039b92e525c24b800f4005906560e1c14481aa01e64a18152868a28005038a0091fb142c48204011224029200205af13f00cac4fec9ff1403151c50280988076⟩,
⟨811,0x6eab58f9d1070836c15005802b8140092010,39,0x1ed442e81261c6412541c6114d19883040399073703d0015c4961286163e49d8152868a0cac5000a07140123f62858904080200102d784fc038724484fc09fd93fe2806502803b0131⟩,
⟨811,0x1baad63e7441b60a80300140092010,48,0x276a302053b0e2e12a806a4135867b0e6e21e0762835d092e23282688a0106560e1c9fc93f3054a1a28a00140e280220089120f0b1e1805240040b5e27e019589fd93fe28062a384fc09c605125018a05120823f601d80760131⟩,
⟨488,0xdd56b1f3a20db05401800a0049,43,0xbe094d808d259409ac2e2815a0cf621e07628497119413440f403c108120cac4e30289280c0a943451400281c50048fd920810043cb49120f4c029200205af13f00cac4fec9ff1403151c502803b0131⟩,
⟨649,0x8003e41d00e106d83601a00b7,9,0x10c421cc48449e793b2276047608568076⟩,
⟨811,0x1baad63e7441c20db0288124052011,38,0xcd8ee414020a2495412ca059419e885407ba12ae499091c898915fe0fbc1f703f107821024943068a28005038a0088021e1e00205af13f027f64ff8a01940a136a01d809880ec⟩,
⟨850,0x34dd9d108003841b60d005b82c0080010,5,0x38c10ba21e09f80076⟩,
⟨876,0x34dd9d106d82a013006802c0124082019,12,0x25504b28085815a0e64173032b080200102d789f80076⟩,
⟨895,0x6d3b643a6ece888743e01c008003e41e20d005d0280122040,6,0x84108631c38499087f0878⟩,
⟨1032,0x6d3b645b21ce883e41e40e106d83641a00a80300160092010,30,0x662037f278c4e009d993b0276a29981c6087806d81254772121a12581a2832b11fb24102d7828e038724484fc09fd93fe280603b003b00e7⟩,
⟨895,0x6d3b643a6ece883e41e40e106d83601a00c80540180080010,19,0xdfc9e3138027664ec09da8a8107184534662087816bc14701c3922427e001d807600e7⟩,
⟨876,0x1b22ce8836c1500980340160092041,8,0x6d812549fd93fe280647ec9040076⟩,
⟨1041,0x1b7cd9084001f20f2070836c1b00a004c82200a2049,14,0x4868b001a703ac89e7934927644ed48ec0f0f136a3b0c03b00ec⟩,
⟨1032,0x36f9b22d90e7441f20f2070836c15006002c0144092010,33,0xde30e504ed491e123d14ec10445e9838a06d8056839908aa06fe1020496068a0cac50384010f0b1e1800205af09b5070e48909f813fb27fc500c03b00ec⟩,
⟨1041,0x1b7cd90e74737412907c83c81c20db06c03001320600288124060010,17,0x7281bc648f091e93b5082229d85e9838a16bc3c2c78609b5070e489003b00ec⟩,
⟨488,0x6eab58f9d106d82a00c0049,35,0x270826784d1092a10440ad073211540dfc5008408065626d40f40a8e12584a1893b068a0cac5000a07140123f62858904080200102d789f813fb27fc500ca050076⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨743,0x6eab58f9d106d82a0092041,49,0x976168c49901c3895411302d28775890007e023f84da92cc05ce0db00ac815a0e6422a8a0413f90d141958a071401100448900040b5e27e04fec9ff1403153e27f050b13f3125827e04e3017c03d04a18a001406281448208fd8076⟩,
⟨811,0x1baad63ea6f3fa0db06803041600910308160092029,43,0x41504be0bf224c81b804c30aff0230240048212c900ae4a9c24a817e18202c7c152868a281c50048fd8a1624103c3078387f10a3820080df1286280000205af13f027f64ff8a01940a00ec03b00738131⟩,
⟨876,0xdd56b1f3a20db0480184092029,27,0x4b8894c805b02820fc01e083870bb40a943451400281c500450b08021e5a48907a6000816bc4fc09fd93fe2806502803b0131⟩,
⟨380,0x3755ac7ce8836c150049,38,0x2b89b502fc0cac608036c10f00b9c4fc09c602f827f00f4000816bc482050b11fb12584a1858f940627e04fc89fc93f3054a1a2832b13fb27fc500ca051400281c500403b0131⟩,
⟨488,0x369db22d90e74429210007c83681ae0c105d02c012208703081600aa04901d00c0052005,45,0x10200bf61e948a509e5144a4dc89ee937c085610a042f0c6610b61f9831207e008fe0a1013f02ce0506046ca0413f927e60a9434508aa21fc052497092e325964b944eb80f303541ac49fd93fe280603b00988076⟩,
⟨488,0x6eab58f9d10a483681ae0d106082e816009104381840b005502480e8052005,34,0x3f000ee04d0255030a0e2f05b42bfc18d066c03d04fec9ff140328144fe49f9868a281c50040df128628004b8096592e513ae00400d512e1054a05240798131⟩,
⟨743,0xda76c87374209094046022c0e004c01a00b005501d80a4010005,18,0x559061303e00650134023d098013e423d87710fe8002c0a489d701e603b00738076⟩,
⟨488,0x3755ac7ce883441820b0054026012206102d0160092005,33,0x10b091417480f402e703c005f44e613f0153e28180be0057163e4b8494f12e025964b9402c89b50d145000a071401054a19589fd93fe2806502803b0131⟩,
⟨488,0x1baad63e7441a20c105802a012206102d0160092005,17,0x10e124c83ab06f28ee21dd607a0a05140e280205f054f90fe037c4a18a000076⟩,
⟨488,0xdd56b1f3a20d106082a012206102d0160092005,21,0x11b091c37ac3b481e825964b9402c89b50d145000a071401054a19589fd93fe2806502803b0131⟩,
⟨811,0xd37674422009804801840a003000e0060010005,11,0xb81c3846a093011ec2eb93ed27e0039c0760076⟩,
⟨876,0x3755ac7ce883681820b104801840b40580280124052005,47,0x4dd43cb0b5c21f842347710eeb06564a0029c842b08501ac40d507b50fc010cc4f409c2059c0a0c08d89f80ed250209fd93fe28062a7c87f01be250c2818a0512e325964a7097280590d145000a071401054a03b00988076⟩,
⟨895,0xdd56b1c2000e006d0304160099,18,0x74f134f20b23ab086f10e124c83b88775927628145038a0090fe250c50000760076⟩,
⟨488,0x6eab58f9d1068830415006102d0160092005,44,0x6560f0404183870020050008581aa01e6275c17385d713980dfc1b601e825384b2c94f12e525c24b8002c8057163e4fc0152868a281c50040be09b5153e052432b13fb27fc500ca0501be250c500003b0131⟩,
⟨743,0x19ba04c02400c205b02c0140052005,11,0x4aa4984810b0b4012242eb8a9f0a2a145003b00e7⟩,
⟨1032,0x1baad63e7442000e006d0304174099,8,0x211a0dfc775940027f64ff8a01940a⟩,
⟨1041,0x6b235360f106882440f407203401840b004901d00a4032005,19,0x46016d12cb01184b94970000d00a806a43dd0954164e38bc1528149098003bc0988076⟩,
⟨488,0x3755ac7ce883441820a80308160092005,47,0x23104c30ab21c5a06ac4aa02960364015097212ca023419b0580041105ce1224204051f09f6142428b853c03d006f89430b1f27e04fe49f982a50d1419589fd93fe28065028a00140e280205f04da8a9f00ec03b00738131⟩,
⟨1041,0x37adb7cd90e9b840a17008083e41820a804301c80d0050,14,0x1708759168c2c008aa11501694502040193ea16cc4fc00988076⟩,
⟨488,0x1baad63e7441a20c105401840b0049,38,0x10a848a13981020208931725524b9097292e025cc087850b911027d417485b30000001007a09430b1f27e00a94345065627f64ff8a01940a28005038a00817c136a2a7c03b0131⟩,
⟨1041,0x1baad6382a010c0580280124082029,21,0x12e4043c4b2850b828327d41d285b313f027f64ff8a01940a054a1a28a00140e280219ec0988076⟩,
⟨1042,0x3755ac7ce885241a20c00540184092005,50,0x59f088624dc2ac886001651bbc42a03dd09541dc42c9c717926408ee0e1c57f850e10062004095815a019805b00cf12a925964c8497292e125cc502094313f027f24fcc345065628005038a00817c10f04fec9ff1403281403b003b00e7⟩,
⟨488,0xdd56b1f3a20d105401840b0049,39,0x3bac8dc8489130c04ac4620273156406ac3a00954052c06c802d805408240524004041110f007a054f8b1f27e04fe49f982a50d1419589fd93fe28065028a00140e280226d403b0131⟩,
⟨1042,0xda76c87591a9b0a403841a206802c0124010005,8,0x118824d055901a903560a580d909b5⟩,
⟨1085,0x69b825010007083681820b804301a0052005,7,0x46c3b4848a107022a87628076⟩,
⟨1087,0x1b4ed90e9bb3a212808c03e41e40e106d03601900c105401a00b0005,17,0x108d0924125024d010b21c216f49320cc4087a453476290fe11544fc032b0076⟩,
⟨1087,0xdd56b1f3a20d10540160092005,32,0x1c6419c057f815a02d821e021f92a925964b94209092c24ec4fe49f982a50d1419589fd93fe28065038a009216151c07a0a05017c250c500003b0131⟩,
⟨488,0x6eab58f9d106882a00b0049,37,0x283259613003b492e509142d5810f114d1d8a43f87b20a1710f04fa82088b66001010fc54701e8136a4a189f802a50d1419589fd93fe28065028a00140e280205f003b0131⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨7,0x6eab58f9d107083681a00c102c0124010004,44,0x72c087c1f70b00070c179c4aa108a1c3e298424500071df4453476290fe1154500493b13ed27f24fcc5b18b64269a2d884019110142e4fa85b3000827e04fec9ff1403153e4858a051286280001d809880ec⟩,
⟨1087,0x6eab58fa9b08003841b40d004c82180a2049,26,0x47f8b0012a8498c5308ee7280249d85b20a9f242c4a18a000e9f22204fa85b313f027f64ff8a01940a269a2d880760076⟩,
⟨7,0xdd56b1f3a20e10540160092004,50,0x3dd090d0df22cf85800f11168c48f091c923d087e223096a92a825904b289660283082219ec39b8878000e24b0a04128627f24fcc152868a0cac5000a07140102f807a09eb0b6310064fa85b3000827e04fec9ff1403281401d80760131⟩,
⟨1041,0xdd56b1f3a20c00540160092004,47,0x2d282c0106e1c38499096a8986070c2bfc4aa12c812000fc048208fe0506104433d873710f04a1893b13ed27f24fcc152868a0cac5000a07140116c8200c88813ea16cc4fc09fd93fe2806174854700072814002003b0131⟩,
⟨1096,0x1baad6384041c00c10540218092029,24,0x5061c842600759120812285800eeb22a8454c8a8128627f64ff8a0182a50d145000a071401151c502803b0131⟩,
⟨7,0x6eab58f9d10540160092004,39,0xe1800483c10ed20a0c12404c0085c12284e60408089043f820885d2151c001c50b911010064fa85b30008250c4fb49f802a50d1419589fd93fe28065028a00140e280205f003b0131⟩,
⟨278,0x3755ac7ce884a02000c105402180b0049,36,0xd6e04580f281180354275c085848a139817482040a8e087a0a943450656281c50040be000b000e43f894314001006444050b93ea16cc4fc09fd93fe2806502803b0131⟩,
⟨1041,0xdd56b1f3a211808003681820860308160052005,14,0x245010b0810174854f911027d42d989f813fb27fc500ca050076⟩,
⟨278,0x1baad63e7442000c105402180b0049,29,0x5e704a6130070f848a10703b14547041125504b2808b13f0054a19589fd93fe280650280be0007115443f8943140027d42d9803b0131⟩,
⟨278,0xdd56b1f3a20c105402180b0049,10,0x224114d022c4a18a00065627f64ff8a01940a⟩,
⟨1041,0x3755ac70808304092005,6,0x54701be229a50289431400⟩,
⟨303,0x1baad63e74442a1c106082e81500a004c02440c2058024807802e014,61,0x98611883d200d9012f1b483cf448201f01426406058009ed1b0a36788300ab2139825500d581aa00a8004c95112e424ec4fc09fc93f3054a1a28a0714010016052432b0bd626ac4dec1930d6c17a42df80be0411000e43f89431400022c4cfc9bf8e1827f64ff8a01940a03d0039c03b0131⟩,
⟨1085,0x3755ac7ce8899846021d08003401740b002d80c405c029,26,0x8e6905416564208830926415fe1b8033607f10a12145c943140024ec5038a0093fb27fc500ca0513f2279001d807380ec⟩,
⟨303,0xdd56b1f3a20c105402600c20580248084032017,55,0x7c0950800d002406a84eb89cc087a1178026011802364b280978b1f054a1a28a07140100160524260065601de16f09bd83261ad82f485bf017c022c4cfc9bf851d0946127c4550411000e43f894314001c3012ec2eb93f027f64ff8a01940a0bd207a003b0131⟩,
⟨303,0x6eab58f9d106082a013006102c0124042019,51,0x418057f8954024406a497192c900204a9c95280f5025e0c986b6133f17a44dfc5bf051d1c30128c24f84bb0bae17a493b13f027f24fcc152868a281c50040be01e8029219589fd93fe2806502845510fe250c500008b041101de001c03b0131⟩,
⟨1085,0x6eab58f9d108c83341820a804c01c00b004901880b8028010,36,0x20c0147428f836109f614f04e601aa002e0c68368836e24ec4fc0152865627f64ff8a01940a02f807a045510fe250c50002088007259e4a9c3b48aff00ec03b00738131⟩,
⟨290,0x3755ac7ce883041500980308160092019,33,0x2e701c20fc0204843d12a8048802a011802364b8c96492a7021604bc0778b1f27e04fe49f982a50d1419589fd93fe28065028a00140e2802001c03b0131⟩,
⟨303,0xda76c8b6439d104c02400c205502480a4030005,23,0xcac94e00a625ca4b8406883f007820e1c49613f3054a122424c13ed08f64fc09fd93fe280606a803b0131⟩,
⟨290,0x1baad63e7441820a804c01840b0049,49,0xaff20c024104aa021e00a84b8400803261ad84cfc5e9137f16fc124823f8e18025e06a807989cc09121250091127627e04fe49f982a50d145038a00817c03d0052432b13fb27fc500ca0508aa21fc4a18a0001160822001c0988076⟩,
⟨290,0xdd56b1f3a20e006082a00b0049,25,0x36c07e0284c1c3851a22223d08204037f1820048854713f00cac4fec9ff1403281405f008b0411000e01d807600e7⟩,
⟨298,0x69b84622240e004001e20e106d030417006802c00a4040005,12,0x25504b28085812a0934215443493f011544d3c03b00ec⟩,
⟨278,0x6eab58f9d106082a00b0049,33,0x11f00d5c47fc90890ea279e04a887085bd21b6499066212160244104408b10fe115424b094312760d1419589fd93fe28065028a00140e280205f00038076⟩,
⟨290,0x3755ac7ce887e02000e80708368170029,9,0x11f00d5c47fc90890ea242c50289431400⟩,
⟨298,0x6c8b58f9d10a382a00d006502b0124082005,16,0x1384065028485060fe8067896592dc25be19ec32b13fb27fc500c07380ec⟩,
⟨876,0x6c8b58f9d10a482a00d006502b0124082005,16,0x1384065028485060fe8067896592e525c219ec32b13fb27fc500c07380ec⟩,
⟨298,0x6c8b58f9d105401a00ca05802b0124082005,14,0xfc829405240db009501ab15740a9432b13fb27fc500c0058131⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨876,0x13f04001f20f607903a01c20d806b834019e0c6,27,0x255c4b70eef235c42a08ec8a5f1b6031905f98cf227684e609c7934f16c84f449e693d2242239f08fb9208153e474403b00ec⟩,
⟨1041,0x6c8758e0f807903c00e40580280124088008,5,0x12e6052c50484931286⟩,
⟨1085,0x6eac1f805802a8134088014,5,0x42a12be278c59f9412⟩,
⟨1096,0xd3783300e20580280124010005,4,0x352255414b93fb⟩,
⟨1041,0x3643ac707c03c81e00580280124088008,3,0x2c782089287⟩,
⟨1141,0x1b21d4d83c81e00e1066030410e0580280124010005,8,0x19883f9820881a912a833dc49613fd⟩,
⟨1203,0x1babd3767442020f9070830016c030,3,0x1ca491e123d⟩,
⟨1211,0xd63e6e82000f90740360170086,3,0x2d745af0076⟩,
⟨1254,0x69b81b60a804c01840b0049,13,0x12aa282405f80be065627fa4fe49f9922600102d789f80076⟩,
⟨1254,0x69b82000e8070036c1b20c105c02600b0049,25,0xdc61e9e30f47e704e626c04da89d193a61d3024b09118f2d1e98147052713fd27f24fcc9130b5e27e001d807600e7⟩,
⟨1255,0xf9070036c1900c10548284130048,14,0x6e30e1226c04ff89d308f51d303cb47a608ee27e648987f28076⟩,
⟨1256,0x35939ba07f03f01e00e006d81840b0020,21,0x56009d8169c09a89dc26142c285a38b3f28242c08a0509d3280647ec904000816bc039c0760076⟩,
⟨1262,0x6b2039c0db064824410e04e,13,0xdb017e433e4713898613123c3078393f927e6489803b00ec⟩,
⟨1266,0xdd5e9b846021d0c803f81f80f007403801b60c905802981220880308160040019,53,0xf9c2030493c57c0d8722c234246d78c4817e433e48e689570f7404444e10b0212a827704c589b50b30169c2d1898f152c4c289550b47167e504850b12230a383c3c7860f07280a489c9fe93f927e64898004138e09dc13a09ce0b5e27e001d807600e7⟩,
⟨1322,0x3755a6e11808741de0e806d833c19a0c9062829812208d,14,0x7ce1018249e49246c391610a384ff49fc93f3244c01d807600e7⟩,
⟨1323,0x8743901c40c603f81e00ef074036c1a00cc0648234110087,10,0x824102a24a0363c5df91fb24463cb49df8076⟩,
⟨1322,0xd3708c043a1c80e206403180fe07e03c01d00e006d834019e0c905802a41220870308160040019,16,0x9e414a85c2852b1a1236bc6240bf219f214707860f0717b64e6007600e7⟩,
⟨1323,0x1babd6469b846021d0c803f81f80f007403801b60d006482a41220870308160040019,21,0x95412b62e144c78a96261413c85a38b3f28244fe49f98bdb1c14489828e04ee273803b00738076⟩,
⟨1336,0x27e11808b444221d07c83a01b60d0066032418c0c1054823811a087,28,0xf9a07fc7220cbe206642a03dd0f8424ac363c8db0bbf24463c3c7f0800b00104e189998e5b1d9e355c9c70bdb1e5a47ec03b00ec⟩,
⟨1336,0x69b84fc23007f03e41e00e806d83401920c6054824411c087,57,0x4c508141ee8233895703fe25a45c285380b36262c580852b09dc13a08a58a7e1d1e4d7c2f4936926cc4d9468b8d091748335470512231e98489828e0f0b1e1e5020a0292271fc2002c9ce13dd1aa4280424b80f427da48e08cd8f2d1d9e355c9c70bdb001001d807600e7⟩,
⟨1339,0xd37e6e81fc0f0070036c19c098,19,0x1670549898f2614262c5a39412160450284e994030bbe261c9ff0a8d27f647ec9040076⟩,
⟨1350,0x46021d0d006401fa0f907403801b60d006483141600ad04c0244110087,18,0x5b60d0b22383a3c81b114b250047ec9118f2d1e983c2c7879386271c4f740760076⟩,
⟨1413,0xdd5e9bb37423010e86401fc0fc07803a01c00db06482c014c09804882200c2058,4,0x9e4177c24b8076⟩,
⟨1464,0xd9169b834019007f03f01c00db06803001600ad04c024411007102800e8040019,30,0x2cb9308168c255096b92d91b0e12a0685872f1136132074788781e5a3d30a041405244e500c2710a8e280c4ff49fc93f3244c47ec9040076⟩,
⟨1489,0x1f80e006d83380fe071030816009e048017808001c006,30,0xfc08cc119c20704cf06e612d01c40497033a06724c5897392db25e24c9c59f130726084c282d1898f15262858a041405244e262c3798076⟩,
⟨1531,0xd9103f81f80e006d81f80e20580278110040014,19,0x26344e105a308582a489850b3a168c2858a041405244e262c54713fd27f24fcc9130076⟩,
⟨1464,0x1baa11803f81f80f907803801b60d0067032418a0ad0548260122087,52,0xa700d408ac85d11fca16e035b86db001624b040111cd19aa488c9af93691748382829d851c1fe83f845ed898b0bf622fc2711406092e47ec90405df151c4ff49fc93f3244c13b8a01939c16025014913940a01e83cb49f69238001001d807600e7⟩,
⟨1336,0xdd508c01fc0fc07c83c01c00db06803381920c50548260122087,30,0x67d92490a7045845f78d20203016e079693fd27f24fcc8e68cd524464d9499993661748382829d92380a383fd07f0922617b601d807600e7⟩,
⟨1464,0xdd508c01fc0f907803801b60d006703241880a90530260122087,41,0x101120a03d886d490181b28384492b0e8f2398491468b8d0919f62fe06a912081e5a3d30a029227271c4f089e60cd524464d9c9af93691748382829d92380a383fd07f0922617b601d807600e7⟩,
⟨1336,0x6ea84600fe07c83c01c00db06803381920c50548260122087,29,0xb7b1d1e15188a585381e5a3d307858f0f27ba3354911936526664d989af93691748382829d92380a383fd07f0922617b601d807600e7⟩,
⟨1336,0x375423007f03e41e00e006d834019c0c90548260122087,9,0xcc30b70354829c0ff4244c2f6c9c70076⟩,
⟨1350,0x37560fe07c83c01c00db06803381920c40548260122087,37,0x4f2229629f874785e91a2e330c5fc0a011aa435509c6935f27b24da89b4936626ca2e9066a8e0a0a76125c91c0fe124463cb47a6051c1e163c3c5ea8ff4244c01d807600e7⟩,
⟨1464,0x2c00f807803801b60ce04c024410e07f,25,0x5a304be4fc04c7898b27f626189ff0a9309c41254a01940615fa2a3094391fb2410501491393fd27f24fcc9130076⟩,
⟨1489,0x6eaf4dc23010e87f03200fe07c83c01d00e006d83301920b00530260122088030816006e005,26,0x9e82bc10f013b08a5840b0b0a3c2c78793f927e6489895512b7282403d09f68f2d098a125c2ef92380262039c0760076⟩,
⟨1489,0x6eaf4dc23010e87f03f019007f03e41e00e006d83301920b70548298130091044018406e005,31,0x16043e0872f16942c0843c10ab09b6280050085d10bbe285891193fd27f24fcc96c9412168e200824b92381fe83f8470512260a3801d807600e7⟩,
⟨1339,0xdd583f81e00e006d83381920c40548260122087,47,0x16043e0872f0b98227c43c0b02149a2a382e893d027b232f89b5136826cc4d9485407ba174833547130e2a1c1415187f08ff42446147078793fd27f24fcc913000817aa4b64401053b247016e05a3930a282401d807600e7⟩,
⟨1350,0x1a6ece883c01c006001d00dc052008,6,0x1438a32151c4ff49fc93f3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1464,0x69b81fc0f0070036c130060,26,0x25412d90e5e13202e6089f168e504843c0b02281429345470a8c24464ff49fc93f3244c1ffc7a60f2d16bc125c9f80076⟩,
⟨1489,0xd3705001b60c004001c4040019,9,0x4a80e5e132043c12260ffe3d307968076⟩,
⟨1256,0x3647a6e07f03c01c00db06702a4130038,45,0x11620a5614ec2740e9822964e949ec936a26d24d989b28ba6187a0ac80cd803c1e163c3c0040b5e201a488c7f092aa1fca28009438fcf0ba24b64a090a93168e502858105df0b70125c9f8051c244c01d807600e7⟩,
⟨1256,0x1b23d3703f81e00e006d8338152098,29,0x98f130c16602cd09570f7413142740a000ba24c2896c8a93168e5048581128728143c3c9fc93f3244c473424b85df0b704fc003b00ec⟩,
⟨1255,0xdd5e9b81f20e806d830413008103f81840b0039,34,0x9ee8f9a2296139c59f84e60fcc332c54b0b4a24463c2c78787ff1e983cb454f88aa0fc4196828e0cbe0f6a13145af0fe50cac130024b93f0244c03b003b00e7⟩,
⟨1339,0x1babd9169b81fc0f907803a01b60c906082600c2039,43,0x10041c384b10b0a2cfc8a5936527ba32dc7cd0cd517b6488c7858f0f24482a7c2ef87e20cb414703dd0cbe0f6a13145af065609804c28a0904e7168e136c24b93f027fa4fe49f99226142c01d807600e7⟩,
⟨1254,0xdd5ec8b4dc0fe07c83c01d00db06082600c2039,29,0xb3f22a6095427302a411ea14ec2738f0f153e177c26d93fd27f24fcc50b13fe28061f885a38fe50cac130024b93f0244c01d809880ec⟩,
⟨1254,0x6eaf645a6e07f03e41e00db06082600c2039,14,0x9d08e9820163fd02730fe524462a7c32b04c0092e4fc09130076⟩,
⟨1254,0x3757b22d3703f81e00db06082600c2039,29,0x98912ae263c2cb85a313562a4c57e84e626142d1ca090f0f280a489c54f85df09b64ff49fc93f3244c28583dd04c5092e4fc003b00ec⟩,
⟨1255,0x36442660b0036c10007f03081600a0020,13,0x98912ae263c2cb85a31e1e4ff49fc93f3244c2a7c03b00ec⟩,
⟨1339,0x3755b220a403c01b60c80308140032005,15,0x16c1520add11ea28589ff1403281c50049fe93f927e648980988076⟩,
⟨1413,0x69bb3a20cd03881840b005002680e806c02000c8044010005,22,0x2d008b503de004011e02bf260e4a9894f129a25324a6094b822b010a0f80077800b153e039c0988076⟩,
⟨1464,0x6eab4dc23007803801b60d006703341920b70548260122088,37,0xd8716f6342c747935f266642d09b4936611c014e061f0e0a197c3cb47a6051c1e1e3c305af13f0125846b0a07140127fa4fe49f99226215a4a18a02922727c401d807600e7⟩,
⟨1531,0x6eab4dc0f006d82600c2029,30,0x96492a704e419b00bf02a30980052434b92230ffe3d30796800816bc2c7c5809405244e136ca05049727e04ff49fc93f3244c285803b0131⟩,
⟨1464,0xdd569b84fc26607803801b60c905b82a4130091,29,0x99a09dc16e09ce0f9a1c542f548d611b61e1e4a18a02922728065028a07140127fa4fe49f98cbe16bc4fc070512260a3801d807600e7⟩,
⟨61,0x3755a6e13f09981e00db05b8260122061,41,0xfe510f03a6001e93a505484da447a8d4417a840382dc0e0a197c19582fd93fe09b6500c58f928628142858911851c280a489c9fe93f927e6489824b800816bc2a7c2ef93f0026201d807600e7⟩,
⟨1464,0x69b835214007c83c01b60c805b82a4130061,20,0xba204b45a508781fba3f9474c13a526d44da491193f3244c125c0040b5e153e177c9f80076⟩,
⟨1836,0xdebe9b81f20f006d832016e0a904c02440c204d,24,0xa80a904770ade187a16e0911800816bc4b649730fd71c14147026c93f3244c125c9f80a16026201d807600e7⟩,
⟨1849,0x34dc0f8070036c19a0c90548260122036,25,0xe9b17824e989c70f9a1c5438288fd92080a383c3c9fe93f927e61ee865f07b51fe848985ed8b5e27e001d807600e7⟩,
⟨1852,0x34dc27e07c036c1920a904c01c40c2036,28,0xb0a0a801c38739236c255c3ff8f4c1e5a48900040b5e153e177c26d0a16092e4fc09fe93f927e648984d587ba1e1e04c403b00ec⟩,
⟨1854,0x34dd9d108801c40c204f01d0080032011,4,0x46e0f801500131⟩,
⟨1852,0x1a6e07c03c01b60c905482600c2036,42,0x74d93a61a9a35107cd0e2a1c140e1c39f0cf9239a262439e129d28242bf494311fb2410488c28e0f0f280a489c3ff8f4c1e5a489024b8a9f0bbe1ee865f07b51fe848985ed8b5e27e001d807600e7⟩,
⟨1855,0x69b84fe0f9078036c1920b70548260122061,49,0x52a216845287478b6c26be4ccc6240a0126d24d989b293e227ba4e389c30d091a2e353465b8f9a19aa38a867c8ff423f6488c7968f4c1e163c3c7860a9f092e177c9f48bf2239a3f8470512260a382f5065f0b5e27e001d807600e7⟩,
⟨1865,0xdebe9b84fe0f9078036c16e0a904c02440c2050,37,0x9c60036501808a008e054840344770ade187a0afc2dc04d90e7e47ec50b120824464ff49fc93f3092e177c0040b5e27e04aa896c92e61fc23828913051c026203b00738076⟩,
⟨1868,0xdebe6e81b60c803080dc040019,18,0x8104ec27fc102c47a84d9142c4fcc91300ef098a0440955000816bc039c0760076⟩,
⟨1865,0x6f5f4dc27f07c83c01b60a904c02440c2050,50,0x92b0e4424883e0c8218cbf1f4e32f47478204186c1d30742135f1cb6425c9a0936a26d24d989b28ba6187a23b808807b50e922f507050fe123f648209118f2d1e9814709f99226153e125c2ef800b00102d789f811cd255401d807600e7⟩,
⟨1871,0x37afa6e13f83e41e00db04c02440e2061,22,0x26d8cc502fc2a5432b07492554285891193fd27f24fcc913049700102d789f809ab27d23c3c03b00ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1855,0x37ada6e13f84601e00db0608260122061,62,0xa202ef0a66278c4ee054909d827082058111098a0c983da8d090e7e38a859f0e9822963f947a60f0b1e1e502054f85df01de4fa45f911cd174c2f509ec9366274a4da461e8e0a1fc24a1828e100e24465014913865602fc00205af04db2814504824b93f027fa4fe49f98a16244c039c0760076⟩,
⟨1875,0xd4e69b834019008c036c19e0c00580260122061,15,0x23d461b012b1d1e21e07968f4c27e6489854f849700102d789f80076⟩,
⟨1855,0xdeb69b84fe11806d8260122061,36,0xe7e3f9c3a9935f26d22e9861e8bd41c1414709ff14031fc24a18807065602fc00205af04db2814125c9f813fd27f24fcc50b12262824488ca029227239a01d807600e7⟩,
⟨1855,0x6f5b4dc27f08c036c130061,65,0xb37152616882d18f9a03de23d4983929e043e4a6894b873e160232f832d0fe70f6a21e011e04c5073a1004150019b070e1cfc9f489890a383c3ca040a9f0ffe3d3079692240bbe03bc005928627fc500c807065602fc00205af04db2814125c9f813fd27f24fcc50b12262824488ca02922701ce04c403b00ec⟩,
⟨1413,0xdd569b84fc11806d8260120061,38,0x2c28b01080246d84ab8fe70f7421e0262839d0540066c1c38f0f0ffe3d3079692240bbe4a18a0292270cac05f80040b5e09b6502824b93f027fa4fe49f98a16244c01d809880ec⟩,
⟨61,0x1baad3709f81e00db04c02440c2036,5,0x3d0f6a1ee89130076⟩,
⟨324,0x334409803e81840b405802a80e006e02000e8050018005,5,0x14405de14cc4f189dc⟩,
⟨324,0x6f5b4dc118078036c130061,60,0x25644b5017704a00e5e225843c114b167c14e40a2054909d8017c4e1040b04360444262803d16023c2c78794080ffe3d3079685df01de4f649b30c3d1c143f84943051c0b0a1cfc8071223280a489c32b017e00102d7826d940a2824125c9f813fd27f24fcc50b122601ce03b00988076⟩,
⟨324,0x37ada6e08c036c130061,64,0x24a0411883f8bbf24de36506c38c311a1638a447a8b7c16f604ac3a98e8f10f03f9c0a2138d26be4e0899993bf26d24d989b28ba5174c30f45ea0e0a0b0a1cfc8070fe10cac05f88fd92231e5a3d3028e0a9f00102d789431405244e136c24b93f027fa4fe49f99226142c4ff8a01940a282401d807600e7⟩,
⟨1413,0xc803c419e0b00500244110087,3,0x345c7188bf2⟩,
⟨1433,0x37ac160078836c1a00b005682a414009104381840b0020,33,0xb460b3225509378b4a1b0e30c46859408153e500ca050b0d174c488c5d28bd424c85038a0093fd27f24fcc913051c1fc24a18a091405244e01d807600e7⟩,
⟨1425,0x1bd6d3703c41b60c00548260122061,58,0x5a50fdd0b2225508540e9811ea38bc71a0e290b3226182c28b7b1d1e4e949af933326d44da49b30ba618862f507f092231e5a3d307878a9f16bc177c26d849727e028589ff140328144c18953014424c85038a0093fd27f24fcc9431412280a489c70e051c244c01d807600e7⟩,
⟨1425,0xdeb69b81e20db0600260122061,52,0x24b641ec92f0b46158822607148271095023d415181490e6e05f032b0591099021e09118f0f1e1850209fe93f927e61ffc7a60f2d092e177c0040b5e27e04a18a02922727fc500ca05141225924a9c96b92a80288387028e1226026201d807600e7⟩,
⟨1433,0x3fc1f20f1073836c1a00b0,7,0x41ec92d925e24463c3c78600ec⟩,
⟨1855,0x13f03fc1f20f107703a01ca0db06803241820b0,20,0x1ef646d8435138021504f109e193c82190420883d051c1e1e3c30455115024ac01d807600e7⟩,
⟨1855,0x1baad3709f81fe0f106d83401820b0,40,0x270021c09e41133205840ac821901d20b01cfc922859924461fc428e07ff1e983cb4932140e280222a887f115011ea05f07f39286280a489c9fe93f927fc500ca0513f3244c01d807600e7⟩,
⟨1875,0xdbe6b233fc21108003f41f20f106d83241600910438090028008,25,0x8c0024255036488bf20de37c05db12800a383c2c78793f927e648980041264281c50149138bd51c5203b003b00e7⟩,
⟨1896,0x359010007883a01b60d005802bc11c04e,10,0x82a097c130c3c3078393f927e6489803b00ec⟩,
⟨843,0xcdd09f84302050b0036c1820a803f81f40c2058028813c040019,28,0x69611283e483291380155c22707ba13b813b04ab85a70a5a25644c78a161e1e4ff49fc93f3244c2a7c5af12b8152c039c0760076⟩,
⟨843,0xdeb69b84fc0f106d8260122061,71,0x491481611d5202c4f1c4be076827362fc82770986069612c454b0b3e0ea62d1839f8e2911ea0a8c0a4817c0cac45407f385911c3849909118f0c1e0e502054f85df27ea1fc428e07ff1e983cb4077800816bc4a18a02922709b6125c9f80a16281c50049fe93f927e648989ff14032814504895212a725524c18953014400ec04c407600e7⟩,
⟨1098,0x1bd6cdd07f03b01ce0b0036c1820a904c02440e2061,32,0x1384263425805a213162a482770b3e1d30452c7f28f0b1e1e502054f8b5e0bbe4a18a0292272806136ca051412092e4ff49fc93f3244c285803b00ec⟩,
⟨843,0x6f5b4dc27e06d8260122061,37,0x8960ba221e022513a527b24e609b4936626ca30f4705100e1fc219582fd8b010696488c913051c16bc125c2ef93f0250c5048a02922725ae4aa098312a6028801d807600e7⟩,
⟨1325,0xd3704401b60900388184040008,16,0xa920b2401703e007f648983ff8f4c1e5a00205af038724484fc00988076⟩,
⟨1855,0x69bb3a20f907880e8062011,5,0xfe710f019581ed83c1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1896,0xd3704401b609002800c0040008,16,0x9d8020c017022b244c1ffc7a60f2d00102d781c3922427e0039c0760076⟩,
⟨1900,0x34dc14009404781f20f106d81840a2037010006402200d,26,0x2b68fe7134a195819482b50aa2113835b84ec01080c38041808b00102d789f8073f0ffe3d3079692260262039c0760076⟩,
⟨843,0x37ada6e13f036c130061,69,0xfa223aa3308862924912a64e4c9cc939a1b600d40112076c19f246e485407ba0ed026184aa095711ea08dc02301410e7e499057f852d05400e1c1a58f0b1e1e3c3078387ff1e983cb491204970bbe00205af13f0250c5014913940e28024ff49fc93f3244c4ff8a01940a28244ae095212c925344a9c96b92a8028801d809880ec⟩,
⟨1900,0x6eab4dd9d108803e40c204f01d0080032011,9,0x73f15fe08dc39f02a027fa4fe49f98131⟩,
⟨1905,0x2000f107703a01b60d0067831816008e,7,0x4e609e18daf21043c3078380ec⟩,
⟨1425,0x37ada6e078836c130061,72,0x1ef425509e2103c1f0c25648161256203a166c922905423ae47543b88cf90ea623d4151814902f819588a80fe71c62164470e12642446502054f93f50fe21470077800809b62858a07140127fa4fe49f993fe280650285f903870ed8262494d12a702884a18a0292272824177c24b87ff1e983cb49131224239a0d2c5af13f0026201d807600e7⟩,
⟨324,0x1bd6d37036c130061,56,0x8943a3c9d2935f27b24e6068b936926cc4d9466a8e27187a2f50705100e1fc214ec32b098b0bf62c042c88bf2070e1db08e6898906964c1894d12e3254c4a9c0a212862814504891192260a3850149138a9f0ffe3d307969224092e177c0040b5e27e001d807600e7⟩,
⟨843,0x3755a6e07c83c01d00db068033c18c0c104c024411c061,23,0x4da89ce0c3d1b6019583a785fb1602488c913051c1e183c1ca02922716bc051087f0e1d27e001d807600e7⟩,
⟨843,0x34dc0f907803a01b60d006783241820a904c024411c061,58,0x6c38954081c40744ac88bf167e41543a4852a1890452c6d7897d1b604e349ec938226664e60684936a26d24d989b28a0019aa30f450b12231e163c3c7860f0727f24fcc9130a9f0fe214703ff8f4c1e5a177c0778497001005105ea90fe1c3a0d2c67c8b5e27e001d807600e7⟩,
⟨843,0x1a6e07c83c01d00db068033c1920c104c024411c061,18,0x26d817e198a19581a58a1624464ff49fc93f3244c125c0040b5e27e04aa80a20076⟩,
⟨1098,0x69b81e00db06002a0130061,17,0x4db160405f854a8656142c4ff49fc93f3244c125c0040b5e27e04aa80a20076⟩,
⟨1322,0xd3703e41e00e806d83401920c004c024411c061,21,0xe8f26be345c9b48cd5187a38287f0844a24463cb47a612260a382a7c5ea8b5e27e001d807600e7⟩,
⟨1323,0x3757ac8d3704702300f907803a01b60d00648304152091030808003200c,33,0x40b098a13b03da82ef21682cfc29592261e182a7c077800819aa28009b513de26ca452c9ec9366187a43f828e122316bc38749f80f0b1e1e039c0760076⟩,
⟨61,0x1b22d3703e41e00e806d83401920a904c024411c061,51,0x205409901c312ae13b04e110a80816044426290b4007a14e02959403142c3c3c78613fd27f24fcc9130a9f0bbe03bc24b800825544adc0a211cd069628009b513de26ca30f428e03261a12335487f122317aa2d7870e852a27e001d807380ec⟩,
⟨61,0xd3703e41e00e806d83401920a904c024411c061,43,0x255c2cd10a8152442d02958b3f09d02c08a05003d22960c989ec93de1a124d989b28a0019aa30f4911851c1e163c3c7860a9f092e177c95512b702882f545af10fe1c3a4fc08e6834b0a5401d807600e7⟩,
⟨61,0x69b81f20f0074036c1a00c904c024411c061,19,0x136c0bf0cc50cac00f42950a1624464ff49fc93f3244c125c0040b5e27e04aa80a20076⟩,
⟨843,0x69b81f20db06082a0130061,17,0x4db02fc331432b0a1624464ff49fc93f3244c125c0040b5e27e04aa80a20076⟩,
⟨1322,0xd3708843fc1c007f83e41b60c5060829012208f,30,0x4b691b612ae35d88540d7e216821908aa0f0f1e1847345f9101d0fe214703ff8f4c1e5a22a887f0e1d208648985f78b5e27e001d807600e7⟩,
⟨1266,0x69b81f20f0074036c1a00c90608260122061,43,0x13c829c052a229635489f113dd271c4d989b28f9a1f0628007e20cd5187a0d2c70e90fe24463c2c7878a9f092e177c5ea8bf217ec2fe080e8bef007a2d789f812260fe214703ff8f4c1e5a01d807600e7⟩,
⟨61,0x34dc0f907803a01b60d00648260122061,53,0x2ee027a13b020587ba236c361c02f8be300783a3c500935f1a9a4da466a8c3d1c143f84264044a10f013c880e91cd17f02fbc5f9003d24463c3c9fc93f3244c2a7c3f8851c0ffe3d3079685df01de125c00412aa256e05105ea8b5e27e0039c0760076⟩,
⟨1266,0x66e823811806d83300c205802080dc040019,16,0x5dc04f4276005f081600f09fc93f3244c03bc0040b5e098a039c0760076⟩,
⟨1322,0x34dc0f907803a01b60c90600260122061,40,0x219013a06a18ceb09b628042790cbe187a3828225087823f62858911851c27fa4fe49f99226153e125c2ef92aa256e05105ea8b5e27e0389c71307ba215a42a0715003d1e1e01d807600e7⟩,
⟨61,0x1a6e07c83c01d00db0648260122061,57,0xb4a0fcc16ac2740db7020442d00fd84ec08ce4f788bb040b08144d9465f0fe514003f1061e834b1c3a22a829510ad098a42a03dd0e2a1c4e00f45ea8a16244614707878f0c27f24fcc9130a9f0ffe3d3079685df01de125c005800816bc4fc0955130a028803b00738076⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨61,0xd3703e41e00e806d8260122061,26,0x61e8e0a0b7042b432b07b502fc1d3026c803d142c488c28e13f3244c125c2ef800816bc4fc095512d9028801d807600e7⟩,
⟨1256,0xd3703e41e00db0640260122061,26,0x3a7895715e81cb032b07b50f7405f83a604d9142c3c3c9fe93f927e6489824b85df00102d789f812aa028800f403b00ec⟩,
⟨61,0x69b81f20f006d8260122061,7,0xd2c2250ff409d000f49130076⟩,
⟨1098,0xdebe6e81f00db03080dc040019,28,0x102a0bb0215053909d801b002f89c20816086c08884c501de00205af12aa256e4a1c26d0a1627fa4fe49f9922601ce03b00988076⟩,
⟨61,0x34dc0f006d8260122061,37,0x5b054823d456d89ab0e781ee8225065627fc05f8a07140309b42bf49429287007a28587879405244e4ff49fc93f3244c125c2ef800816bc4fc095512e6028804c403b00ec⟩,
⟨1256,0x1bd7d91099846021d07883a01b60d005801840920240100074032005,25,0xb4a0b24417c4c489c212a8255c07f8044142c488c28e0f0f27fa4fe49f99226153e4c28a0182a400ec039c09880ec⟩,
⟨1256,0x1bd7cdd03e01e20db06402e01600a90488184040019,50,0x8e209e5167e2d282d005a20b46113c12004ec09d008f048482a427b223d49b5136626ca4ff88050c4328064a1494312871e16501491393fd27f22a7c077800816bc4c2815f84d927e6489850b12aa1c681ee83a60f0f01ce03b003b0131⟩,
⟨1256,0x34dc0db0640260122061,49,0x126e167e50287ee840e28063a609ff006c274a23d401e136a26d204ac2640c3d10f02bd07f384e81fae19583da817e0e98136450b122327fa4fe49f98a9f0bbe03bc24b800816bc4fc09550144161a387001e851c244c01d807600e7⟩,
⟨1266,0x69b81f20db0548260122061,44,0xf7413c88db0d87239a28045f18c3618702dec747938d26be4ccc43c136926cc4d947f38b9f17583f849118f2d1e983c3c54f84970bbe4aa895b81441c3814709130bd516bc4fc071484e8007a01d807600e7⟩,
⟨1266,0x34dc0f906d8260122061,47,0x37c03648b3f0da450282b781eb112e2d2826d873710f01a300bf04c002920d2c32b04f2142c48209fe93f927e6177c9fa87f10a381ffc7a60f2d01de125c005800816bc4fc095512d902884690274003d244c03b003b00e7⟩,
⟨61,0x1a6e06d8260122061,38,0x5fe11cd274c4e388db0f9a0e7232f832b07b50f7405f822504da09e446902740e1c007a2858904051c1e1e4ff49fc93f3244c2a7c24b85df00102d789f812aa028801d807600e7⟩,
⟨1098,0x34dc0f806d8324130061,55,0x2d1c8a903ad0fcc37189af93691f882e7c5ed863a10f01f8832b07b50f740e740cd817e0894136857e9286250e2858911851c1e1e501491393fd27f24fcc9130a9f0ffe3d30796800816bc4aa829682a0070e489024b803d253a05102ef93f000ec03b009880e7⟩,
⟨1256,0xd37050023011007c83c41b60a90480184040019,18,0x4d104a8073a132043c07681fce1cfc91307ff1e983cb4150038724484fc003b0131⟩,
⟨1266,0x34dc0db06482a4130061,44,0xf4c351c65f04e61f9e1ed42338878043608f01ce819b09b62c0857704e817b62858911851c27fa4fe49f9922601de00205af12aa25b214b415003872448125c01e929d0288177c9f8044a026201d807600e7⟩,
⟨843,0x1a6e06d8324130061,28,0xed026881e0068c02fc0d2c32b04f20894482091307ff1e983cb42ef800816bc4a74955014405400e1c01e9224092e4fc003b0131⟩,
⟨1098,0x1a6e07c836c130061,46,0x66490b22742139874c05b816042bb87f284e815e84ff49fc8a9f25b214b4150129d03361ed43a605df1f9e21e01ce8387007a489028e065602fc13641a593f3092e28580040b5e27e04aa80a2122600ec03b00738131⟩,
⟨1254,0xff07903c41d00cf066830416e0b00530258080036,4,0xef841b88591152⟩,
⟨61,0xd37036c130061,68,0x167e1688837898f075a2d1c27311b9239a26244ab8954012623d49ff100a28062bf49429286250e11287e78cbe0802119c43c06560f6a1ee811e039d02fc0afc3a604d9069614b41500387007a4c28955129d028803bc00405df092e2d7891213f0142c488c28e0f0b1e1e501491393fd27f24fcc9130a9f00ec04c407600e7⟩,
⟨324,0x69bc1b60c803080a0040019,48,0x2022338486287b6158a1f9c31c829524dc2a744848b0225001ee80d5022202560a900ea82c411ec488c28e0f0f27e448984e991fb24104aa89731412281420080040b5e24704a1ca018a9f09b84ff89fd8a1600ec04c407600e7⟩,
⟨843,0x6b242020f106d8184040019,29,0x2400b4e13b00360a20026a10b059f926e1694274c8fd920825544c28a09140a01de00205af1238250e500c54f84dc142c039c0760076⟩,
⟨1098,0x36a1a9d0e603c41b60c903e81840b0014,22,0x4a90955156e06b00e7042c1e163c1c4e991fb24105048a05000816bc48e0943940327fc2a7c03b00ec⟩,
⟨1254,0x69bc2000f106d83241800b705481840b0014,24,0x218a49208698f0d25002cfc22513dd27a44e5c670940f27f850285af1238153e3f84943940327fc4fec0760076⟩,
⟨1256,0x34de26611804001fa0f106d8324152087,24,0x1aa433ec8b292482318471078690cc27ba4e389c311fb1e163c3c8d512231fc22f6c940128728064ff89fd80ec⟩,
⟨1266,0x34de23107883241740a9,11,0x405c7dd8fbd1f8a503c9fe0fe1250e500c9ff13fb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1098,0x1a6f078836c1920c00548184040019,26,0x59f844a09d04e5c27910a809cc0d2c28e140f27f85028077800816bc48e09439403153e13709ff13fb142c01d807600e7⟩,
⟨1254,0x6b241b607d0388184040019,28,0x8aa08f027605a700d8288009a8a920858274c8fd920825544c28a09140a01de00205af1238250e500c54f84dc142c039c0760076⟩,
⟨1256,0x1b50d4e83f41b60c906002a40b004501d0080032005,31,0x1ed87ed07e72392132055b8955043600f00d781ac00d814709f9122613a647ec90412aa282450288d5122325004a1ca0193fe026201d807600e7⟩,
⟨1322,0xda86b241d00db06002a40e20610220080032008,46,0x4783720ed21e08280034004801ed827609ab0fce00e83dd04c80fc0086c11e003c0a383c3c9f9122613a647ec904129d2554504840100ef00102d7891c0a9f09b828589400b3f09cc5028943940301ce03b003b0131⟩,
⟨1323,0x6d830016e0b005482600c2036,56,0x186c4734747895726be16689b4878219ae33547968f4c1e1e3f849400387054014a82740b3f09cc200857d044a28124ff49fc93f3244c46a80a2017e09b828580040b5e25545048a0512230bbe503c9fe0497244848e0943940327fc4fec01e8a9f0f7401d809880ec⟩,
⟨882,0x36c1800b705482600c2036,53,0x45509d8168c20502be112c13201b9052b13561ee8787930a01de0a8029504e8167e13984010afa089450249fe93f927e648988d5014402fc137050b000816bc4aa8a09140a2446177ca0793fc092e48e0943940327fc4fec01e8a9f01ce03b00988076⟩,
⟨1256,0x35920db03080dc040019,19,0x13b0081040b098a4aa8a09140a01de00205af1238250e500c54f84dc142c039c0760076⟩,
⟨882,0xdb05b82a4130061,44,0x1fb6430c9ec13dd22a63c1059f84e615f43f9c7f183720a384ff49fc93f3244c503c9fe1409235405100bf04dc142c00205af12aa2824502891184e80bbe125c91c128728062a7c9ff13fb007a03b003b00e7⟩,
⟨1254,0xdb06082a4130061,46,0x6e30e0f26c04f7442c0f04167e139857d0fe71fc622a87968f4c0a384ff49fc93f3244c503c9fe1409235405100bf04dc142c00205af12aa282450282ef849724702a7c9118fe1250e500c9ff13fb007a03b003b00e7⟩,
⟨882,0x6d82a4130061,48,0x8aa13b02d1840a13560af844b04c815f421d822504e60f6c0dc89118f0f27e44ff49fc93f3244c502498500ef028805f826e0a1600102d78955141228141ee827405df092e48e09439403153e4ff89fd803d01ce03b003b0131⟩,
⟨1098,0xd6489981f40710308178082020,6,0x280089613562a7c0738076⟩,
⟨61,0x36c130061,60,0x38627844aa8ab720de41e4325834b1604112859f840e08aa01b071504ec081400f00cd82be099618e466383720f7413a08d5014402fc137007780080bbe125c5af12aa24705048943940a13a6500ca0793fe27f84fec01e8a9f23f628589041223244c14707858f0f01ce01d80760131⟩,
⟨324,0x35920db05401c00c003801b00a0040019,25,0x2a411ec09508cd8a7f0c6419589130f0b1e182be45888b20244648e494391e20f742a3c58114031e1e04c40760076⟩,
⟨382,0x20c02080e8062029,4,0x5b819883330131⟩,
⟨324,0x35939ba06d8300150098038010406c020,42,0x2b781eb02fc1db80a40813167e2a1412a02a30292051000580ef0010125c5af08021e163c304e991fb24104a1c96c941228142be45888b2024461f788f107ba151e00f458114031e1e01d809880ec⟩,
⟨324,0x1ac906d8300150098038010406c020,31,0x11e812a07e9054a1a7047b119b14fe1ed032a13f0028847883dd0f0b1e1e3c3057c8b111640488c91c8b02151e00f494394030fbc01d809880ec⟩,
⟨843,0x35939bb06d83001500980380104040018,47,0x6144aa86c11a0015bc917881327164f7837d0b3f27644ec05428a860512466c8c680080df82d9839893ea08f412587858f0f1e184b64a09140a15f22c44590122324722c08547803d250e500c3ef014427f64fc003b00ec⟩,
⟨843,0x1ac9cdd836c1800a804c01c0082020,30,0x2b786d203d61ad83988269082005244ed0000048e0838151842e069619504e991fb24104aa896612d928245028a0187de028801d80738131⟩,
⟨882,0x1babcdd03e41e20e106d8300150055024010407803801b80c0040019,37,0xb3f0a74470c177119b12aa022447b13fb0c5019580f58132029613b037585560ade48987858f0f1e184adc96c941224724894401042f27da3cb4005800816bc01d807380ec⟩,
⟨1254,0x37579ba08003c41d00db054012008203d01c00dc040019,27,0x37c047b062b0cac0e1c15c8098167e13b036908130a6448989551412244810bc9f68f2d27ec48940040b5e01d804c40738076⟩,
⟨324,0xd64836c1800a804c01c0082020,56,0x16d8420467c0d09278c4e2c9c18bf826804ecc9d913b01aac2ee05430384233646341c388f607b21cdc3b4837209cc043c004049716bc4890401034b02881f7850b12261e163c304e991fb24104aa8a09140a15f22c44590122324722c08547803d250e500c03b00ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨324,0x6b241b60c005402600e0020,66,0x4a686c9070e255404480a402640c58276139305724ec43db0a860512463447b00150a26133c45b0149048e0950004042f054613009fa849716bc48909f693fb0c7221d843b8878028848e457c8b021e5a3c2c7860f0727e44898547803d13a647ec904128716222c8091192aa256e5048a05140301ce03b00988076⟩,
⟨843,0x4a01b60c005402600e2040,13,0x282054619ac260049710041a5031c887710f0489803b0131⟩,
⟨882,0x3593a6fcbb04001fa0db03000e006002000c8050010005,29,0x85045c0e1c4aa8e02230c26d447b0a6723b2133c784824704a83c2c7860a8f13a647ec9041287253a4aa8a09140a28064fec0760076⟩,
⟨882,0x6b273740db06002a0130020,43,0x2a14714119b23540e1c47b02a005480dc832b01210aec15fc0040735085e125c5af122410044fb479692261e163c3c7860a8f007a4a1ca078b111640488c3ef034b02884b30a09140a280604c403b00ec⟩,
⟨324,0x35920db06002a0130020,36,0x150a38a08cd838711ec1fcc24b02a1054a13f02bb02c0050419b834a065427e00dc83ef034b02883c2c7878f0c151e00f494392cc25b25048a05140300ec04c407380ec⟩,
⟨324,0x1ac906d82a0130020,35,0x47888540a8121542be4581025409980a8c3ff04960cf819509d813ea16bc2d905af8b66198e43f80a20f2d1e983c3c547803d250e500c5888b20244601d809880ec⟩,
⟨882,0xd3783e41e20e106d8324152060,11,0x4ed454304f22336463428e0f0b1e1848e407600e7⟩,
⟨1254,0x6b241e20db06c0340152060,14,0x5b20ce4276a2a1828e0f0b1e183f8491c8a8f250e500c07600e7⟩,
⟨1254,0x35920f106d8360152060,14,0x7ee8fd82150478827312231e1e3f9891c8a8f250e500c03b00ec⟩,
⟨1256,0x6b273760f106d8344130020,33,0x3da0b060e1c23d049604a81eec4aa82b10f7446f871911e21e5a3d30787929d2824502827308771fcc4fec47b037202884a1ca018a8f007a4fc003b00ec⟩,
⟨1322,0x6b241c20d90248104040019,6,0x12a02a409904a1ca018131⟩,
⟨1323,0xd64e6ec1e20db04c0240040008,44,0x12aa41847e8003007b44d809ae03871b8a488c7968f4c253a5048a0513fb08f4002053d0ce416cc4fa824b052a11ec0dc89f808771fcc139828e0fe102883c2c91c8a8f250e500c78604e8007a03b00738076⟩,
⟨1325,0xd91ea741c20db06802a412208703801600aa044,31,0x43e821e93d012aa4da09b2908215e22e945d00c3d0c962f5028e13fd27f24fcc913140a0d583f84806922324722c0894380f3001001d807600e7⟩,
⟨882,0x35939bb06d82600e0020,30,0x29582b10a5a06a80040b6627d4125829504e811ec0dc89fd887727e03cb47a609d323f648207f30a8f250e28042730b022806051001e8076⟩,
⟨1256,0x35920db04c01c0092020,52,0x19984d789ae8dc514f414b46720fd823c43f549fd87b60f7421d843c01aa021e14a850b12231e5a3d3028e0f0b1e1e3c309f9122613a647ec90412aa282450287f08fe624722a3c9438a0109cc2c08a018144007a125c0040b5e06e401d807600e7⟩,
⟨882,0x1ac906d82600e0020,33,0x52d1c6401b00cd8254099021e047a88f609d0002024b8b5e23360dc850084e616044fcc91309d323f64820955141228143f980a20a8f007a4a1ca018076⟩,
⟨596,0x6b241b60d904c0244090020,49,0x30027b2017c9b30254057e30f42bb04c827ea125c705072f10f01fc43ff93f011ec48688cd8a011e5a3d30913051c1e163c3c955141228143f8480692231fcc0510547803d250e500c0040b6627d40dec2048372026201d807600e7⟩,
⟨1256,0x3593a6e07e036c130020,19,0x15d826404970e5e21e03ff93f01e5a3d30913140a1fcc0510547803d250e500c1b90076⟩,
⟨1323,0x6b241b60d004c0244090020,47,0x1c444aa898727f61d8c7fe8b8724ac48f45e18c4b19d62eec9e9138e19ce383c47b04e8150a09505ea0b6627d40dec20491fb0a383c2c7878f0c151e00f4a05140f16222c807f0900d02884a1c911940306e401d807600e7⟩,
⟨1325,0x11683841b60d80680300130090,5,0xa5126be4ed001e8076⟩,
⟨1325,0x6c8f4de0e106d83601a00c90548260120087,24,0x1a823e1066191651786355c6aa138b27064ec8528936019ce2f6c8fd803d1fc2403491193690a5a3f989438076⟩,
⟨1325,0x6b241b60d80680260090020,22,0x52893b026b82d7c29688f609d02a147858f0f1e1840349118fe602882a3c01e9287280614ac03b00ec⟩,
⟨1323,0x35920db0680260090020,24,0x73a125c43c13f011ec466c500852d06ee14ac7968f4c244c4aa8a09140a1fcc0510547803d250e500c1b90076⟩,
⟨596,0x35920db06c8260090020,23,0xe7424b887827e00ddc47b0254233628047968f4c244c4aa8a09140a1fcc0510547803d250e500c1b90076⟩,
⟨1325,0x6b274dc0db04c02400a0020,23,0xa803b404970e5e21e03ff93f0244c4a74a09140a1fcc0510547803d250e500c1bb8f4c1e5a0dc80988076⟩,
⟨1336,0x6b241b60d805b826012004f026810406e020,22,0x6e28a6726c03c247ee85760e221eec3a112231e5a3d30a050fe602882a3c01e928728060dc80760076⟩,
⟨1336,0x35920db04c0240090020,40,0x620a8000403df092e2d7840108770a7042a03dd098712aa46388c4118611ec4fec29683771e5a3d309130f0f253a5048a050fe602882a3c01e928728060dc84da852b04a804c403b00ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨596,0x1ac906d8260090020,34,0x53d8f090e2213a039788780ffe25544c388f511ec38b87010e301c5014e012a052b1e5a3d307858f0c27e64898a050fe602882a3c01e928728060dc80760076⟩,
⟨1256,0xd6483f01e80db04c0104060020,32,0xe2e42bc486882c0f681ee824b85810f76132044f0576167e3c3c78612d92824502880692231fcc0510547803d250e248412a0b2006e4500c03b00ec⟩,
⟨1323,0x6b241fa0e806d8360122060,12,0x1c04299c5428f091e163c3c786123c250e500c54780ec⟩,
⟨1336,0x6f5f4de0e106882440e206802c0154092005,11,0x2ac00e208c412aa261c0d90e2e1c6026d497313fb⟩,
⟨1339,0xda86c8f4019bb08003f41f40e805482440e206802a8134082005,13,0x13dd207c3dbc7c206c80c542adc0c301c4250e5048a0506ac⟩,
⟨1425,0x10007e83e41d00e506d8334152091,9,0xf6f1c124f7478711c91f08147007600e7⟩,
⟨1464,0x68033760fd074036c19a0b8054824410e02c,10,0x9b30e06187a1b2031512230a381ab007600e7⟩,
⟨1322,0x6b241fa0db04c0244082020,48,0xdb017e00a705b813c22adc2c889550a764fd89fd87f227e011e824b852a0a5648f028e0f0f151e00f4a09140a281e2c447f0900d02884a1c91189211640500c0d5000816cc4fa81bd840906e4274c8fd920804a801d807600e7⟩,
⟨1323,0x6b241b60980400104076020,14,0x26404fd08f44b64a09140a1fcc0510547803d250e500c0738076⟩,
⟨1256,0x35920db04c0244082020,34,0x12382a40990133c24b872e0a5622782740b3f0a544aa8a09140a01e6274c8fd9208038400205b313ea06f61024a078b1124464a1ca01825406e42c800988076⟩,
⟨891,0x1ac906d8260122020,32,0xf7424340878072092e21dc274000816cc4fa81bd8409142c3c3c4e991fb24104aa8973141228143f980a20a8f007a4a1ca01837204a801d809880ec⟩,
⟨324,0xd64836c130020,46,0x19e054a0d6c11b4042002500102d9811802f827d40f6843b847a092c125c21a8513116c0b1c110852d07e20ac41bb837b04a80dc87f30144253a5048943940a13a62a3ca0191fb142c48207968f4c007a01d80738131⟩,
⟨596,0x36c1300900388124082020,35,0x26e826780a0163e086895314120a924a6494b929d0ae81da01f88a1627fa4fe49f9800816bc132039787ff244c0a801bb8f4c1e5a125c9f813fb27fc05100988076⟩,
⟨689,0x1b609804801500a004802080c0040011,27,0x2358050021a25f84a982a492990ae81da07968f4c27fa4fe49f99226007a00205af04c80540125c9f813fb27fc05100988076⟩,
⟨882,0x20d03001640a80480208064022005,4,0x11ac028097e12a6⟩,
⟨891,0x69b81b60d0064831812007103001640a804802080dc040019,44,0x235a50486ab12aa161002603f684ec113e2d2802105d1263e4a6496a8372099a280450b0f0b1e1e3c30a02922727fa4fe49f9922400102d789f808aa09901cbc3ff922605400ddc7a60f2d00ec039c0760131⟩,
⟨689,0x36c1300900388150082020,46,0x144919b0afc2a388d6928628144b5ca0912a825540e741bd8cf921501ee84c3040407f226d41588f0f2810501491393fd27f200f45af04c8092e4fc039787ff27f60ddc7a60f2d11ea09509ff014427e6489803b00ec⟩,
⟨891,0x34dc11906d83241200710300104040019,41,0xf0a167c47648cd88a7113c26d42bf0a8e0ba21da08d6928628144b5c94d141225504a9c9550f0b1e185020a02922727fa4fe49f988aa09902c3439787ff244c0a801bb8f4c1e5a03b003b0131⟩,
⟨925,0x337426708c036c0b80410180080032011,22,0x96b92b50ade029029904ec013011883dd000816bc22a811d84c8085e4fb479682a001ce03b00988076⟩,
⟨411,0x1b609804801c4082020,51,0xa245a507b5235a4a182a6009825ae50482a4929b253a15d03b40404231c0e7426689d91402066c1bd82b111ea095015003771e1e501491393fd27f24fcc01e800816bc22a8264049727e01cbc3ff8f4c1e5a4fec9ff0144244c01d809880ec⟩,
⟨596,0xdd504001c20db06c03401920b7,10,0x14491ad250c501491393fd27f24fcc9130076⟩,
⟨689,0xd3767442500e906480c0032005,4,0xcac046c7fa0ade⟩,
⟨891,0x10007403841b60d8064824410e07c,26,0x12a0b3f21503c388db116f22c2490467d91cd1aa8349862592231e1e2f549c593b227b24ec48ec8e281e163c300760076⟩,
⟨925,0x34dc100070836c1b00c904881f0060019,15,0x4b30a0902b1235a0deca02922727fa4fe49f9922600102d789f80076⟩,
⟨1256,0x35380db04882040e206002c8104040019,42,0x5338e0224202a14806865602d84b302bb1412250e50284e104cf09a223d41ce889e169428589118f0b1e1e3c309fe93f927e6002045504c80e5e1ffc7a60f2d244c13345008b5e27e04fec0760076⟩,
⟨1322,0x1b2206d8164092019,9,0x9c2099e134450b13fd27f24fcc9130076⟩,
⟨1256,0x1ac806d82440e206002c8104040019,67,0x1c404c8095415502cf88b08ac2150a35502770ceb1c5023d4295138d27304da49b28c3e17a838288070fe10cac0474a008b1f250c502898b12c828244b6096b12d525b2174427404cd140247ec911851c1e163c3c7861408280a489c9fe93f927e600205af13f011542c3439787ff1e983cb49fd93fe244c01d807600e7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1323,0x3755ac806d83241220710300104040019,65,0x710262c2cf84aa12d625b226408b085d1156435505a50ac2271a47642770ceb26d24ec89cd0c3e19b838287f08656023a15d45428e282336503854711ad28024a18a0511fb244614707858f0f1e185020a02922727fa4fe49f9800811541320586872f0ffe3d30796922617aa2d789f813fb27fc01d807600e7⟩,
⟨1325,0x8003fc1fa0f807403941b60c906002b815a0a9,19,0x44b08510f3027bc4f247ed937a27b04f7481f125024103d3028e0f0f1e1803b00738076⟩,
⟨1325,0x6f5f59010007f83f41f00e806d83401980c905482440e2041,37,0xbbf271c4e189b28f9a188232fc923852d0dee1b2435b818612a847ec91193fd27f24fcc9fa87f10ffe3d30796800811542f545af13f01c1448989fd93fe0a3803b00738076⟩,
⟨1339,0x37afb4ed3703f41f00e8072036c19a0a904881c408200c,25,0xe060d924d981810c41156c491ca02922727fa4fe49f98b5e27e04fd43f887ff1e983cb470512260a3803b00738076⟩,
⟨925,0x6f5f645ac808003fc1fa0db06482a4122071030010403200c,37,0xf7527b447248b08fc61f08495c29d852d281c4a148cd839d1c502a3878593fd27f24fcc5a202b125981cbc3ff8f4c1e5a00205af13f01c1448989fd93fe0a3803b00738076⟩,
⟨925,0x1ac806d83241220710300104040019,47,0x4da861e93dd1fc20c00943839d168e382844f8b4a0cac017c2e882b102160afc01e12d925984aa82bb14120a56488c7858f0f27ea1fc428e000816bc4fc045504c80e5e1ffc7a60f2d27f64ff891304e8026201d807600e7⟩,
⟨411,0xdb04c01c4082020,63,0x42c03eb101127bc4a0085407ba26d44d9459f090d187a229c44f0b4a1c14403802d0fe10ba205f058f928625ae504895412aa048e0a9047a839d09d0066c5868a16244614707878f0c2810501491393fd27f24fcc913003d085e4fb4796800816bc22a8264049727e04fec9ff014400ec04c407600e7⟩,
⟨925,0x1baa07e83841b60b0054824410e070,26,0x87d108121044f405d2936826ca2f505768e322446147093193fd27f24fcc9130fe124722c049431405244e01d807600e7⟩,
⟨925,0x6eab5902090a404401fa0e106d81c00b00490208080028008,37,0x106f136a25503b4009507b60e1c1ce8f0b1e1e1ffc7a60f2d244800205af13f024c65038a009239250c3f485809405244e4fec9ff051c02f84ff49fc93f3244c01d807600e7⟩,
⟨1256,0x6eab5900f1070836c12007d0248104040019,58,0x9228cd80b322d1883109b5114625503b404a8012a0f6c1c3922328101ffc7a6122400102d7845512631fc25038a009239250c50149138fd20a3805f09fe93f927e6489895512a525c64a6895392d72550091c295140a085e4fb49f813fb27fc3cb415204c8026201d807600e7⟩,
⟨925,0x1baad64036c0e00600248104040019,66,0x5a3125b114649242b4103c00703480840908212a84ccc5d2906226cc4d945d68bd415da38c82740813167c0e7496b929a25c64aa095392a52554091c7e912391fc214a8547017c24c62c04943140a24461470a041405244e4ff49fc93f3244c10bc9f68f2d00102d789f813fb27fc22a826402a4026201d807600e7⟩,
⟨1256,0x69b828011006d824008203c01c008002e008,18,0x22a04ec0ade01081ed8387244c1ffc7a60f2d244800205af13f01154039c0760076⟩,
⟨1323,0x3757b23d3703c41c20db06c01f40c004101c008002e008,33,0x11cd236c475c8381082168e4f182c393b30f6a42a05430a7f1c3838c82740813244c14707858f0f1e1822a894e92d9282448e49309223250e01d807600e7⟩,
⟨925,0xd64036c0e00600248104040019,47,0x1cfc1c387681c6426d45428b3f0a5649845811287136e14a82678a01047612b401e12aa253a50481ce82a4142c488c7858f0f1e184ff49fc93f3244c1ffc7a61224085e4fb4796800816bc4fc09fd93fe099004c403b00ec⟩,
⟨1323,0xd9183a01c20db06c03400f8060,8,0x150a2cfc943940a1e163c3c78600ec⟩,
⟨1325,0xd3704601f20f107403841b60d806801f00c005c0220080032011,26,0x2760098004a1ed459f0289150a48e49130f0b1e1e3c30a041405244e10bc9f68f2d00102d789f802a001ce03b00988076⟩,
⟨1325,0x6b2023011007883a01c20db06c034012007c0300104040019,48,0x13a18084aa04e823864b6459f857d28244a1829688b60a24270811d8246007828587858f0f1e18501491393fd27f24fcc21793ed00102d7845504c807b648983ff8f4c1e5a0a801c3922427e04fec9ff052b00ec039c09880ec⟩,
⟨1325,0x359011007883a01c20db06c034012007c0300104040019,14,0x5429286167c5048955052d1e163c3c7861408280a489c03b00ec⟩,
⟨1339,0xcdd05002200db048010407803801b80c0040008,11,0x1558276056f008448900040b5e1154039c0760076⟩,
⟨1464,0x337411006d824008203c01b80c0040019,31,0x29027605120130091801e140a254c4ac8a0912d525a84b6429d93fd27f24fcc913042f27da3cb40040b5e09900a801c3922401ce03b00988076⟩,
⟨1489,0x6ea81e20e106d83601920b7,7,0x48e412a1286280a489c8c68076⟩,
⟨1325,0x1ac808803c41d00e106d83601920900300104040019,27,0x13a011d92d9255450482e887b50b70204c296842f27da13201ed92260ffe3d3079682a0070e48909f813fb27fc46340988076⟩,
⟨1325,0xd6403c41d00e106d83601920900300104040019,48,0x148204c2760b3e089c14483da8a850476091801e05d1250c502895312b228244a6494c129d0a5a3c2c7878f0c2810501491393fd27f24fcc913042f27da3cb40040b5e09900a801c3922427e04fec9ff118d01ce03b00988076⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1325,0x6b201e20e8070836c1920900300104040019,21,0x141225544a18123919b140214b4a029227085e4fb479684c805400e1c91213f027f64ff80988076⟩,
⟨1464,0x1ac7070021c0c00410100064028008,8,0x2554091ca090a012814133454704c8⟩,
⟨1256,0x1ac8074036c1200700300104040019,44,0x10262cfc2740a850476012096c92aa253a466ca090afd15dc14b42dc02a007b60e1c7858f0f1e18501491393fd27f21ffc7a61224085e4fb4796800816bc4fc09fd84c811ea0e749ff13f3244c04c403b00ec⟩,
⟨1325,0x1bd7dd5e9b81f20e8070836c1b00d002e0104078038018008002e014,25,0x8905dc1b24276082908a80a242b7857f244c4fd43f8851c0ffe3d30796800816bc4fc045512b725b2039c0760076⟩,
⟨1325,0x6f5f757b22d3703e41d00e106d834019207d0208080032008,38,0x278568169447649d90cdc0e6e1da42968512138408ec123003c142c3c2c78613fd27f24fcc91307ff1e9810bc9f68f2d00102d789f808aa09904aa896c919b102601d807380ec⟩,
⟨1325,0xdebeeac1e00e806d8260082020,54,0x3b18b870afe48f4874925617764f40675936a26d033587050fe10cac01942968b3f150a38a08cd887e16042be857e91fb244614707858f0f1e18501491393fd27f200202640bd509d023d41ce819b092e00f49f9922616bc4fc09fd93fe028801d807600e7⟩,
⟨1489,0x3757a6e0a003c41d00e106d836019209102080e0050020,44,0x1a0034809c70ceb26ca3e68621062e0db61ed42b485680b0e204c5a38b3f247648e85a511d927644cd099e8cdc0cac47ec9118f0b1e181fc43ff8f4c1e5a22a85ea8b5e27e038a470e051c244c01d807600e7⟩,
⟨1489,0x1bd7dd5e9b81e20e8070836c1b00c90488104040019,23,0x204c1bd856f0afa07ac39b81490d58174491307ff1e9810bc9f68f2d001600205af13f01154132096c8076⟩,
⟨1503,0x1bd7d916b202000f107403841b60b004401f40ba0580100074032017,26,0x7eb87b5174011484aa09c20a6e04d450b12230a384ff49fc93f30cac042c955000816bc4fc091313fb27fc01d807600e7⟩,
⟨700,0x37afb22cdd036c0fa05c02c0110082019,21,0x42a13c6270808284ec057828589fe93f927e6489821793ed1e5a00205af12aa01ce03b00988076⟩,
⟨261,0x37afb22d6403c41d00e106d82440fa058020808003e019,41,0x95420c42d284af8c420b1827083da8454020a102c50b122327fa4fe49f988aa25b2387028e040a0cac042c9130813057801b0123842f27da3cb495504c800102d789f813fb27fc039c03b00ec⟩,
⟨261,0x1bd7d6403c41d00e106d836419209103e8104040019,46,0x2c291cd1a8c255c3da87ba08a43da44e105df0a6e04d42760105057828589118f0f27fa4fe49f98bd51c3814702051287233601b0123842f27da3cb4264065602162804955000816bc4fc091313fb27fc01d807380ec⟩,
⟨261,0xdebeeaf5900f107403841b60c90488104040019,38,0x5b80cfb189440609238df020f041bc91d0b3f020a119c205119b140217447858f0f27fa4fe49f9842f27da3cb42640bd516bc4fc09550e291c3814709fd93fe244c03b003b00e7⟩,
⟨261,0x6f5f7560e806d8260082020,63,0x1ee82c491b61862361c8e68b7b17c61614747935f26662e9466a936926cc3f842168656281e019458885b814642a3854601051c3838a429692231e1e4ff49fc922427ea1fc428e07ff1e9810bc9f68f2d001022a85ea84e811ea0e740cd8497007a4fcc9130b5e27e04fec9ff014425b201d807600e7⟩,
⟨700,0xdd569b81d00db06482440e0060,37,0xd10210249149e31336268033ec5fc13b3276a35585430e1c1c5248e48cd8a8e16024a18a0512231e5a14707858f0c280a489c9fe93f927e648985ea8b5e27e001d807600e7⟩,
⟨261,0xe806d8260082020,16,0x20a504815e04e811ea0e740cd849727e04fec01e93fe02884fcc9130076⟩,
⟨261,0x6d8260082020,22,0x8d60afa15fa469008288f5073a066c9119405244e4ff49fc93f3244c00f424b93f027f64ff80a20076⟩,
⟨411,0x34dc0e906d8324040019,23,0x46b057d0afd0cd80b00a090656235a3fd08d21223280a489c9fe93f927e648983ff8f4c1e5a2b780988076⟩,
⟨700,0x3c01b60c8060821c0e0060,12,0x198829f857e9223280a489c52713fd27f24fcc9130076⟩,
⟨925,0x34dc0f907883a41b60c10300124040019,22,0x955024709805048295065624c6331453f122327fa4fe49f9922616bc10bc9f693f01e5a0a900988076⟩,
⟨925,0x1a6e07883a41b60c10300124040019,20,0x2161958955100a282414a89429286250e0e74a02922727fa4fe49f9922600102d789f80076⟩,
⟨1106,0x7c036c0e20680248080032005,24,0xf742434087005925cc4aa8a0714120a544a149431287142c3c3ca02922727fa4fe49f99226054801d809880ec⟩,
⟨411,0x6a701d20db0608180040019,19,0x331053f045205780e7447a819b15bc488c0040a4e27fa4fe49f9922616bc4fc09fd8076⟩,
⟨925,0x7c83c81e00e1064030410e060,2,0x6620a7e⟩,
⟨1106,0xdb064030410e0710300124040019,12,0x8a42b6c1ce8b0d2446002052713fd27f24fcc9130076⟩,
⟨1256,0x35900f807883a01c20db0248100040019,55,0x407c3b88cce199033645ee0bd2239a41885d0095712a8024c1a911e20f6a1ee83f10656057e043801e010b25545038a09052a250a4a1894392231e1e501491393fd27f24fcc21793ed1e5a00205af13f00548423428e114c10f048989fd93fe00ec04c407600e7⟩,
⟨1106,0x6b201b60c80300100040019,26,0x955010b282414a832b017c198a29f827402bc08a423d49118008149c4ff49fc93f316bc4fc00cd8878244c4fec9ff0076⟩,
⟨1256,0xf907883a01c20db0648304160060,17,0x124f210443988ce93c6279e4ecc9d913b0150c43f88cd8f0b1e1846348a600ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1325,0xd3703c41de0e806d83601920b80300100040019,46,0x1782c207820524151838c0cac218c82e8fc927004ecc9d913b0276a2a1850b12231e163c3c78607ff1e983cb4004118d2298504894304e8211a147052713fd27f24fcc5af13f010f04898a029227026201d807600e7⟩,
⟨1325,0x1ac807883bc1b60b80300100040019,56,0x239a46d867c87ba1aa4086c45f82a0013a0e309c6895410c64da49b28ba01f8833585ed8656057e042c500852d24463c3c004118d2298503894292872554504894304e8211a1470229019b149c4ff49fc93f316bc4fc043c122627f64ff8a02922700ec04c407600e7⟩,
⟨1325,0xd6403c41b60b80300100040019,42,0x858a010cac476466b13b426d44f1c9e410820a5a3c2c7860008231a4530a071285250e4aa8a09128609d0423428e0452033629389fe93f927e62d789f80878244c4fec9ff1405244e01d807600e7⟩,
⟨1256,0x78836c130020,53,0x32617ca00541c3838c116c028c4e10a010214042c0a482a30cac3f80856052d25545048943128709d0423450b051c1e1850149139224085e4fb47968008149c4ff49fc93f316bc066c43c122608a4041424b93f027f64ff80a2003d00ec03b00738131⟩,
⟨1325,0xcdd03e41b60c906082c00c0010,19,0x29ec5bf8384070e0e307858f0c2448466c87f114d149c4ff49fc93f3244c2d7803b00ec⟩,
⟨1489,0x37afac808003e41d00e106d83240b80440148080032011,30,0x3da8098051213b00240025078210249fc93f3244c1ffc7a61224085e4fb4796800816bc4fc09fd93fe23364a7495502a301ce03b00988076⟩,
⟨1503,0x1ac8078036c1920c10380180040019,34,0x70e852d070e174445b05121384042808586562554453453f141216042bf457f8a16280a489c9120008149c4ff49fc93f3244c2d789f813fb03364ff803b00e7⟩,
⟨1489,0x3645ac808003e41e00e8070836c19209003881640ac0300148080032008,36,0xf74101004c076809d84a6c95400a625944b1c08e94012824174445b05121e1e5014913800816bc4fc09fd93fe06ee3d3079689c2142c4ff49fc93f3244c01d807380ec⟩,
⟨287,0xf906d82c4130020,40,0x28241a74955011f021617448a68cc5244629389fe93f927e6066c2ef84e808a400f43b489f800dc38749f68fcf00102d78260065a0a3821e00829226092e4fc09fd93fe028801d807600e7⟩,
⟨287,0x6d82c4130020,26,0x16014120d264a1808f865a0ed21470a0292270bbe13a02290878020a489824b93f027f64ff80a2003d026201d807600e7⟩,
⟨1489,0x69b81f00f006d81c4052019,20,0x23a19b03ff8f4c1e5a00205af13f0250a4ff49fc93f3244c4a1c9661412250c50149138076⟩,
⟨1531,0x1f00db04c0240060020,51,0x4342628a010f742a0420200480ed00a801bb8f2d1e983c3c9120008149c4a749551412250c4ed09b48cd61fc019582e885df09d021e0a07128527fa4fe49f99226250e50149138b5e08a4041424b93f027f64ff80a2003d023e01d809880ec⟩,
⟨1531,0xf806d8260060020,60,0xe201bcc4aa06e016942cfc5c00b7d14843d382770e281bfe17ec9f907f10a381ffc7a60f2d149c066c98c9412250c2f6c66a8fc424464e609b28cd61fc019582e885df09d021e0a07128527fa4fe49f99226250e50149138b5e08a4041424b93f027f64ff80a2003d023e03b003b00e7⟩,
⟨1531,0x7c036c130020,74,0x3ea07ba1c8c46d88b80d521f0647345df8bf117f044bc6198b7b17062e0046e0a42185238a01c6037707c017ec9c68e5b27044ccc9bb136826d24d989b28cd519ac3f805ed86560ba25038942928723f6488c28e0f0f280a489c3ff8f4c1e5a29389fe93f927e62d780cd892c0bbe13a02290878020a489824b93f027f64ff80a2003d023e01d807600e7⟩,
⟨1660,0x1a6e07c83a01b60d006483040e206001c0080022008,49,0xabd0bea1a3859f0b25117e09c094c129d21d433e03b413cf271610109d910a815020a245428f0b1e1e3c30a041405244e466c87f114d149c2c78662922327fa4fe49f9840907ca3cb47a601490cac29f8913000816bc4fc003b00ec⟩,
⟨261,0x36c130020,43,0x4a641220048231c19f00a484c005400f9420486560a5a29f82fd811f0bbe13a0229019b149c21e00828008085e125c5af122427da4fc09fd93fe02883cb47a60f0f27fa4fe49f99226007a01d809880ec⟩,
⟨287,0xd3703e41b6098,45,0x31509d8006801d87b525540d48a090e320a5405f00a482a30980331047a86560a5a45346628a7e142c488c24b8008081238742f313fe19ee29389fe93f927e600f443c05cc020a48985af13f001ce03b003b0131⟩,
⟨324,0x34dc0db0680320130029,55,0xd483da914c00340af018a866c09d8064401d868a0292130035611fb142c48203ff8f4c1e5a00202048e1d0bcc503894292aa259850489431405244e0a9029508f527fc33dc52713fd27f200f443c05cc020a2d789f99226250e047c24b93f001ce03b003b0131⟩,
⟨401,0x69b82000db06802e0130088,18,0x5bf8a660bd229389fe93f927e62d7801e8e1d10f0173091305e627e0041403b00ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨324,0x1a6e06d8340190098,61,0x1367267a30e45c00cbe1f0825508540ab611fe24300e0821e168e2cfc56d82bc229e45388a6019117a83f8032b0144142c14702f480081c3a1798a07128525cc50489431405244e0a9029508f527fc33dc52713fd27f200f443c05cc020a2d789f99226250e047c24b93f000ec04c407600e7⟩,
⟨324,0xd37036c190098,31,0x11d47170e32136a051029502a411ea488ca029227092e179800413fe19ee29389fe93f927e600f443c05cc020a48985af13f0250e047c0988076⟩,
⟨401,0xd37036c152098,66,0x3ea0e440f7445c08db0f83177e35488e68f31203a4e3472d938226ec453c5fc0b8017062df49b4936626ca30a42f20a4211b8335466b0fe01fe847ec9118f0f280a489c2f487f10a381ffc7a60f2d1c3a50389429287023e24b05ea8e280288293843c05cc27fa4fe49f9922616bc00f42f313f0020a01d807600e7⟩,
⟨411,0x34dc0f8078036c052019,5,0x5d115fa50149138076⟩,
⟨287,0x69b81b6098,37,0xb7b18644f1899b134027664ed4533114c2348066c32b01911c502f540a2011f1c3a293843c05cc0bcc125c5af13f01e5a14709fe93f927e6489801e85e9020a03b003b00e7⟩,
⟨324,0x36c182098,29,0x69c06d6466c1cd0a670ffc125832a13b027d42d785af8b66229a29f867b8f2d1e9817a40828a8d007a4a1ca0193fe27f6047c0760076⟩,
⟨401,0x2000db04c0104052019,46,0x92411c8220e363c840908218642f909e30e1b266c4d009d993b0276a29987190aea160404840040b6627d417202e192231e5a3d3028e05e9020a2c70546803d281e4ff096614122814500c9ff13fb023e03b003b00e7⟩,
⟨411,0x10006d82a0130040,42,0x92411c8220e363c840908218642f909e30e1b266c4d009d993b0276a29987190aea160417985af034b10ee488c796851c0bd2041458e0a8d007a4b30a09140a28064ff89fd811f028803b003b00e7⟩,
⟨401,0x10006d82a0130029,47,0x38885f4807426802fe03da13b51aac0a241bd8a66233638a05ea81880fe61cd83f9047a032214707858f0c0bd22a3401e928728064ff89fd811f028817302e187de00102d989f505c803363d300828f2d026201d807600e7⟩,
⟨401,0x80036c150098,6,0x32a01910b98066c0828076⟩,
⟨401,0x36c150098,49,0x2fe0d8601a002f80080dfa0a085b3066e0d304fa832a07de0b9017282e6081306962d1c59f8afa247a48f091c8b4a0322488c7968f4c27fa4fe49f99226020a2c70546803d28124a1c96612d928245028a0193fe27f6047c0a20076⟩,
⟨411,0x19bb080836c130031,51,0x1ee848580720f7a143823d08de0e5c1da42f48b1c13a647ec90412e62824064490d0afa2472502491193fd27f24fcc9130b3f24782d1c91e8a8d007a4a1ca05140327fc4fec08f85c300102d989f505c810ee05107a601051e5a01d809880e7⟩,
⟨411,0xcdd84041b6098,45,0xe0f11ec4ed43868a650f741c9c37d019b0b8621dc7968f4c0a3817a4082940f27f805107f08191169448f090d0afa2472502491193fd27f24fcc9130b47247a2a3401e92872814500c9ff13fb023e01d807600e7⟩,
⟨411,0x4041b6098,35,0x3fc46f04ec1c1a129000407e70b98179824b8b5e1004066c90d12260a3817a40828a8d007a274c8fd9208250e5048a05140327fc4fec08f81440322039c0760076⟩,
⟨700,0x66e81b6098,59,0x2be84908e32052829e84c393b40354133c1520b8326d223d85d88baa1c1038345ea00080fce17302f3049716bc200828e0f0b1e184ff49fc93f3244c17a40828b1c151a00f44e991fb2410502497314122814051080692231fc20644943940327fc4fec08f819b026201d807600e7⟩,
⟨843,0x19bb05d02c4152091,5,0x7f2203820007028e07⟩,
⟨61,0x1b6098,52,0x202440d87810b3f039e29e85338b7c27684f64999936926cc4d945d88baa06962f500040b6627d417202e188770578066c7f0900d03220510943940a13a6500c9ff0a8d27f6047c2f48105007a47ec90412231e5a3d3028e0f0b1e1803b003b00e7⟩,
⟨261,0x19bb06d82c0152091,28,0x1c6642a05328c7f17444ed45af8d331a6437987720aa024704034943940327fc4fec9f812230a383c3c75e8d5f007a01d807600e7⟩,
⟨287,0x1f20e106d82c0152091,22,0x8540c7f1c662e88532900c276a3aac77212230a383c3c75e8d5f16bc041454f8de6007a01d807600e7⟩,
⟨324,0x1c20db06882c0152091,46,0x88f08a116944f683878c6e18e431d039789542150261857e8adb1c5c38cc7180e321c503c2c78788021bcc503894293fd27f24fcc98c9412250c5014913887827f64ff8a019287023e48986080b5e020a00f403b00ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨401,0x99c3c00e106d82c0152091,77,0xb4724761ef857e86ea0e5e1bf44e10813087a2cfc0d4843b18e225505f686c00dc036506c38f830db626185be0be31a2e2dec6059334267a31d03dd90a80f7428587968f0f27e44ff49fc8ebd1abe002096c932c28244a18a0292270fe21470401087827f64ff8a019287023e30409ee8c0416bc04145a50a66140223ac5328144153e37989f99226007a01d807600e7⟩,
⟨411,0x34dc26611203841b60d00580244110087,17,0x11b61b0e47345f18b7b18164cd099e8f2d244c14707878de6007a01d807600e7⟩,
⟨287,0x3c00e106d82c0152091,51,0x23248e6898912ae1c700c601b2121a1cbc4948afd18fc066c0c888eb14022d285328a6624463c3c6af880200102a7c6f3140e250a4ff49fc93f325cc4c64a091286280a489c43c13fb27fc500c943811f244c30405af0105007a051003b00ec⟩,
⟨287,0xe106d82c0152091,9,0x13b5023e30100a20de6007a2d780828076⟩,
⟨324,0x6441c00db05802a4110087,13,0xeea20162eb05d3133b24464ff49fc93f3244c3af401e8076⟩,
⟨401,0x3e01b60d005802a4140091,44,0x2276420088e0c311b2839ac73790141a5031f85da900a250a3ba894392230a383c2c7879405244e4ff49fc93f3244c3af46080be327904f749f30c0417de2fcc68b8144023e357c01e8b5e020a01d807600e7⟩,
⟨401,0x1b60d005802a4140091,50,0x89a8f321f4034b080890c41f8442a08ad91b61b28361c7378ecf20284ddc6940d2e26ca31f05d10c3d201806448e68bf817ec2fcc5f78bf2270c2f8c68b8c0423f6488c7a6051c1e1e3af46080144023e2d780828d5f007a01d807600e7⟩,
⟨411,0x8c01fe0f907b03d01e00ec07403801b60d106602c0152087,17,0xfa519fa475865f92441f84456c8c08ecf1ffa47ec9118ebd007a4e189d013d2⟩,
⟨463,0xcc04041f20f505c0280132087,3,0x314490f8e6f⟩,
⟨700,0x46010107f83e41e80ec07403801b60d106602c0152087,3,0x66c941126f⟩,
⟨700,0x10107c83a01b60b0054828012208d,46,0x8620c6f1f8442a08ad8e341c523cc889d02bc2238364c6ca0d8823f63d307858f0f182006449b28c3d24464e189ee93e618fa4ddc80a0b7c26683cb40a2011f18f8073c5d10d5f0a382d780828ebd007a01d807600e7⟩,
⟨700,0x8083e41d00db05802a4140091,52,0x18de44d48540fa02274255c81b8de812e046048f38d7624403b3c7358d2e239a2fb45fc0bf617e62fc868302bc1e1e30400c88ba226ca4d9861e92231d7a4e809f30c7d1f0640505be13341e5a051008f8d5f0a3831f05af0105007a01d807600e7⟩,
⟨850,0xff07c83b41d00db05802a4140091,34,0x81b91b6248842a092f10c821f239bc8e68bed17e4343c9118f0f1d7a4f4863e8f8320282df099a0f2d0288047c6af851c18f82d78082803d057801d807600e7⟩,
⟨875,0x11086401d80d106682c015a0a90500264122087,8,0x1cd62fb46bb0d151b103af46af8f83⟩,
⟨891,0x11804001fe0f907a03c81d80e806202e01600a9,5,0x124424bc3f0887c93d2⟩,
⟨850,0x7f83e41d00db05802a4140091,42,0x8960f30243c31c81bd915b06d60d488fd8f4c1e1e3c30608019126cc30f4911938627c44ddc80a0b7c26683cb40a2011f18f83b3c64882bc27a431f45d10ebd16bc04146af851c007a03b00738076⟩,
⟨891,0x10007c83d81d00db068833017c0b00548280110087,22,0x8f48fa518ce31948db12441a5042a092b0e6f18de40449118f0f17443af428e0c7d007a01d807600e7⟩,
⟨850,0x7c83b01d00db05802a4140091,55,0x364c5f50d0617e44604844109822fe32fc92790c424883f0890f037b22b60dac8fd8191174a4d949b31368187a488c9c313a01f0640507678c9105784f4863e8ba21d7a3cc81a9051c16f84cd07968144023e357c6080f4c26ee31f05af0105007a01d807600e7⟩,
⟨891,0x10e87401f40f907b83b41c00d106703301900ad,7,0x4310854103c236c46048e68076⟩,
⟨700,0x3e41d00db05802a4140091,42,0x85410c412ae40dc4b8037b21f239bc8e68bed17e4343c1a90ecf19220af07c1901416f84cd09e913a026ca31f063e8ba2187a488c796851c1e1e3af40a2011f16bc04146af803d032201d807600e7⟩,
⟨700,0x1f20db05802a4140091,13,0xa94151c2bd080682bc24464ff49fc93f3244c00f408f8076⟩,
⟨401,0xdb05802a4140091,34,0x8c10c7f274a2e888541369201438d07148c43250a3ba894382bc032247ec904051c1e1e501491393fd27f24fcc9130ebd1abe00f45af0105023e01d807600e7⟩,
⟨700,0xfe07603300f8070036c1a20b8048822010e020,42,0x7370b3f1a52225c5a50c610b2842a04c3118213f8255071a0e311c5238bc4da91fb142c48207858f0f15183ba89fe93f927e64c28a091286280a489c43c13fb27fc500c9439226182000f403b00ec⟩,
⟨850,0x6eaf69c1fc0f804001e20e806d83401600ad04a818409a041,11,0x2ad8443903c1cdc42047858f0f280a489c03b00ec⟩,
⟨850,0x6eaf69db22cdd08743f81f00c806301e20e8070036c1a00cc05802541220880308160092020,31,0x25802af05a10b462d281a904ec027623f869009541e5a14709fe93f927e6002095b930a282421e09fd93fe280648986080b5e007a039c0760076⟩,
⟨891,0x3757a4011808743e00f1074036c1a00cd058029812208702080f006e020,20,0x239042009220b470b1a16183dd93f2244c304001e92d928242d2882f92230a3803b00738076⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨850,0x3e01b60c805b82c0152091,72,0x168e139c85989090f481e503dd037b1694205082f83521cd234a48c108f513f847ec50b120824463c3c0a20a8c281c4c28a09128626d42e949b81365266621e060813f50fe24fec9ff140310040af09d2936927b24d986218ba220144a149438eea27fa4fe49f99226280a489c28e05e90322047c6af8ebd197c31845af0105007a01d807600e7⟩,
⟨922,0x3e01b60cd05b82c0152091,66,0x2ca095912ae1ee81bd8b4a1402205082e0bc124463c3c546130a28244a189b50ba5271a21e060813f50fe24fec9ff080205784e949ec93661744402828e05e90322357c277140327304d948e6820406a44da46218eea023e3af494293fd27f24fcc9131287280a489c65f000b001031845af0105007a01d807600e7⟩,
⟨850,0x1f00db05b82c0152091,54,0x823107f210040f0928102a177e34801cd020406a4318465f11fb24463cb4005800802882e949df936526664e089c682bc274a4da49ec936618862e888051285250e3ba89fe93f927e64898a0292270a3817a40c8811f16bc04146af8ebd007a01d807600e7⟩,
⟨922,0x1f00db06602c0152091,75,0x2d282ce0dfd1384364c6ca04560ab8342421f06b709d82fc84148f830db604ec4ac91cd131234804aa11b6142c3cb478788020010051054612b725764c28a09128626ca4d9c999887818200af09d2936927b24d986218ba220144a1477513fd27f24fcca0292270a3817a40c8811f16bc04146af8ebd007a42a03da8352244c4fec9ff1403250e039c0760076⟩,
⟨700,0xf806d82c0152091,48,0x6f620505c2839a0f6a0d4815e13f510f01fc49d293d927f62e945d1136a26d24d989b293fe2014310ca0192851dd44a18943851c280a489c9fe93f927e6489875e88021820051008f8b5e020a357c01e85e9032201d807600e7⟩,
⟨850,0xdd5e9001e20e806d834019a0b00548244082037,23,0x20501bd92260bd206445d2936a170a4d9461e92231d7a051008f8b5e020a357c01e851c27ea03b00738076⟩,
⟨891,0x33fd9d111083c419a0b0054824408203d,7,0x35d881c0d871f061b243690817⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<78 then (if page<39 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x7e00f801e003b00740cac01c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfa01f003d807a00f201e003b807500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f041200ba017002d84750890016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x17802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029c05300a50148028c05100a101400dc804f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a021004180820102020003f807e else 0x1fa04bc07e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407580ea01d203a007300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1018002fc05f00bd)) else (if page<6 then (if page<5 then 0x28605080a08140027e04f809e813c027604e809c8138026e04d809a8134026604c8098012e025a04b009581290250049c09301250562049009181210240047808e811c0236046808c8118022e045408a011302240444088010f021c0434086010b021404240840107020c041008181020202040007f80fe else 0x30a06100c18182030206000bf817d05ce05ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a30145) else (if page<7 then 0x38e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b80a7006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a00254067c0cf019d033806680cc8198032e06580ca8194032406400c7818e031a06300c5818a031206200c38186 else (if page<8 then 0x41208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d2079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a007380e681cc039607280e481c8 else 0x49209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a)))) else (if page<14 then (if page<11 then (if page<10 then 0x5140a201438546050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d4139827204e209c0137826e04da09b0135826a04d209a0133826604ca099013182620ed014ec130826004bc097412e025b04b4096412b825604aa094c129025104a0093c127024d0498092c12505b8 else 0x5940b2416402c7058c0b1416202c305840b0416002bf057c0af415d82ba05720ae015b82b6056a0ad015982b205600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d0538068414d829a05320a602088297052c0a5414a029305240a44148028f051c0a34146028b) else (if page<12 then 0x6160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d40ba4174013105cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb else (if page<13 then 0x69a0d301a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c else 0x7220e401c7838e071a0e301aa838b07140e241c40387070c0e141c2038307040e041c0037e06fa0df01bd037906f00ddc1bb037506e809d012c037306e20dc01b7836e06da0da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa035306a20d401a7834e))) else (if page<16 then (if page<15 then 0x7a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e07380e6c1cc8398072e0e583b6073e072a0e501c98392 else 0x8261040207840e081a1030205840a0812101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c39f83e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d2) else (if page<17 then 0x8ae115822a845408a61144228044f089c1134226044b0892111c22304450888110c2210441088010f821e043b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c109421e8424084610882108420083e107820e841c0836106820c8418082e105820a8414 else (if page<18 then 0x936126824c8498092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847908f011dc23b047408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c8458 else 0x9ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d04b9097012dc25b04b5096812c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c))))) else (if page<29 then (if page<24 then (if page<21 then (if page<20 then 0xa42148028f851e0a3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f109e013bc27684ec09d613a827480e709ca139027184e209c2138026f84de else 0xace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15142a205430a8415042a0053f0a7c14f429e053a0a7214dc29b05350a6814cc29905310a6014bc297052c0a5214a029385260a4a14902918522) else (if page<22 then 0xb50169c2d305a50b48139c2d185a20b4216802cf859e0b3a16702cd859a0b30165c2cb05950b28164c2c9044a0b20163c2c7058d0b18162c2c505890b10161c2c305840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b48568 else (if page<23 then 0xbdc17b42f605eb0bd417a42f405e70bca17902f185e20bc217802ef05dd0bb8176c2ed05d90bb0175c2eb05d504be17502e985d20ba0173c2e705cd0b9617242e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a9 else 0xc5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf417e42fc05f70bec17d42fa05f30be417c42f805ef))) else (if page<26 then (if page<25 then 0xcdc19b4336066b0cd405f833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c83188630 else 0xd5e1ab835681220d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867b0cf419e433c06770cec19d433a06730ce419c4338066f) else (if page<27 then 0xde21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036106c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b0 else (if page<28 then 0xe641cc4398072f0e5c1cb4395872a0e521ca025987270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6438c07170e2c1c5438a07130e241c44388070f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437d86fa0df21be037b86f60dea1bd037986f2 else 0xefc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc03b7876e0eda1dac3b507690ece1d983b287640ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07520ea21d403a7074d0e961d283a407470e8c1d143a207430e841d043a0073d0e761ce839c07370e6c1cd439a0733)))) else (if page<34 then (if page<31 then (if page<30 then 0xf7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e043c0077f else 0x1010201c40308051008200c40108010ffe1ff83fe87fb0ff41fdc3fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f743ee07db0fb41f643ec07d70fac1f543ea07d20fa21f383e687cc0f961f243e403520f8e1f183e287c40f861f083e087c0) else (if page<32 then 0x108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a837b1028204c40908111020203c407080d1018202c4050809 else (if page<33 then 0x1118222c44508891110221c44308851108220c440888010fe21f843e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d221a0433886610ca2190431886210c2218042f885e10b8216c42d085910ae215842a885410a621484288850109e2138426884c109621284248848 else 0x119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a08b3116422c445808af115c22b445608ab1154229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d))) else (if page<36 then (if page<35 then 0x12242444488090f087e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88dd11b6236846c88d811ae235846a88d411a6234846888d0 else 0x12a025384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c02f824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c0f40116) else (if page<37 then 0x132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44bd897a12f225e0277097712ea25d04b9897212e225c04b7896d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a90951 else (if page<38 then 0x13ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e26d44da09b3136426c44d809af135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d133426644cc0997132c26544ca0993 else 0x1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b1410281c5030a051408280c5010a01140027fc4ff09fd13f827e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d8)))))) else (if page<58 then (if page<48 then (if page<43 then (if page<41 then (if page<40 then 0x14b6296852c8a5814ae295852a8a5414a629485280a4f149c29341ce8a4c149629285248a48148e29185228a44148629045200a3f147c28f451e0a3b147428e451c0a37146c14ac51a8a34146628c85188a30145e28b85168a2c145628a45140a27144c28945120a23144428845100a1f143c287450e0a1b else 0x15402a7c54e8a9c15302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a8014fe139853f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5328a6414c629885308a6014be297852e8a5c) else (if page<42 then 0x15c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa1 else 0x16422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae1)) else (if page<45 then (if page<44 then 0x16c02d7c5af04bb16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b22 else 0x17442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c2058517062e085c08b8016fe2df85be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b58b6a16d22da05b38b6616c82d8c5b10b61) else (if page<46 then 0x17c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb7176a2ed05d98bb2176205105d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba3 else (if page<47 then 0x184e30986128c24184630846100c1f183c307460d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c0518080dac6018c02180230005ff8bfe17fa2fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f48be817ce2f985f28be4 else 0x18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461b8c36186a30d06190c31186030bc6170c2c185630a86148c28)))) else (if page<53 then (if page<50 then (if page<49 then 0x195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c0e78c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7018de31b86368c6c else 0x19dc33b46760ceb19d433a46740ce719cc33946718ce219c2338066f8cde0336337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196032bc6570cad) else (if page<51 then 0x1a6a34d06998d311a6034bc6970d2d1a5834ac6950d291a50349c6930d241a4634846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446870d0d1a18342c6850d091a10341c6830d051a08340c6808d0019fe33f867e8cfc19f633e867c8cf819ee33d467a0cf319e433c46780cef else (if page<52 then 0x1aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7c34f469e0d3b1a7434e469b8d36 else 0x1b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d78))) else (if page<55 then (if page<54 then 0x1c0238006ff8dfe1bf837ec0c88df71bec37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bc8378c6f10de11bc0377c6ef0ddd1bb637686ec8dd81bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b94371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db9 else 0x1c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e0e1b1c34386470c0e171c2c385470a0e130b2238487080e0f1c1c38347060e0b1c140d2c70481050578047c7038e061c0a38107018e02) else (if page<56 then 0x1cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e40 else (if page<57 then 0x1d823b0075f8ebe06fe3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7001e8e9b1d343a6474b8e961d2a3a507498e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d063a087408e80 else 0x1e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc77700ec1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d8810207618ec2))))) else (if page<68 then (if page<63 then (if page<60 then (if page<59 then 0x1e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f051e083c0c7810f01 else 0x1f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d6c7ad0f591eb03d5c7aa8f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a18f42) else (if page<61 then 0x1f8e3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb705d63ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f87 else (if page<62 then 0x200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe409e43f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc8 else 0x2090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008))) else (if page<65 then (if page<64 then 0x211242208439086210a421084190822102420083f907e20fa41f02cc907920f041dc83b107520e841cc839107120e041bc837106d20d841ac0c9906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a2413c827104d2098412c8251049 else 0x2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e414490b8216e095085b10b5216842cc85910b1216042bc85710ad215842a485410a7214c429485210a32142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a) else (if page<66 then 0x221844288849108220e4418882910422064408880910021fe43f887e90fc21f643e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb else (if page<67 then 0x229e45388a6914c229645288a49148228e45148a21143228445048a0113f227c44f089d913a227244e089b9136226a44d08999132226244c0897912d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d else 0x232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917522e845cc1b6117222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916122c0457c8af115d22b8456c8ad115822ae45588aa915422a645488a89150)))) else (if page<73 then (if page<70 then (if page<69 then 0x23a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192 else 0x242a485090992112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923ae47588ea91d4) else (if page<71 then 0x24ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c489491212232442488090f921e243a487090d921a2432486090b9216 else (if page<72 then 0x252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c1257 else 0x25ae4b5896a92d425a64b4896892d0259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297))) else (if page<75 then (if page<74 then 0x262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d8 else 0x26ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318) else (if page<76 then 0x27304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9ae935c26b64d689ac9358 else (if page<77 then 0x27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a else 0xa0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c03b13e627ca4f909f193e227c24f809ef93de27ba4f709ed93da))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 58, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4986) : wantedMask i=outRhs i := by
  by_cases hh39 : i<2496
  · by_cases hh19 : i<1216
    · by_cases hh9 : i<576
      · by_cases hh4 : i<256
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
            · have h := outPg192 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
        · by_cases hh6 : i<384
          · by_cases hh5 : i<320
            · have h := outPg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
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
      · by_cases hh14 : i<896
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
            · by_cases hh13 : i<832
              · have h := outPg768 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := outPg832 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases hh16 : i<1024
          · by_cases hh15 : i<960
            · have h := outPg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := outPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
          · by_cases hh17 : i<1088
            · have h := outPg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · by_cases hh18 : i<1152
              · have h := outPg1088 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · have h := outPg1152 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
    · by_cases hh29 : i<1856
      · by_cases hh24 : i<1536
        · by_cases hh21 : i<1344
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
        · by_cases hh26 : i<1664
          · by_cases hh25 : i<1600
            · have h := outPg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := outPg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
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
      · by_cases hh34 : i<2176
        · by_cases hh31 : i<1984
          · by_cases hh30 : i<1920
            · have h := outPg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := outPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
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
            · by_cases hh38 : i<2432
              · have h := outPg2368 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg2432 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
  · by_cases hh58 : i<3712
    · by_cases hh48 : i<3072
      · by_cases hh43 : i<2752
        · by_cases hh41 : i<2624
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
            · by_cases hh47 : i<3008
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
      · by_cases hh53 : i<3392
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
    · by_cases hh68 : i<4352
      · by_cases hh63 : i<4032
        · by_cases hh60 : i<3840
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
            · by_cases hh67 : i<4288
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg4288 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
      · by_cases hh73 : i<4672
        · by_cases hh70 : i<4480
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
            · by_cases hh77 : i<4928
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5139, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank77103) j)) : ∀ i<4986, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
