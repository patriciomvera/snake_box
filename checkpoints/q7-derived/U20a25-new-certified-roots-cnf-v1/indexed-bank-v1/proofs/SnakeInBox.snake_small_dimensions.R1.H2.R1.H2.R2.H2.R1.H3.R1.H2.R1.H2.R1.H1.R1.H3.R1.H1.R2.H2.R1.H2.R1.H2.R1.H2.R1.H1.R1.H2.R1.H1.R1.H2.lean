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
    let pair : Nat × Nat := if page<78 then (if page<39 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x28d432eac02eb064238080f111f0b0304862f8602d3019012011b0908100a0301c0201807040302b301c0201906050336e31c0311270202110802019d31c178082f11201404100a022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c008241804033782010603c00829130403019d5b2eab02bb552b4020080501c1021d030501c3041910040402bc30b502ec2c6e062a0c040f0a03019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b080304872f8503e5162009070708090304872f8503da08280908100702060b03048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c0303060902432eac02b301c02f100c05080203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf01a20d2505053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d08010183010101e301f632a9500f45060103a938040321050130a303b357201d050133d001801a03012eef02ea40019104022eef03aa0801890c050101c0201c030905010402040300,584) else (0x110e050c140b0d070230a40482020601b433fb01b629120e150808022ed41b02bb557208111f08031b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080102bd32a52060610607051d0f0a0333d973450107071f0702019d5b30e601801f280f0a1001150b0233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133d42018030301ca31fc10080187050233c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a0704018633a9020f150b3a2f080533a35b19030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f0603049d2ebc03ee100f21071907210a0201c0300f031e050236ef03211304091c0702318a018040200404318a0180411f1805032d02a530e62f1008396008042eea1b02bb166a4020070430e601802f141d1018070203b1030809270503378a042503041404081d0705032eab028b3001804f0908100804019d0c40030d03150702048631d95040130c0809070a03091303050f00,552)) else (if page<3 then (0x31861f1c0401a11c0603019d5b30e672020c2f1808071a0b032f8502bb01c106040501c00304190404019c2f8503a340180f1110080301c0011f010f050302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e8200204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030c050204862d31ac421b03422d0804019d30d35601a8011830070501b502d132b6360f1f0e0e0a090201c116020403ad07050c0728060332c202e901bd02260503028f2d33c60c0401a10604378a09200b040333b101b7071921050401c020020501c11f18030436977309030908010f07090301e1180608040231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c090101c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f100c050208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070233815001901c031107050800,519) else (0x1b401b501b42eef03950e1027092711180c022c0102d032b9082f0c0c20110a0231884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a060201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a02038c182904061e060231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c3006022f8502b30180402027060236e605300f040336eb2b11031c050202a3301e02221d2848080333fa482a1d31083707032c0101b432a501806707052c09032f8502a3381006241d2910170a0434e807112004035a33de200188040434a601b730030401c02718030304862f86038b0a600d091708035b019d329b7c040431f12a562611050301b5019d32df38030e060301b402d22f8602db28080a4e38090432c6680a4f37050402e9019d172eef038b0a460f31090433fa721d310830060402e8019e3291060476060a080401c03008030401c1300707040336f22d0b0418050201b532f4060c01910c0f1102160a022d02a5318601830434200704018732ff38019f09110e08210f0c050c00,630))) else (if page<6 then (if page<5 then (0x31e628100b0419060331e643040c0d0503019d5b30e672020c2f180f0a100b025b028d432eac02b30180370b2d0903318a018040200f091b070133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c0318060133d160100309062f16080101e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e0602019d31a93f20019905032d35b0090718081117080201b532f40801883f05032d33fb01b7030533fb4202733018060301c001200e04035b33f93801c004042d35ae45030401c038020401b72819030435b235040807050301c039020401f1070106040301c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a20030401b718020533b101be11030501c00f12030431a27a060838200117080302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080204872f8503ea0c38050336f60c14240403028e34e80722180304070231d95d2a09120d20070401a5130c11040a06070e090337820c2c020214060102a5328804082f202913050900,555) else (0x36da301d0328050101f72f8502d318093f06032f8502d308190f306f07025b01f72f8502b33e423738080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b35d2337092f070232a2082f060308270702019d2f8602d337070921202709032f8502d308193f050501b501e46e2f8502eb090f30301f0a0331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005025b02e72eef02a338352350080302d3083523420e1f07021f014028040401e32c01cb31a82c0c300f2a16300b032f8502b301804017050331d908287215050301b7010535ab7d102808180602029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f0502019d17712dfe02a301982930080301c11e020401ef1a0807120e060201da071f0304030702021b050401d6030710080719070332c760020532c530300187040432fd28580827050433df01f8020534e951020634d43801a7030501c01f020501885b34ed0208070811080330fc019008292f050435823801a708090504048631d97b0c370208070302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33d901f0080724060220010232a96e0c0904020801020420020136da28020636fa081904060e1f0701019d5b30e672020c2f1808071a0b024330df7a064021171b050900,592)) else (if page<7 then (0x31d702eb06043e3806064f090136da15020436e303090318050236e6090310040336e3130903084806012d34aa0401830128060236da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060302e8338e1040200910070436da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060101e001b43192473907082830090233d2303720040234a2200840381f0602318a0180083817050201f92f8502b301804f05032f8502b30180400f05035b01f632a940030d020d083c0a01432d32900a1e37213b0801019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114020330b0131b87a060859050201f92f8503b3372a050231b86f0b0e1f31093208012e32d650121e37200b310901038c0c090329050436f2010603a4101904062d06012e019d31a93030081878080201f730cf018010313706022f853f02fc03053192740c2f180503030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060330cf02a3300818300f391f110a0231f32070082b050101805b150c030917070236e6240c1428050600,562) else (if page<8 then (0x101002030133fe1903050741060231a930019030080721070231d802d10188011c0c3011080201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b07060202d2192007041306031009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e0141050132f32112061a10056328090101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a01019d020849040301c020100f040201e0100e010905012c040802051d04070101b1020e020d053c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c30501300805130f019406012d30fc02b3423e019306012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d540450c0f5c060132f326020c67050332d47010370953060102b343020402db1b3d4104022602b31842040402f63d380952050136da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb06423806064f050900,551) else (0x2d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06011b02bb186027084018080230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e0702019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f080333fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201c0211707040301c01722060f0208070002a301c11e19072206013e01030e0103060220030101c0032c03041001e1070709071207013001021001021e0103060210030101c02018030401e10e0907050d06013801020801020e02080301301002070400,519))))) else (if page<14 then (if page<11 then (if page<10 then (0x1e1170106051b060202d231b850303707041e0f090201b5019d31e17e380504019d31e110018026030e070201a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c03008050334a807010801b2050401c031070721050101c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b035b33ae270201af050433ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e040336a10108634f29070509060301a70e2311040401c030020501c12f0205019f0e2c030533d50c06018028050534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180030532de354b4020050330fa30354b4f05040107100a0201e333c620217f050533ce1107090117061f0212461107090e02192603020c0505019d319118680a373e070a070504180d0102eb33ac0a75070a07050401170b01019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c0301f72eac02b301c02018060332f004aa0d070907060201c01724041105012f854702ec40140c14070332f003f33803075a03a42d04080705100802318a01804020180c0602318a01804020190503318a0180570a180b060231b84140104628060333e759271f2107050c080900,619) else (0x1c01f1207071f06013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e33807100502338f180191030401b7181217040332f004b7020534a80709031d0199060536ef380709040301c03305070402028e34e8020635af019b091724040f07014330df7a064f1101170c090201c12e0907040301e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f107010605050301f00807030213060201b70c1e1e08070a0700018001012d31f11302b4110f121806080a5e0c0340021e03011030020220200202380810030140020e0301380802014002060301328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070101f81731fa181012250950090130a403cb0f1018050261480c0305073507420f0f0b0201e332ff4f021101851008080233bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807033e06015a33cf06020198050533fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf0208072021080800,487)) else (if page<12 then (0x18060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c030906022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0234b875018b030536da0106038f0c41030436da113c030436eb010603a50106039d300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070133fa0920051b150602048931e1020604872d31b6045c4106032d30db1f1c04019c210c080235ea045c0305019f1c41030401c01b21030433ad01bb25030501c0201c03090502048731e304253741080408090130df03d1040807150305080101c020100f03020c07000b01002c01b532c53828081847084f0a0132dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e02052d5b2d33aa02019e08020f0f0a02039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d70180271207071f0a0800,519) else (if page<13 then (0x18001032008020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e0109060202b770040a0103060702018060100f050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060101c502191e040335ad4737120d23060501c7081107170111070101c01d0a18060b060101c0201e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020108180201318a6120105e0913070140010320010304020e0301043c0202202002023001031010040301240c0f0312050301c020100c030501400103019d3382152904032002020d0400,388) else (0x1bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea2020019105015b01f731d7292017060232af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d90a180719171208022eea1b01bb01961931280177090131b20117020f082807032eef03aa081376050102ea20203004022eac03ad022b040202ea202011040303ad020c1f61050131ba1f030204211e080a27500b012eef02ea404604022eef03aa083e4b05015b01f61731c9405d06025b01f731d729285444070101e01f0302043806012eef03aa085e2b050132ae01801f081948060332ae01802808103f090820090101c0300f03021c060102bc3193018f70190501019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c03f03020418060101b402e92eef02d21806244f2e1105140c0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06012eef02ea4003032eef038a200189040231b10878030202a52dfe03a22071050231db40026f04022eef03aa1b030330a302f32f090c0e6e0702019d32e1300f03020b09080201c0201f05040301c03f02051a0619030204081008000180010104a05002016020400f0400,552)))) else (if page<16 then (if page<15 then (0x10021e030140010310041c0301049d31c2200121018d0602049d31e2020602ea019d31d8071901211d7009022f8502b36120105e0602048731d82001211d29470802049d31c12101211d3937080233fe10201804022f071226041d121f0826110b0202e9019d32ec2b030e060234e9010331b7018f0203400103100103019d3397020432910186020431d8724d0908050232e9018801211d1356070331922f431e111f38070302eb019c2f850395460f31070302e801b52eef02d21110013e1226200b0404861731c121011c0520361f11070c02049d31c90a0f0121097e06180a0136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030320200202200103101010030101b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e09380c022d01f72f8501eb01e01f09092f090233e9601f03112d060230a1028b01c03f07021807026e2f8502bb685820060302a5328604480f090810080233fe210f18040302e9019d32e009181611070303996e2eea1b02eb700f2a0707090f0c0140010320020e030132d05c643e0d050130df03d10408070c060236eb3c030907050220040c030101e00718032d05022f8502bb019f241d17060233af01034001032008020230e36e01986a040a1068500903019d5a2eac02bb019f2116070402bc019d31c11701980506019d31c1019f1012151a070302e902019c2f8503f51f0e09070902120e0a18060806012eac03b357200907060101bd12111f0905110700,569) else (0x32ac245c5f081a070107100c0b0136e3390314040303953804021209070701028e34cc1c07162b060231a7697720100502402817050518060301c0200117010605070101c020180703021407000180010103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d03032d31cf01db0c091201680803020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132c51b02ce7c10201030080102bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b400502339867020330100202019d31d80801b7040333ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140021e110400,486)) else (if page<17 then (0x2f85028b01c03f090810090801201808030140010320010302040403013808020201c03e01050c01870603380103180103020602030101cf111e0117050036e101060397180601113006014331c7018040380606070201804d022f0404018040380601051c070101804038071105020180403e0305018078020601c0380601050c10070136f02907050207050e080101bd12110f0f0109070134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c01060399010603950106039018040311050235af01a4020536e3130903080930070136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c01060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0101862d30d002a32f11100807212b0903151b0908100c141400,437) else (if page<18 then (0x432eac038a03032eef02ea202001890501328a01022d31df020231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c0201803166f070133d6126e03012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101f80703023c050132c6681810301f31070101e51a020301f8071130040133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a738312804012eef03b35d230401019d2f86028b01a808103f09200901019d2f8603a307700502019d329118106705022eac03a3102740050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d011731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a31708611006013288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030020104a82802014331d90661040238082003010180041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10170400,499) else (0x35bf010434e801045b34e6020433cf0197020433a567070140050108023e030108043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030134c2087803030851271f2805012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a06022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e111707012c018730d002b327190f081118080932101c0f0202e902a531b108282e11070210010231b801b70c1d0f050230a402db01c0030335bc03072a0710060132ef400202083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070232e76818601f1101022d090203f02eef02db0f111f094e01180a0301c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f0908100a022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f1113050240010320040403010180601f060b35021908002f85038a200189180500,514)))))) else (if page<29 then (if page<24 then (if page<21 then (if page<20 then (0x38d3c03111005012f8504ad02022eef0390019d030230a3039f1b02710502019d172ffa01c03f0908106022021c0c00202002021c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc030918210502402002020420020101fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f061b08020180403f060318060201807f06030810050701403c020220200202601c02023e01031e02020233e961021c113001040801403e02020180601f030608330702601e02023c01031c0402027c020203014331dc020431df40020431bc207d030301c0201c0303200c020e02011b07001a010033ac01a702010180010134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e0140190600,437) else (0x30cd0199100f300a0e07020180403f140409060130a3028b0198283f090808080901019d31d318267f0a070702070a010a760a3709152009011106200c000180010135d81e384704031e0240030120010302083803012001030210020208083003013e0220030134e8437e0a080d23070201fe01090522111f0701400103020818030132ee10317f050c060235ad019d200504081107011b01cd01ff0c271d060202100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040101fe0105040810060134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f03e02012001030408380301200103041002020808300301038c0b060605202407014001020420020133cd7c010b08301f0701018040013e0a0713070110100201202004030104ac021d0300328601022d31db018003012ef102d92018077d060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040103983c0311101c0600,453)) else (if page<22 then (0x5f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f070431bc028601855b011e0907030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f090133e9600f100905030180601f03060b06025b32e7018060011e09080309020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b08010180601f0a080629070130e302ec018910031d2107010180400b34031e0601019d319101801828441c0701318a018708022f200602432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070130a102bb01802f18050330e601804304190502019d31910180404205030180403f030e050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050402a532860408400f09070335b03b450a300505359815019b030601c31c20030605030180403f05040401807f020602a601cf30030204080702019d319101804049050335ad0201bb030402ed30c0020282040203313f400a042f85028b01c03f0a071007010180403f0504090f0701019d319101804044040c0c200900,616) else (if page<23 then (0x2bc019d31a9380a01ac030e080231c2027701051c1d11080301b70a300707050234c90f053408010605080101c030080703022407000180010132b801037131b102032eef039023086f0501270414180a66060133ac5f0202400848030232b80103432eac03b3030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020428082f03021028020201b431df4a0a0403400315180307060332f5073208080709071101260b0225400201040c0202080830030131d702f21e7a04022f8503b302032eef0390230303329c0204570402712dfe03bb030332860104329c020c03032eef03b302040204084f04022f850104432eac03ea030330a3039a084804032eef03bb2f030320202003010701090e02170181070202b126190908700602019d31d1180e2a072101471f0a014004020202021c030140100202020e0202040c0202080810030102eb33ac0604360a3806080f0a0113381070040233840847090847190721090002e9019d3291181018600701019d319101801828015f07012d32bb6f2008491f070302860180600f10063b0701018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f030638200d00,484) else (0x33977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff10018303037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002010207051c2105012020020101fe0118092017060140400202780810030104b4010240010308040c03014001021001023008020202080201300e02022d01b530cf5f01dd09011706240f580c03380103020836044405050280080a0f01070307190f082d04360e030801f7021f0827060308060227040036e1050a180623060136e1010603a20106038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e010108040321019b05022d34a107111020018f07023c0102040425030036da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b402e92eef02d20810062426680a0201b70a260a0e05240700,425)))) else (if page<26 then (if page<25 then (0x3010020233ae30500f0402019d32e0020432914f37030334ab010403cb010433de4f0709080501029033cd07021048111628190a022d34a30711101a070529024f08070d01100206030101b42eef028b651b401f34080233d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b147040431c401c3350a1e050231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013488010434aa073119215f060133c6225e030101f80105020703023c05015a33a026182f1029070101cb30a901c0032e303f070201f8072103020903021c20050132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e280b00,474) else (0x20010231d8010502160a01ae040101e301f62fd901f818070722018f09010180010131d7010502203f6f040101e333e60a0e0928016e080120172f680401203e12030202ea019d2ee902e6110f30090f080a03200106160a0e31070a5e07012e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c030101b52eef02b317081e0203750902019d172ed41b02bb01800a07021c380b012d35b8020301e334de020334860103358c010433d7018702030101b5019c2f8502db10064a27090335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070108100201020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050201f81731fa28082f0828080230a303bb4f030333eb401008290500,430)) else (if page<27 then (0x1f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d77808701804171d012f0a003390010232d301024332d102024332cf0180030101fe01091820050134ab040f0301338a01044532c70878082e0600018001010c0440030110010304083803011001030420020231d504781a0514200701400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e0501019d3390020432fa02080b040131fb430c3a070406013490010201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c080032f50104022001ae290400,385) else (if page<28 then (0x19d32a90204329367020333c6184f0303019d32e0020432ca300709040140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c040302bd019d31d00818210a01860801018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f04022f85028b01a818013e060231a9301010012f08071221250b0201ff030607110f060230e601802f14040811070101f730e1019f0838110f092e0a0a0101f72f9748585f03060f092a0550090d0235ad023c7f030606020180403f03020408070135aa080801b0040335ad023c7f0403018041023c04030e0901090e0f0a07300900018001010e024003010208380301100103022002020818202f0400,556) else (0x338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b00018001014201014001010a0101780804030103d6010303d3010303cb040333040001804f20030501805f1009060105320800018001012fa002ba3505050e096f080131d70390130f68050133c4185f03012ee902e73f1809071256080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303902b030330a303a3020418181f03023291101018040233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e20030103907317030103907a020203d931e14867040230a303a32245040201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f03031030020230a303a34d1a1005010e161a020e05014004020202020c030133ac0104019d3291020431fb186e03023291183737040235b20816324e20060233c4670709310500,440))))) else (if page<34 then (if page<31 then (if page<30 then (0x1fe01110d0a19060201fe011117081107070135a4020b013604060130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c3040878050133b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0131f006030f2907392a080101ff11102004010a0b05020201070307060603060b06030c0901271416361700,564) else (0x1fc031113041906012eef028b018523183f060201ff110b050714053c0800348301012f850102432eac049003012eef02f001a003010180010130a301042eac03ad026104012eef02ea401056050102bb2eef02eb0180040231d702f240392505016a021405040135a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e670804010439020032c401800f10021f30070130a102b30180083820060131b8018008391f050103f17130cd3c1818103f09380a00018733c82020018a050103af010238080180030140010308047c030140100202040c70030108200202041c600301071a210707234f0701081030030108200202101020030102eb32cf090d0b031d0718500a0201fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d07370b00,485)) else (if page<32 then (0x7029d071f19071a070330f301f9262002180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df2907114809011f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060232ee0e01291f1112070240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b070105650214040131d8074a0f122718084009000180010102043c0301040c300301019d329b096c040230a103a202660402023e023f040001fe01050408050201fe010c0530050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005013801012d2fb002b0241d0718070303ad2d32842410085007023c0402014002023d040035af7c06030401fc0303060830060101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c09203c0700,565) else (if page<33 then (0x3384500828122e170701318a0180082f040334cc03190c040201ff110b050714060103880c11030d13060135af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303018830cf02db183f39060310482810180741070033ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b3102009050301c03f020601df20030204087007013302d8272304023c0e020232fd40080302019d31d10e290b020c076909010d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f090201fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f081851400600,515) else (0x801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020110100202100c020218080202080404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a01800201028f33c90e6f040203060a0937284007015b34b60864023e060103105f04040202023c030135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070103d931d95047040235ab027b030335d80677030331cd02830816401a200702021e0202041c02021010020232f330660520050134b2101769040201b630a102db180f30391f080101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a0501318a0180083817410600,429)))) else (if page<36 then (if page<35 then (0x8020e030132c6681810300f06030804020233e9630c19030c060101e32c339b1f070a37133509021b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f080333c80e0109382a2507031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204490400018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b020302ad12020c2105021b10116f040135c1010301b530bd02c7030332f4104061040132f91b3203021b10225e0401338c08020334c6010401b501053393010432f41f020409160140040232ef07110e020837070234a9010533a1063c1e0402338e410751040131a50401d10b10123e070231dc01e107031e40060131a701e00e0a371206022f32fc090e22081007080a3f0b0102db160140272a060140370228040101f80105020703021c050101b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011020470300,442) else (0x2b510020a02010978080132ad1802e5083875060101db150c03031d060301e7090c0309171c45080130023e018c0311030409020d3d0c0202b510020d0918100c44090102c1010801f510020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a1404012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050101f00c03030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e301f631f6335f050101e333d7020332f5010431d90801870302019d31d9503f040234aa50221d040233cf06027e0905022d35b0020333fe010333cf010432f50187020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037030433ce191f192126070110090101e301f6328029040301e301f6329019500f490700,521)) else (if page<37 then (0xe0220030110010302081803011e021003012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e01050438060202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b093503400801018633a320080711080722090231fa01f312030431cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247384e090003b20102039a01021c01030c040180030120010310087803012001031040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c0410030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd10020a020109784c0900,424) else (if page<38 then (0x2550200349e01022d33f502022d33f3020233f30201800301070c0312040101e134e411030103940104038d071110040134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040331c202c419212d050303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010110021e03011004020202021c030110080202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c03012008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af010210100180030120010310047c030120010310010302087803012040404f0400,385) else (0x32ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c09011801012eac03a3102716050135af7c0f0c0a5b06002d31a803f10301349d01022d349b02022d34990180030101b401b432ef060107120404041a031b03080a2d1101349501042f3493067a065a060001800101381850030130a4038330370805012002060301200404030101b533a567070159060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104011c01010810100301180741370a05011e020803010401011e0102060257030001e333cf01a20301349c01022d33f101800301028f33d27926040135e818361c04015a2d33cf6b040756070001800101082002011e01011010020103db2eea02e508081150111e09022eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c010204040201018701b333ac090c04080601420a1c0903550f00,439))))))) else (if page<58 then (if page<48 then (if page<43 then (if page<41 then (if page<40 then (0x33ce1f0140040234c8011030040202b0030418070208070401e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a011f0302043807030e28090133e7010433ce07121f040307020f19073a060238182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f080302d131e017110f1f06045b33d617110f0a1507045b33d6100711200e0a0803011e0a073705042801045b01f731de0110212707045b31e701f00f09040407090f090d02080a0f0201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234b1130617210f0b070234c80a0719071a070226090118039a4d021d050134bb0706030854060235ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0134c2010333e76d020234f0066713040132eb0e32510402319902be1811380a17070201ff03020c040233de096e02106006000180010104041803012d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e080001800101181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e105c0600,572) else (0x31c20198020102ea0180020130fe02d208161a60060102bd019d31d33e181037070132ba20020132ac018018281f050102021c030102e9019d329118370502280102020e0202040c1061040034c001023497010233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd12018004013395010333d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c10086906010810170960050134a30711070302040819570a0133d816032f04023801032117184904015832f6110e02171948080101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301ff0603083005035b31e746019a031c06090199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed014039600600,517)) else (if page<42 then (0x40c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b20848030235b20104019d31d93003032e01e033ac03040328203f040131d908483609050132fa2b57030231d602d30828071040070202d12f8502d3080f084028080901100404690400018001010c010133d901800903010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a000180010101e333de40440401081002010e01010801020c040803010c01020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a02640700,360) else (0x34ff010134d6010101e301025b01022d34d4020133fc0101018001012f34bb027104012e35a2670301349e01032f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b10940377205000180010132f620402804012e01b42eef02bb170719490a150a0135ad027b10040102020c710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018934af0203018833d502018004015b34ba79030134af020a0274050131c21f0169040135c1010335b1010433ce1002035d31f102be094005025d34b8202004025c31d701f00e061c200739090102ff30cf091006200a070907290b0131bb1b02ca0927103021080135ba6020030101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e6d0400,396))) else (if page<45 then (if page<44 then (0x39b0101039701012eef02f0550301028d31ba071110050333c707110e0220060233c7070819011f32070135aa01020c0918202a08012eef039d022604012eef02da400804023386270406070723070101c038060121050102cb26190908101a070101c02018071105012ef002cb2619091806031c110803052d34da120707090f07022eef02d91a2f0907080b080101c020100f09050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072102018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d261140060133af01fc0d1244050231a22901fc1f0704023721090135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a0003840102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a204605017c02027b04001b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad730200,496) else (0x1b101070f0302042e050631d10e0109071413070630a901b7020801a8280f0208072107022f8501b301c0172805030199070729111f060332f6080910080304121e09035b32af019f1f3a050402ac07180238050401b70a020501c00137030401cf0108019f1802201805045b32af01b7072317060401c90117180a06011106070a0301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b516a018f10303008031b02b2040105021a0f1102250b032f851a02e10f111f0603018d01c003130a07021608032f851a02e1200405019f22020601af121f03052f8501bb01c0031d0505018d0401cb040d0505019d30c101c0030c070a07056a01e13f090406019d2f8602cb260a0f070208100f0b030401dc010f0405019d30c10401d20a040c040b090301c8070a160a150604309a02b31007201a0605272a1c45019808020617041c03170d0502ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca2117190404029f3807050418080509090212200601060b060302b61e1221080606020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103ab010103a7010103a30101039f01860200,537)) else (if page<46 then (0x1c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0020731ff01d010100803060401e0100902040503550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201990711100f050402b00109019107071a040602b007070a10080711300902010e0a0f08071928080201a701092e020f06037501af020f31050401c0032e0e04030f01a0074204040191071138040401b1052b03040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c02e020807210101870900,444) else (if page<47 then (0x1af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c080201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b70711071130060332900104380104170104080104280103201d020402cb0c19052205035b319602d00702201f070331cf030e1008021e011e090301af121f17040301f72ff001f00f09010e18090f0a0302ac2237030402d9082003050708090729050609100f11081006045b34b01702200f060502e120070305019101a41b041d030409070903100f39030412200703040b1d100106050302d90804200c040307030819010e0f1f060432fb11060a16110e070401830201be140c030e090502080b0201a71a090633050a070102f5090808010e0905031f0a030a080602080709081a020309090d0138010220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0103080705040705030208090101bd031d0a18050301c02007170111060201af1819100404330c0a0e090f06032f8502d9220315080a060806200b050703050307080102da10030617210604019f1031100f050501870800,509) else (0x12061a10060502030e10010e0f060402b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e270108182106020711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401c02018030401e10e0907040301d007021e021d02050d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e010090604030401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c2004035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060238019f09100f050501c1010610090603052f8501bb01c304191006036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e7040311040404060e03042d34c0020807090f1904050a072003040a07090f090201bd0a160a180e0a01870800,491))))) else (if page<53 then (if page<50 then (if page<49 then (0x2a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c070804300602029e1e0a0e121e06022f8502d90109073806031a02b106120703021320090302c910111e040333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e290303019708043d04040a0e02080705050910010a041106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061217060301b0071831040401b70107019801a618022f050401c0210e030402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e50106301202063807020606070709040301c0330507040201b7182a061201870600,430) else (0x2b00f09030d08071929090102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070231f3018801b61a0807060408070d0b04110603018801b629020f0f06024f01b0220e12050301b728080a040302b1070831040402b8081021090e060202d22f8502da10181808070201a80705020a020e28080302b106030204040408050a051c0c0302b00e010907090f070402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f0208090301c107073b04040a0e0208071206047501a9172a07070707022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e23060202b10e0a1e12110602080d100f2005032d32f901df030501af3002050a0e0208071907031f090101c0300807051d060102ba1509011127060201c0350a050c07060201c00f110717011807010c10030503042c1608012d31f00c08029d010f070b06010707090f090d14120101a31e0204040d110e301201870700,513)) else (if page<51 then (0x432eac2302b61a2018070332b101be022117050302c9102f090711060102c9102f030502c42807030d050334ff0d1241040401c0380204180708042907030e0801380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e0180703020c060101d70910030501e007090f033506022fd81b2702a303050817201a0a03019101ac142803050f070201c3041910030c0602018d0401bc04120a04100b0902018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a09020283111e0f0109060302d7021e2103050907010801d80808080a050336080a01019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090f0c0301c1021d13040401c1022d030530f92d031d030d030c08030401dc040c040b060301d6070d130a1506040401af2d040c050a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e820020234b11a173a04012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b01870800,533) else (if page<52 then (0x2b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c0700080840030108043c030138082003010804020202021c030120100202380810030140040c03010838020220010308180202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c02018071101880a00,480) else (0x319601f0080718050230010310100202300103100e02030101c020100e01018f060001b001e0100f040401b001e01e030501b001f0020601e0100e01050438070102b510290e012106014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602af30020502b80a290e010918070130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a17010908070101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c0202201c020230100202300103100c020202bf0409131112050504090101c0201c030201c0300c030401400103200103100202018d040001e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd300c030918018c0700,404)))) else (if page<55 then (if page<54 then (0x2f850104432eac038a030320200202201010030101d009100305029107090f191006022b07090f040140010320020e030102c03c03090705024001032004020201c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a09011018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010301c0201908040202d92117030302d90818081007060202060202019f303003030404020202b81f021e1f050332fa1206020f0f11090502080b0130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f03020408019007001e0240030110043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c0301040408030120200202201e02018f0400,434) else (0x7052b29040302cd1721030301ab110722040402d9010502d5010501e9010501c5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c090808035b30fc6b46019a031c09040416290c0132cd0103018731ca4003022020020230a1010401f72eac038a030330100202019d31e0020402c0010402b337020333ab0104019d3290020430a31a02f0070920060101f0030c091b1d1f070140021e030140041c030101ff090310251b0601030411030a0e240702319802c92718040231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d329702043281010402f70908030231e001041d0104062b0703020206020202a430200303040418030131ef010343319640030210301001910400,389)) else (if page<56 then (0x2af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0102b7031807112d060201b70c020501c0031d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c841020302dd010402d9010402d4010402d1010402cd3804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060102d90f121e0501940600,426) else (if page<57 then (0x2b007070a0e23060201f807051d2005020201023801f807111f11011e080101e333c72006191117070110010232ef07090f072908070202c9100f190710060101c03f0302040f060102af28020602cc041904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e0308080102bc1d020301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12170402018b01c02602171110070202d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e920180304050131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0043010101e0180703023c060101e018020401e5130711040202bf020407030e060201e01f020501f80703020c30060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041408050201c0201f0302040198070020010208010202400201103002012001030204040301201e020238080202180602030101a33d1806040201c020150603010197070002ba010602b7010602b2180601113001960700,448) else (0x1fc0309182105020401020220020133ca020c090d03201d08010818020102de0e0511040101b907190719060601202002023e01031e02040301202002022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402030101fc030908300502019f5d020301c0201c0201019b0600019a010001f80703021348060101895a33d7030333cf08020333d4031047040131d101f807050c050302b007070a0e050230f701f80f0b0c41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b010533e6010402ab1107030333d710060140050101ff030e030d3f060120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b5339301100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b06012028020130fe02cb0304110c2122080101e301f631d120061907210801400102082001990300,392)))))) else (if page<68 then (if page<63 then (if page<60 then (if page<59 then (0x4001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f03e020133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080102a4301d0309070601202004030160019c0328280d03070103ac02019d030001e01c03030638060101e01c03030e050201e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020101e1010204110709070231e801e103041e033d07015b33ea04033b05011030020133ec07112a040131cd0401fb04111f0826080101e01e01110f24060101fc03041e1f2106014020019b0300,444) else (0x380102040802013c01020404020102bf010302b445020202cd010402c8010402bd380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102b8050307170a130d080102b81138030301c0012f01070705070101c0300807030201a4070035b752020120023e030102023c030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301040c1001a104006b46019a01021c0908161a0a01018b01c31c2003060602018b01c03f060318060102d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f0305010e03020c100f05040903018b01ff060308050201c11e2005050710070121171803024e01fd3f051305021a02b118270404018b01c31c2011070901a008001e0240030102f03c0201200103020838030102a20d130b35050120010302100202080830030101e0050217012806013e0220030103901c019f0300,424)) else (if page<61 then (0xf0c180419050201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c06015b5b32f5232c050101f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a8070008010202400201380810030140010210010202080201300e0202380103080802020806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102a3030e1028050302c91f19030302b30a022e0807060201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f804032004011801011401010e010102b00d23100c050102b82b0c090401400801a50300,412) else (if page<62 then (0x34b1010840040110010308023e030110010308043c030102bf010501e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d040231d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020331e8010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b0601083002021820020221170202030c18090318060130be02c0280f11050133b301024001020810020102b007070a0707022008020804030d0b04110f080102b0010632ab01f807071a21060202c9031c0303080403180412060202b1060502310a060202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd01060289100807190701a90700,408) else (0x1f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040801ae07006f32d202010c0440030101fc0303150402100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c010201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d100901019d3290020402e3010402e002080b04011a02b1112e050408040801339001026f32a3020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308084001a90400,393)))) else (if page<65 then (if page<64 then (0x1c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f020501f906050517050201f00f030915050206080a0c0403030c09030a05030c090304060b0602070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316050301e331d701f00f091801021d090101f00f0a1806050201f00f0c18041906012801c80f090304090f03160a01030c0903090c0c1408010503050410080f07020c091305030c11070101090503060a0e120e0901030c0903090c140c080101a90e01090714060313029d020801c107070121050413029d0e01091806042d01f00f090117031308020802a90e0109180106080313029d0e0124050432862d01f00e01091b040f0a0a0107030509031804110802018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e021003010c010140010302080803013e0102301002020e02020101f00f091906190101af0800,488) else (0x2a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501071107060308190701329601b10721040302b007120f0f050235aa1f0603080712070102a60e0901210f060101fb04030e27050201ff05011b1d0a0601083802023e010302a607031502190208080101fe0105011b05030501050c07032007080132a701fd02060635010408014001020802020102b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f80711102001b606004201014001012501f8070315072707010a0101380804030102f7010302f2010302ee010302eb010302e7010302e3040301b3040010023e030102023c0301100838030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070901b10500,428)) else (if page<66 then (0x2d2ff40391030101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c050233b2010532ab010531cf01f80d1b0402319902b10608040332a601fd0c031905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d0601319702b026030502b0071f0202021c070101f80703022b050201f807062a040202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e1101b80900,493) else (if page<67 then (0x21e0202041c020208180202101020030101ff03011d040201ff040d030301fc030908101b060101fb04031e040201fb04111004025b31cf01f906110504042501ff030601f808090e0217060103d92f8602cb0304080c0d01160a0101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c01c1060001ff0302040830060101ff03020418050201ff03020c102001c0070002043c030102f0010202080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f70103432eac0390030102f520080e040101fc0102110729060201fc01022107190101bb0800,452) else (0x8040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e005130711050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e0208030110100202100e0202080602030101e01002043201c607210208060101c7090002fe0703040a0709010701090b0101b001e0100e010504070101d709030d0b040301c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c0408030101e00711030201e010080704012002060301100c0202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c020208083001c10400,357))))) else (if page<73 then (if page<70 then (if page<69 then (0x1e021003012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f06012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc0700101004030101f00c030301101002030101f00e0101cb040001895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b01042d34b00203015a33d6030331e0010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d001045b33ce1f030302b7010502ac010502a40718030330fc02ea070110050120010308020e030120040c01c90400,355) else (0x2b7010502ac010502a40711070101d9060001f807030e10050101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f806011110050102b7041b0401d60500080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e02200301100103020818030101fe010c02101201cf0700,338)) else (if page<71 then (0x41002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010233cf12020234b10103018934af020302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e1040031c219020101ff030204081001e0070002041c0301020802020404180301039001020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f003011801db020030f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18070101d90600,348) else (if page<72 then (0x28a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d020002020401f9040035b00101358701012d358502012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c03010208020204040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110040401e9040006021003010c01010801020e020803010e010208080202060201e70300081001e50300,314) else (0x1d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101ce02b7020001d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200,282)))) else (if page<75 then (if page<74 then (0x1a3010101a00101019b010101970101019302f10200019602ef020001ab010101a40101019c0101019702ed020001af010101a8010101a402e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d002c502003596010101d802c10200,288) else (0x18101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c0101019701010194038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb0200019d01010199010101910101018e02f7020034e6010101a702f10200,284)) else (if page<76 then (0x4e03cf02006301016001015c01015701015401014f03cd02006501015901015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a0101018501017e01017603a7020001900101018c0101018301017b03a1020001920101018e0101018901010185039f0200,233) else (if page<77 then (0x2401011f03fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901013501012e01012603f702003f01013b01013801013301012f01012b03f102004101013d01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015503cf0200,220) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb040004ca01002f01012701012301011b048102003101012d01012901012501011e03ff02003301012f01012b01012703fd0200,254)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4986 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4986, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨4986,0x369da6e0d486401fc0fc07883bc1b60d006682c015a091044021c10006102080f0070020,29,0xa55237220e47de928915b82e3491e12411930150068788fd1f421aa48c78e891d0a4dbc9b611901756386499292cc25f44b349a68e6c⟩,
⟨4986,0x6d3b4dc26607883b01d00db06803341600a90488184082038,43,0x3cec48c11bf120c46b489c8c981f983f285c50f9026f43fd47468b4e1b0c16e86bc8b4219ce2ba08ec11d71fae4b309688d870f984d703d687b9259a2f4827d118c15fa362071d0e19231e4d3473604c8⟩,
⟨4986,0x6c881e20e806d834019a0b605802a4122041,44,0x17a03e408e88faf26f44dd49b407880f3a1dd43d6936226ca28c49b5136426c04d688c787b916442d386c30ce7203a3ac476491d81fae4b446c392dd25982f4827d118c1c742eac57e8d881c324d3473604c8⟩,
⟨4986,0x1e20e806d834019a0b605802a4122041,39,0x2d7872708a4036828c03ba855e24822b74572937926e24de84dd918f19ce00205d58d860b7435e497a12d023b0475c7eb92cc25a22f4857e8d881c74386427d118c1b0e39b0264134d⟩,
⟨4987,0x69bc3900fc07c83a01c00db0680334110087,14,0x5af0e4e114806d056e937926e24da89b28a3026c426ec70c8008⟩,
⟨4988,0x1a907c83c41d00db0668324152087,8,0x192031f072711662318386497a12d0⟩,
⟨1882,0xd3708743e019807f03e41e20e806d83601a00cd06002dc1600a90530258110036,19,0x44d07fa90391f901d907580de90eb432d0764918f09f438e870c92d725ba39b0264134d⟩,
⟨1882,0xf1074036c1a00cd05802a4122036,54,0x6469139235a241889a091a1fea32602fe8fc817141b14758076523141d683bd0ec91d1a19ec59f8b4225ae4b745910b4e23b01eb43dc8bf526f420b49bd91d71fae4b3096892f425a02f4827d118c1c74361c6c30ce7231e2eac57e8d881c324d3473604c8⟩,
⟨4989,0xd64690043a0fe078839c1c00db063829812208704001840b004902080f0070020,20,0x127815e49380ae4115848fc92089330ac832349ac936f26d846409b0135a231e2eac70c934d⟩,
⟨1882,0x7883a01b60d006682c0152091,68,0x1fea44d059411ad26fa17f445186c526ca3e404d18a3126d423f49b8891f0f101dec3ca075a26f82fd43e6137a26b820b43d6937b23ae47605740b221fae26ec8b98e891d0a4d909b0135a231e19ec3dc8bab169c36182dd0d791b0e2d0867392d125dc4b3097d12cd25e84b405e904fa23182bf46c40e3a1c324d3473604c8⟩,
⟨1928,0x7883a01ca0db06802c0152091,37,0xe4e17be43287de8f3b1fea3fd87d991bf237245986c38b42264a4ba497a12d01f4232b43ad0b4e1b0c339c966129b259a2f4827d118c15fa362071d0e191d564d3473604c8⟩,
⟨4986,0x22d11087c036c0f107603a01ce0db068033017c0b805802b414c0a40508244110087,19,0x33f8683101403ea37dc5fa901d224644e48a090ec1fe63fd47468e19001600209a68e6c⟩,
⟨1882,0x3c41d00db06802c0152091,51,0x3e248e890171e3037dc81c901d224644e45c98b8e171a326068e137a1d603fc462891ad0f103bf07d08cad0eb43aac7648e8d17562d386c30d791b0e2d0867392d025a24b5c96e92cc25364b345e904fa23182bf46c40e3a1c324d3473604c8⟩,
⟨1928,0x21d07f03e41e00e8072036c1980ae053024411e087,13,0x1039203a3c608918fbe22722e4c5c6918c1d1a4c949a68e6c⟩,
⟨4986,0x3520fe07c83c01d80e4070036c1800be05e02dc152087,22,0x856108f1f12405c6fb903917ea3a247468e3a1c324b5c966133f259a4d2c9678c51235a46309688e6c⟩,
⟨1928,0xfe07403901b60d006602c0152091,55,0x42b08f4917c20bc38188dc01f11a6c323489c9123203a4de868d8d1c19301e207580ec91d1a3a287428bab001600206bc8d8725ba4bfc99b134b259e1d687d08cad169c361867392cc25364b347558c51235a4b445e904fa231838e870c8afd1b104d3473604c8⟩,
⟨4986,0x21d07f83d81ce0db066030016c0ae,15,0x450889c909c22463ab880e8ec909f43a3474512dd26884d3473604c8⟩,
⟨4988,0xe703fc1ce0db068033c122087,7,0x34d86469142171a3a287428e6c⟩,
⟨4989,0x11087e01f20f607a03a01780b20548290142099,4,0x1bc437107ba8e3a⟩,
⟨4990,0x7f83b81d00e406d834016e0b005682a4122037,38,0x5f391891bde4df468d8c9817261e4478c109c23323a347450b4e1b0c339c6bc92cd26884b3099b12cf1df831448e391ad25a22f4827d118c15fa362071d0e191b0e4d3473604c8⟩,
⟨4991,0x11088743f010007c83d81e00e807203301700b705802b414808c,6,0x67f1121213240e08371322⟩,
⟨1928,0x7403901b60d006602c0152091,54,0x80a0cfe17e0448485391f526fe34180f890ec26fc1de8891913926f82fd49bd11c70f1031448d68e8d1756002c0040d791b0e4b4496b92ff26444cd8967875a1f423bf06568b4e1b0c339c966129b259a2f4827d118c15fa362071d0e191d564d3473604c8⟩,
⟨4986,0xff074036c1a00cc05b82c0152091,51,0x1e443bd109c22463ef089c8b8d26fa32607d60d1c1dda43287270ccb207a31408b30e8d1d1435e4992934425d24cd8967875a1f423bf06568b4e1b0c339c966129b259a2f4827d118c15fa362071d0e191d5646e48df87881b0e4d3473604c8⟩,
⟨2144,0x7f83a01b60d006602c0152091,44,0x10c038c48f590ca10de4df479d8d1b1a3832605c691392246403880e937a22cc3a346bc92e9266c4b3c77e0cad169c361867392cc25364b345e904fa23182bf46c40e3a1c323aac8df87881b0e4d3473604c8⟩,
⟨4986,0x46022110007e03ec0fe07c83d01e00e807303801b60c005b02b41520a1,13,0xfad21584df47c49018201c45cc8c604fa1c323bf073604c8⟩,
⟨4988,0x3520fe07c83d81e00e5070036c1800b705682a414c096,27,0x3ed08479014215837dc7c4918c1d123a3471d0e1925a24b5c99f92cd26964b3c8df8eb009f43e8476492dd25984d3473604c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨4990,0x74036c1a00cc05982c0152091,51,0x326068e0b8d1dda44e486511231c9c1de85f387921bd2459874692e91df84df05fa8c5026f446fc8dc934b266c4b3c99792d11af221803c40cad169c339c966129b259a3aac3ad0bd209f4463071d0d871b0c2eac57e8d881c324d3473604c8⟩,
⟨4991,0x3520fe07c83dc1e00e5070036c1800bc05902b41520a1,16,0x1f68423c8560f721c623a247468e19267e4b3499b134b259e3bf08df8e6c⟩,
⟨1928,0x3a01b60d006602c0152091,46,0x8650e4e1e762f9c7d60deb26fe4df89be0bf518a04de843011bf23721e2077e0cad22cc3aac5d58b4e1b0c339c6bc8d8725a24cbc966129b25d24b3499b134b259e2f4827d118c15fa362071d0e190eb44d3473604c8⟩,
⟨2144,0x37561a907c83dc1b60cd06002e016e0b0056829814809604601f4082020,21,0x10140ec433f82af0fae15ca3ac081c903d1d9213e896692d725ba4b3092093791f4239b0264134d⟩,
⟨4988,0x3520f6076036c1a00cd05c02dc1600ad053029012c08c,13,0x7630f28405048f8cfe11ee3a2474292d725984be89668e6c⟩,
⟨4990,0x11807e03981c40db03fc1f20f607783a01c80db06803341700b7059029812c08c,13,0x8f1219a247c71e0794214e1d8c6fb91661d123a1470c8e6c⟩,
⟨2144,0x6eac3520f907803a01b60d0067033418c0c005b82c015a0a9053025811807d02080f005e020,29,0x77b0eca15048538ae81f12405c9bf0fbe1e303eb89be0860231838e870c92d125ae4c9496612e925f44b3499b12cf24824de47d08efc⟩,
⟨2144,0x3a01b60d005802b4152091,53,0xaa11462214442505400f3a21803e586871f6e20b45c98b8e171a2b749bd8c981ad4343c35487b9175616e86bc8d8725e84b4092093791cd41d689b2136026b4463c9b6119016441e209660bd2231838e85a70d8615fa36206738e1909f439b0264134d⟩,
⟨4263,0xcdd03c01c00db06001f409a04101c00dc05a020,25,0x52e0998158c09b884a14622a840c0000815fa488092093791cd438649b2136026b4463c9b611900f941320736134d⟩,
⟨4988,0x3374230112088443a1f80e403e41e00e8070036c1a00cd063830016c0b005602a414c0a104702200fa041,50,0x8300e3115d04df42b191bf1dfa1f908d68d30191a250c89c8936120c429c572855e0f3a1dd43438e9326f61f28571118c1d563a3471d07b915fa16e892093791cd438649b2136026b4463c9b611900d8a3e2880e900e09f44d3473604c8⟩,
⟨3475,0x46010007e83e41d00db066831c152091,6,0x8d690ed1b263e248c611e9⟩,
⟨4989,0xfd074036c1a00c705b02c0152091,42,0x48309361230250c79d1138235a43b06980eb123ea364c7648e8d1756361c96712d125ba4c943ad0b220f1032605c50f8a10c04b305e9118c1c7413e85a70d8615fa36206738e19203a4d3473604c8⟩,
⟨4988,0x74036c1a00c705b02c0152091,42,0x9be082d15ba4dec9be8bab1af2361c96692ce25a24bd09681336259e39a83ad136426c04d688c7936c23202c883c40b4e1b0c339c5c50f8a10c04b305e9118c1c74386427d0afd1b104d3473604c8⟩,
⟨4989,0x33741ce0e403e41e00e8070036c1a00cd063030016c0af04702200fa020,32,0x1a6c3f2c89c890615ca429c2af079d0eea1a1c416937b15c43a347450e850f722bf492093791cd438649b2136026b4463c9b611900d8a40749a68e6c⟩,
⟨4988,0x3a01b60d005b02c0152091,56,0x238a34c080c0eb123ea417c82f11e915ba4df470301f126f845cc7648bab001600202dd0d791b0e4b3896e92ff265e4bd09681336259e39a83ad136426c04d688c7936c23202c883c40b4e1b0c339c5c50f8a10c04b305e9118c1c74386427d0afd1b104d3473604c8⟩,
⟨4989,0x35210107e83e41de0db066831c16e0b005782a414c087,24,0x23142f9c6fb8deb2028423c89a8efd235a43b07e4118c1d123a3471d12d125ae4b3099f92cd17ea38648f48e6c⟩,
⟨2352,0x2300fe073838c1b608083f41f20ee07403981b60d0066831c16e0b0054829811c087,26,0x3b1879423144d405f389471bd64050498108f21c644d477e8f3c235a45cc8c60e891d1a3a287428e3a17ea38648f48e6c⟩,
⟨2730,0x1a6f07c83c01b2099,5,0x136a15424d945551362⟩,
⟨2352,0x3f41d00db06802c0152091,81,0x56f127824cc4830a3126d41de8550855d0df81a802ad0687105a2aa84d411391eea323481d09300fc834c09be8ae523ea2ba06c991e91d1a1ee45d585ba1af2361c96712d125ae4bb897f933f259a4cd8967924124e44de4735075a26c84d809ad118f26d8464036281f517ea4df09680b220f102d386c30b8a1f1421809660bd2231838e827d000b00102bf46c40ce71c324d3473604c8⟩,
⟨3475,0x7b03d01d00db06802c0152091,44,0x21c63f2c5ed0d301f8a39388560f7520dc45cc5d58d87259c4bb899b134b259e1d680fa8bf526f84b405910788169c36185c50f8a10c04b305e9118c1c7413e8005800815fa36206738e1912604d3473604c8⟩,
⟨3475,0x3d81d00db06802c0152091,48,0x15ca15787e287631bee405c6c985ba1af24b5c920937916442d387c5086025982fd49be0add1cd41d689b2136026b44db08c8082d26f624c03c412f425a02f4827d118c1c74361c6c30ce7231e2eac57e8d881c324d3473604c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1882,0x1d00db06802c0152091,78,0x7b0091a1230241849b09431a60404c8718e310ef438f07aa855e237e3bf48560ae5207440e481e8d93105a3a4c56e937b126007d45fa937c19302e287c5086016441e2092093791cd41d688b98eab1d1a4db08c8136426c04d688c78bab001600205a70d8619ce16e86bc8d87259a4b3896892ee25984bd0968133626964b3c5e904fa23182bf46c40e3a1c324d3473604c8⟩,
⟨1928,0x1ee0e303f81de0e606b034418e091,4,0x1b52438c89c10e7⟩,
⟨2144,0x99838c0e606d834418e091,10,0x49b1123128236b48718daa22e63a349a68e6c⟩,
⟨2330,0xf707a03a01b60cf05b82c0152091,49,0xf601f5843289bf8dad1b62369c8b30bab1b0c4b4497492cd20721e483bd0f8c1a6042a8430078803ea2fd49680c5000160020673903a207a361c99292ee259845cc69f075a1af24b385e904fa23182bf46c40e3a1c324d3473604c8⟩,
⟨1928,0x7b83d01d00db05b82c0152091,44,0x215830a86d490e312342c247c60d30215421803c401f5207440f45fa8c5022e6339c5d5800b001036186c392d0259c4bb899292cc26964b3c5e904fa23182bf46c40e3a1c3234f8687075a1af24d3473604c8⟩,
⟨2330,0x7b83d01d00db06702c0152091,53,0x10ac1ad4417c7c60e061a6007c475890ed238e31448dc11ad1e76247848310d821de44e47648ce71756002c0040d861b0e4b3896892dd25984c14968133626964b3c5e904fa23182bf46c40e3a1c3234f86bc8daa1b6840743c40e8d0eb44d3473604c8⟩,
⟨2352,0x45022410e83f81f20f707a03c01dc0e8070036c18c0c005b02c81600a90508238110087,27,0x3eb46e310ac1df8417c7c60dd91c0c34c00f88c5120303ac48b98ec909f438e870c800b00104b749979336269639b0264134d⟩,
⟨1928,0x3dc1e80e806d82c0152091,48,0x189e07d47570e06213c417c8f589301282455049b11231b5a24686da100e203a1e207648e8d1d14339c5d5800b001036186c392cd25a04b3896e934425984cd89678bd209f4463057e8d881c74386469f075a1af24d3473604c8⟩,
⟨1928,0x1ee0e806d82c0152091,48,0x120c44e448f0dad224233f87c60db41a603ac480e8c51169846e081c91ad23d046208f491bf1e1a42643c40ec91d1a339c5d58d87259c4b4496e92cc26444b345e904fa23182bf46c40e3a1c3234f8687075a1af24d3473604c8⟩,
⟨2330,0x230116889044221d10007e01fc0f907b03d41e00ec07403801b60c005f02c01520a10470230110087,21,0x1f521d83818698117c1e3e3e2885611ad19fc47a48df8f0d2132463027d0e190016002073604c8⟩,
⟨2330,0x11808b444822110e88003f00fe07c83d81e00ec07403801b60c005b02c01520a10470230110087,34,0x2ae87cf0eea20b48478aaa21582ba07ba906e12342b947588ec909f43a247468e3a0b744b7499f924126f239a870c936426c04d688c7936c23204d3473604c8⟩,
⟨2352,0x66e83f00ff07c83d81e80f007403801b60c005b02a409a020,24,0xa80429c3e5079d0eea20b456e8aaa23ea2ba07ba906e1c7449049bc8e6a1c324d909b0135a231e4db08c8134d⟩,
⟨2352,0x19ba11808b444822110e88003f00f907b03c01d00e006d834419c0c806002d81600a90508238118088,35,0x32d08c48bfb23323c607e68f1f1f1446b467f11bf1bde3c3484c89301234247848310ef227246307468e8a0b742cfc71d0e1915fa13e89a21305203a4d3473604c8⟩,
⟨2371,0x46021d0f603fc1f20f607803a01c00db068833018c0c005b02c0152087,23,0x46fc6378f181f3c313c7d091f51d5c466484e118c1d9213e874512dd26884550891901d1d1a4d3473604c8⟩,
⟨2892,0x3d80f907a83c01da0cc,3,0x44848f491bf⟩,
⟨2330,0x1d00db05b02c0152091,49,0x137a18a23c7c0fa8e061eea2d3048d0943128224d88918dad126036d06d5101d1d1a339c5d5800b001036186c392d0259c4b4499792cc26444b3499b134b259e2f4827d118c15fa362071d0e191a7c34383ad0d790f104d3473604c8⟩,
⟨2352,0x9983f81d00e306d81fa0f607a03c01c00db068832018e0b805b8298122087,16,0x123c241884790ef22724050646876310c01e507448e8d17ea38649a68e6c⟩,
⟨1995,0x7f03d01e00e806d82c0152091,65,0xc8d161243bc34b87cb0d4015743bd093026b820b43d68aaa1c9c42b05740f7520dc1ee45d585ba1b0e4b5c97712cc267e4b34982933626964b3c687078803ea2fd49680bd209f4463071d0c50123434f83ad0d790016002057e8d8819ce2b9492093791cd4361870c936426c04d688c7936c23204d3473604c8⟩,
⟨1995,0x3f81e00e806d82c0152091,42,0x4168aaa0abc2b745f3876323d237bc78690170f96490457293791cd44db08c8136426c04d688c78bab1b0c16e86bc8d8725ae4b305e904fa231838e83c40c5017ea246857e8d881c324d3473604c8⟩,
⟨2352,0x7c03d81be0db03f81f20f607a83c41dc0e8072036c1980c005b82c0152087,20,0x1f3a3ff87d091891d602f9c6fb91e91bde3c3480b8ec909f438e86280bf51c3239b0264134d⟩,
⟨460,0x69bc1f80e006d83200b0005,4,0x39828c08b31173⟩,
⟨2369,0x14107f03801b60cc04001600a0020,18,0x2b7090314624da89b8927015c84de491f924126de4db08c8136426c04d688c7934d⟩,
⟨1380,0x1fc0e806d82c0152091,70,0x67f0efc0d2e1a803e7856412821dec9ae082d0f5a07304d411d722a42ba07ba906e126043b08dc877a21c636d06d88da91b5e1f2c8b98e8d26b2463c3dc8bab1b0c16e86c38b4225ae4b7497712cc26444b3499b12cf12bc34383c401f517ea4b405e904fa231838e8628091a1a7c1d686bc800b00102bf46c40ce71c324d3473604c8⟩,
⟨1995,0x3fc1c607f83e41ec0f106d834418e091,10,0x876119921c647606d88da922e63a347450e6c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2352,0x7f83dc10007f83e41ec0f006d834418e0b7,9,0xfbc21ce43b07e2919920463a347450e6c⟩,
⟨2144,0x4601fe0fc07182800ff07c83d81d00e606d834418e0c004882000fa020,23,0x1f902b1909c0f941dec873882d21c62aa8727077a1cb021808d691732318463c7468e8a1c321f2c736134d⟩,
⟨2369,0x1a6e13f03f01e00e006d830010006601f00e8058020,27,0x241841d077a14a228c43bd8a9d1542150037e07ca0ab420b4746924126f22b747350e1926c84d809ad118f26d846409a68e6c⟩,
⟨1380,0xe806d82c0152091,68,0x368229051809410d523e307e287e4213844e48760c8d191629bc4300add23ea2ba0498124126f239a83e5856403ea2fd4628091a0f1034f83ad133626884c9497712d1259c4b3c96812cc17a426ec8c604fa1d1a3a289b6119026c84d809ad118f1c74339c3dc8bab1c32002c0040afd1b1036182dd0d791b0e4d3473604c8⟩,
⟨1380,0x6d82c0152091,14,0x51b8a3115263e142b20d871b0c46309b2136026b4463c70c934d⟩,
⟨1380,0x36c152091,32,0x141236cc6b4101d146030cc51b8aaa15423e148f8136a26ca3e3057c131b26c436286c18d851b12362c6c685642318463c27d0e8d1c3239b09a684c8⟩,
⟨1882,0x1b23d3783841b607d03880c0022005,25,0x87f0dae294814303e011a606840db829912f622909bb13651ca44d8c55d136222cc45cc70c924e25024de49b882dc⟩,
⟨1928,0x36460f907403841b60d0054821c0e2030,31,0x1d4c3f2079d0a8a15682a708510b3620b49ab875a145027688c78e891d1a3a2851f0e441cc63864920937926e20d987648eab0ac800209a68e6c⟩,
⟨1995,0xdebe9bb3a20c003e81c4074030012008001e00c,7,0xcec343855905e42144920882d⟩,
⟨2144,0x6eaf4dc0f907403841b60a90388140060005,35,0x4cfc99a02f420be46948f48add0f9601ac031009104ae166c9ae082d0f5a1edc9ab918f09f43a247468e3a1c88398c70c920626f20d987648eab0ac84d3473604c8⟩,
⟨1928,0x1b2307c83a01c20db054821c0e2030,49,0x1125005e2410046901d0178088461a05ba2670287882f917b234a06e814c8add11484dd83ad0e5226c62ae89b1086012bc1e2000409bb1d123a34745136026b4463c71d0a3e1cc63864903137926e20d987648eab0ac80b709a68e6c⟩,
⟨1928,0xd9183e41d00e106d82a40e2030,33,0x6c80ee847a48308f5420be1e981f008d311484d9472913620f6c20b09ab933726a22bf45810b040f100d988c60eab1d9238e82b20e441cc638649b8934d⟩,
⟨1958,0x1e20db06c02c4152060,9,0x136526c428887a5118f09f439b0264134d⟩,
⟨1974,0x8003e41d00e106d8324152087,15,0x407487e0f5516aa30dc8c60e891d1a3a2871d0e6316e638649a68e6c⟩,
⟨2144,0x1babd3704041f20e8070836c152030,20,0xea61f902a285590dea2ba0731924126f22bf42cd882d231e391070c8ec90ac84d5c755934d⟩,
⟨2330,0x7c83c01d00e106d82a40e0030,43,0x1bdc82e902d145228a04af02570532228c3db086006e8166c57e918d105a4d5c9b1120626ca4de49b50a9e154246307558ec91d123a34745136426c04d688c78e3a0ac828f87220e631c320b709a68e6c⟩,
⟨2352,0xdeb04001f20f007403841b60b805882040e2041,31,0x42787e18e7a1f143e9c99f934426684ccc82f898f15b8216842884fa1d123a34745136f26d846409b2136026b4463c4d00e631c3239b09a684c8⟩,
⟨2352,0x4001f20e8070836c1620a9,38,0x3a987750fc815142ac8930247e4810903025707c00a6445187b626b438e81b30afd0b3620b48c78e441d9215909ab936226ca4da83c4091a0f4c398c70c8a3e0e583aac16e134d⟩,
⟨2369,0x37ada6e0a004041f20e8070836c152030,22,0x3a987e40f3a15142ac855626de4db08c80e6315fa166c416918f1c883864764856426ae3aac574134d⟩,
⟨2371,0x1a6e07f03a01b60d806002c4152036,15,0x3ac096f0fc118661d4c3ba8ec9231e13e870c8afd26ae4d3473604c8⟩,
⟨2522,0x1a6e13308602b011006d82400fa0710300154060020,26,0x19809360998241828a090e033c119c03780650122095c1f98e8d098c38641b30ec91d56002057e935713161320736134d⟩,
⟨2730,0x34dd9d10b8044010007f03e81c409e03a0180080022005,6,0x35406ef0d0e24fc05d03e8⟩,
⟨2144,0x37ac10107c83c01d00e106d82a40aa030,54,0x16b03e014f8228c61d893315544bd461a101d13b4480c93f1264248048f891e923b12822b9056e136f26d8464051f0e6306cc2af09b2136026b41edc2cd882d231e391070c8ec90ac83aac0040afd26ae2ba08d291a610c04d889b2936a0f10246816e134d⟩,
⟨1958,0x1f20e8070836c1620a9,32,0x248215144300943234c2ba0498059b105a4d5c9b1136512d44da83c4091a13763aac764936426c04d688c785640e58268072207a61cc6386451f134d⟩,
⟨1958,0xf9070836c1620a9,31,0x95c2cd920607c00a64416935726f20d988d88f86152622707be0f7e0f4c39108c60eab1d924db08c8136426c04d688c78e190ac81cb016e134d⟩,
⟨2144,0xf907483801b60a9,11,0x28dc5188a931f0a46309b2136026b4463c70c934d⟩,
⟨2352,0x6eaf4dc0fe074036c1b00c005882a40e2020,10,0x2a2885212862b94396082d231e49049bc934d⟩,
⟨2371,0x1f20db05882a40e2050,55,0x4cfc99a02f420be47d449811e915ba39383e588a300d60188032809104ae3a247468e3a0e580dd08c6800815fa21809b28a32240c4de47350aab26c84d809ad136c23204d703d684fa0f72166c4168a30231e288451b8e191d9215908d087a61d564d3473604c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2371,0xf906d82c4152071,31,0x4bd461a0b5c1c9c407449988a312060fcc1f403e007cc250c9b28a32146e3a349b0135a231e0dd08c6856416e62bf48d08e1910c01e989a68e6c⟩,
⟨2522,0xe8070036c1b00c906002dc152087,16,0x16a24b3c5b492af1822353c9628c3322cc46307558ec90ac82dcc70c934d⟩,
⟨2730,0x11803e41d00e506d836016c0a9,9,0x11eb20303dc872c11b922e638649991338⟩,
⟨2892,0xf9074036c1b00c905b02a4140087,13,0xcc91802314463e0b69235a2aa865e9166231838e85b98e19⟩,
⟨2892,0x1f20e006d83601920a9,27,0x434c8670cdb19be31d855512f225d44b3896392c51a9e2d304ed116623183aac7648e3a0ac82dcc57e91a11c3221807ae934d⟩,
⟨2894,0x1f20db06c02c41520a1,38,0x9e88a326c44d949030a3126d44de45508e6a1e904b106a785ba1d563b2427d136c23204d909b0135a231e38642b2072c0f7246340040afd2342250c7ae8b4c0f4c4d3473604c8⟩,
⟨3114,0x8941d00d80548280132087,8,0x19922fe46008cb9259c4ab871d0b73⟩,
⟨3073,0xd406601d00d80548280132087,6,0x6648bf9180232e471d0b73⟩,
⟨3183,0xcdd03c01c00db06402400e0030,25,0x13d11464d882d69365240c28c49b51379154239a87558ec926d846409b2136026b4463c70c87b9231a002057e934d⟩,
⟨2894,0xf906d83601620a9,19,0x3e3079a0f3618de30a85a70b4c09f438642b2072c15fa468443007a612864d3473604c8⟩,
⟨1958,0x7c836c1620a9,34,0x26600b4015a21301ef9365267c20ac4520a3026c43d207a68f4a1ebe31bc72709a8169c250c004037415fa46348d087a6231e13e870c85640e581320736134d⟩,
⟨2371,0xf8078036c1b2011,22,0x53d03e2113239344d409bb26ea49389bc91ef153e47b88f8136c232039a49b2136026b4463c70c934d⟩,
⟨2894,0xd3704401b60900388124060020,8,0x4ae0f8014c8374231a4d5c16e134d⟩,
⟨130,0x6d82c4152050,61,0x69701043ea05408e8c268630dc8d38add0f9601ac031025701223a247468e8a26b81eb43db8e691c32002057e89301ed8228c5a7120626f21cb04a18374231a47bc54f8f4a23dc4d909b0135a26d846402cd882d0c5413e833d918f1d9215909ab936226ca4da88f807a61d5639b09a684c8⟩,
⟨130,0x36c1620a9,49,0x12f518682d7480e890307e60f984af00821ed8228c5a709430b362dcc1ba082d153e2bf48c6862a1e944d5c9b1120626ca4de49b511ee23de47c03d3072c1d563b2427d0e8d26d846409b2136026b4463c70c867b0ac84d3473604c8⟩,
⟨1958,0x3e01b60c9054821c0e2051,18,0x493094326d846409b0135a231e38e870c8082155625781f403661d923aac2b2134d⟩,
⟨1958,0x34dc0db06482a40e2051,30,0x499936a18761e205a60e4e0f4c0fa09b0135a07a80d982b20eab1d924bd09680b4115d2463004104fa1c743db08c78cee1c324d3473604c8⟩,
⟨1974,0x34dc0f9078036c1920a9,59,0x34c07ca10aa19fc448c68490dd21a02e4c66e0cd51dc437ac89c0c1918a02f9c8d311391554396077e91b90f6c30ec5b50b4c1c9c459874685640f5a1edc7648eab167e4b38968932525984a6c96692f425a04cd89678b4115d2463004104fa1c743db08c78cee1c324d3473604c8⟩,
⟨1958,0x1a6e06d8324152071,56,0x1e78240c56e81800f961a1c03583010174095c048859b105a48184998b6a187639109bc936a128639a48f791f00f6c1e9897a12d0168200201ea0ae90f6e4d5c8b3118c09f44db08c8136426c04d6871d008219dc38647b6118f15560d987648eab0ac84d3473604c8⟩,
⟨1958,0x6d8324152071,5,0xa301ca41e9851b8e19⟩,
⟨1974,0xd37836c1920a9,8,0x169839388f8136a26ca39489b10e19⟩,
⟨2352,0xf9070036c1920a9,3,0x2d307270e19⟩,
⟨2371,0x1c00db06c032416e0a9,47,0x45b48610cb7104a3e5c682085b1bd627685f38bf518a045cc79e932f259846e477e8d0919202da88b312f425a039a4498136426c04d68755856425364b345a08ae90f6c463004104fa1c743db08c78cee1c324d3473604c8⟩,
⟨2371,0xe006d83601920a9,32,0x19be43dc6449139224640744a18c9016d4459874692f425a02d0457487b62318020827d0e3a1ed833b8734893026c84d809ad118f1c324d3473604c8⟩,
⟨2522,0x1b2213307c02c00f107403941c00db068032418a0b002c014009a020,14,0x2b58ae8126c3fdc89190dd21a03a349b2136026b4463c9a68e6c⟩,
⟨2306,0xd91099846021d0f8073039016007883a01ca0e006d83641920b0044021c0a0020,25,0xae81faa15ac89189332272322466d09da120443e88c604fa1d123a34742936426c04d688c7936a13504d3473604c8⟩,
⟨2522,0x99c3980f1072836c19a0c9,5,0x901123e3a247428e6c⟩,
⟨2730,0x3941c00db06803381920a9,61,0x13a0a4215e00e88add1fe02ba02b5893313763aac7648008157826a048189da12040fb87448374231a3a144a1927226f247bc9b611900b5a28bc9ab856425e84b4096892cc168439a49b212fa259a2d0457487b62318020827d0e3a1ed833b870c936026b4463c9b511f012604d3473604c8⟩,
⟨2730,0x1ca0e006d83401920a9,65,0xfab19fc3fdc7c810dd1f94450c66d10e019122aa874512ff26964b3c77e93501a12276848103ee26d43a241ba118d1d0a250c939137923de4db08c805ad145e4d5c8f812f425a04b449660b421cd224c09b2136026b44be8755856425364b345a08ae90f6c463004104fa1c743db08c78cee1c324d3473604c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1006,0xe5070036c1920a9,62,0x9d05210af0074456e8e8b15d043dc2c18aaa13b424081f709bb1d563b247448e8500102d081ba118d25984b4497d133f259a4bd09680b4115d2463004104fa1c743db06770e691c324da855e11f00b5a28bc9b2136026b4463c9ab87b60ac849c89bc91ef12604db08c809a8128639b09a684c8⟩,
⟨2306,0xe006d83441920a9,59,0x4258410082d167c35204258d491a742b945850c4c17ea407457410fa21ee43d42c18ec91d1a4b4494f92cc26444b345a091f01cd216b451793570ac849c89bc91ef26d846404d4094318a246c01f7093026c84d809ad0ae90f6c13e871d0cee1c3246300410f6c231e4d3473604c8⟩,
⟨2522,0xdd5ec884600f107383801b60ce064829810e0800308160040011,20,0x18982b9480e893c120c15e42b583e7126644e4746936426c04d688c7936a24e44de49a68e6c⟩,
⟨1006,0x70036c1920a9,61,0xf9417243ebc69b0fe3228227685740fd516b624086288c8b23600fb84d409430b5a28bc73491ef23e024c08b30e8a1d0a4db08c8136426c04d683d687b71d923aac5a10374231a4d5c2b212d125fe4b3097492cd25e84b405a08ae90f6c463004104fa1c743db08c78cee1c324d3473604c8⟩,
⟨2306,0x78836c1920a9,46,0x364077a23de448c8d211a21fde324063710fb1d1a4db08c812d116d439348b3113918764bd09680b4115d213e871d0cee231802087b603c9105a39101f70e19231e1edc7648eab06e846349ab87b60ac84d3473604c8⟩,
⟨1006,0x36c1920a9,22,0x48d0a9c12040f244168e4407dc0dd08c687b726ae1ed83d30f6c1d563b248c7936c232038642b2134d⟩,
⟨1958,0x7c83c01d00e106d82a4082030,47,0x151442d077520c03d544a09336247e4b4496792cc240848185a08b7304ae166c57e83e005324d5c451936226ca4da83c40366123446307558ec909f44d909b0135a231e38e82b2008207dc39107318e19269a0b7073604c8⟩,
⟨1803,0x3e41e00e8070836c152041,16,0x6e80f248c687b726ae4d889b2936a15421c2c3d30eab1d92463c2b2134d⟩,
⟨1803,0x1f20f007403841b60a9,17,0x3cd0f102a849b5037426ca46343dc9362105820b4385918f0ac8391070c934d⟩,
⟨1803,0xf007403841b60a9,26,0x5a7059b0e1a20b49ab88a326c448189b2937926d42a708f791f00e163aac764936c23204d688c7856407dc391070c934d⟩,
⟨1928,0xf807403841b60a9,50,0x3bd0545120c2ba049b0b3d07bc240c12b855b05320f245b983740b362bf48c6882d0f6e4d5c4519362248248189b2937926d447bc8f8118c1d563b2427d0e8d26d846409b0135a231e38e82b2008207dc391070c870b269a0b7073604c8⟩,
⟨1803,0x7403841b60a9,31,0x453480e91441eaa4c609688cd416822dcc57e935726c44d9451111a21cc61e20385918c231e13e87448e8d1d1438e870c8082147c4d3473604c8⟩,
⟨1928,0x7883a41b60a9,12,0x23dc3e087c00f7f23184db08c8136426c04d688c7934d⟩,
⟨1928,0x7c03841b60a9,28,0x169c166c386882d26ae228c9b1136526d42a708f80eab1d924d688c7856407dc391070c920626f23e188c6136c23201e20385934d⟩,
⟨1803,0x3841b60a9,31,0x2d382dd070d105a38a48d88a9311383e107be0f7e1cc61e2090313791f0c1c2c722118c1d563b249b6119026c84d809ad118f1c321590041134d⟩,
⟨1928,0x69b82200f906d82a4092041,51,0x1de84830560248224d87eb937907bc25789b8890318de095c5190a310ab62d3814c814123183a349b2136026b40fb800412cc25a22d0404104fa1c7421805b98afd1c32166c7648eab0792463c3dc8374231a46843858564269a0b7073604c8⟩,
⟨1958,0x3593a6e07c836c152041,47,0x2b9481e85320e9c1dd42ac8545109849046379379099828dc9b880ad14644da81f70008267e4b342cd83c90f720dd08c68d4f10b64b189680b41010413e871d0860231e2dcc57e91a11c3215903858eab1d9239b0264134d⟩,
⟨1402,0x34dc0f906d82a4082036,58,0x2bd084e15c83a048c5103d180430443a707750ef44dbc9b61190167e4cfc966859b1a9e216c96312d01682020827d0e3a10c02dcc57e8e191d563b249379203134626ec1ef8a3126e24de4903078826c84d801ba118d23421c2c2b208a326ca1e981f7135a231e39b09a684c8⟩,
⟨1402,0x1a6e07c836c152041,60,0x238e46b48378e8b23d22b9056e084b10942ba02a2857a146239a89b8923f26f24810903078811464d943d303c90b36216c8c60eab1d924dbc9b6119026c84d809ad03ee0f720dd08c6856425984b4499f92cd266c4b3c5a0808209f438e8430118f16e62bf48d0870b1c3239b09a684c8⟩,
⟨1870,0x7c836c1820a9,51,0x25a80d7053611460e709b2927226d414849bc8aa115ba074473505ad146e42ec7af89a713e626ec7558ec91d123a349b6119026c84d809ad03ee06e846342b20008267e4b345a0808209f438e8430118f16e62bf48d0870b1c324d3473604c8⟩,
⟨1402,0xd3703e41b60a9,5,0x82d0af4463c3a7134d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1402,0x3e41b60a9,50,0xa4803414ac24109bc8e8b2260475c5509371039825ec9b508c5146e0a649bb1365146022909b193620af44cfc9668b4116e600201ba0afd231a21808d09166137645cc8c784fa1d123a3471d0e190ac802081f7070b1cd80b709a684c8⟩,
⟨130,0x3f41b60a9,76,0xe5a108020f896a0eea0a3804a80341f321f9052a8903104a3ed87460e8b2260425c8608e891d1a48e45a3118c053220b405f05ad240c1edc7558ec902900f7c1ba118d0ac80020927137923de268c4dd8a2f26ea228c1f7133f259a2d0404104fa1c743e08734870b23dc4d909b0135a26d846408c78b7315fa4d5c9b1136526d447c02bd0e191cd84d3426402dc⟩,
⟨130,0x1b60a9,39,0x14d84b50578035c148456e81d101040f7c00403740b5a2bf48c6935711464d88939136526f2268c9b50a2f23de47c02bd070b07dc15904dd8eab1d924db08c8136426c04d688c7934d⟩,
⟨1006,0x1b22d37036c120021,14,0x722082d1462166c2d68eab1d924d909b0135a231e38649ab934d⟩,
⟨1380,0x6f5f645a6e07e036c092011,44,0x205a1dd453e855704ac398c3e500cf0c98062c4168e44146204f456e88db11b84d909b0135a1c3246340040afd26ae48d4920936526d4257812b83ee07ee0ebc3db8ec91d56481814c0626231e02089a682dc⟩,
⟨1402,0x1bd7d3703841b60c90390120040011,52,0x2350298498b0c8b0bde451066f095a15d01490266025d00840344067864c105a3934722118c1d123a289b6119026c84d809ad118d0288002091a924112bc095c1fb83af0f6e3b247559206053018988c7808216e8386457e9357269a132073602dc⟩,
⟨1380,0x37afb22d3703f01b6011,40,0xbde097413a83b40c961de81f80a37146215e8451856404ae0fb814c03af07ee3a3470c87b71d923aac0a2000815fa4d5c3130082240c48d455e136426c04d688c7936526d44d3416e0e6c⟩,
⟨1803,0xdebe9b81b60c003600dc040008,25,0x52e0998151c09a86a00d0e097c0a2000815fa4d5c91a92410e081edc7648eab0c9820b4313118f01041320736134d⟩,
⟨1870,0xd3703f01b60d004882040cc061,25,0xff11b3a298c73511ef15ba213842504fa26de4db08c8136426c04d684168bab15fa4d5c70c918f147c4d3473604c8⟩,
⟨1589,0xd3705001b60c0040018404e020,14,0x2f306870ab218d49ab8626105a1c10041118f0f6e3b24755934d⟩,
⟨1870,0xdebea734dc0fc06d82440c2008,35,0x228c6d488db1cd42b743a7084a0c6a099c12e936c23204d909b0135a0288002091a92410e081edc7648eab0c9820b45d58e190c4c463c0410a3e0b4e2bf49ab934d⟩,
⟨1928,0xdd583f018006102080e0060020,3,0x21282a90add⟩,
⟨1870,0x6f5f539a6e07e036c0c2010,59,0x3e8c9960cad266c4ccc642105b253c46d05ab0b5516a82138574035e174236a46ce8e4e1c824730735136823de1e20451829c0e9c169c51f118c09f44dbc9b6119026c84d809ad124116de1c103db8ec91d5619304168bab06e8463457e93571c3218988c7808205b84d3473604c8⟩,
⟨1958,0x6eab538100070836c140060,19,0x38bc88d0a0a11464dd473188db26d047bc9b6119026c84d809ad118f1c320208736134d⟩,
⟨1974,0x69b82500e106d82440c0049,23,0x27d853e88d70cac05549b2136026b41898004082d0e082eac57e93571c3202088c787b71d923aac736134d⟩,
⟨1380,0x1bd7d9169b81f80db,49,0x15115382b7488b111b1b3a38b85d1931926304c6c5048da81132228c3db0d6814621d383260704105a2eac1ba0564231813e89b6119026c84d809ad0e190f6e3b247558626231e02088c6800815fa4d5c91a936526d439b09a684c8⟩,
⟨1974,0x37afb22d37036c0c0010,51,0x2a043188697211e29f468d133f1c5a38b85bd8e3017464c5c98c131b141236a044c88a30f6c0ddc1ba0e891d1a18988c68afd26ae4d703d684fa246a4d949b50564105a1c107220a3126c84d809ad0e190104463c3db8ec91d5639b09a684c8⟩,
⟨1402,0x37afb22d37036c0c0048,14,0x2bd08a315784d949b50a3126c84d809ad118f07dc0fdc3db134d⟩,
⟨1402,0x1bd7d9169b81b6060,38,0x5140e6311ae15e84af0a7d04ae0fb8067829807ee1ed8382082d1c8828c47448e8d1d144d909b0135a1c321edc7648eab0c4c463c041000815fa4d5c90312350ac80b709a68e6c⟩,
⟨1974,0x1bd7d9169b81b6011,35,0x222013a80c407681de81f8013d04ae0e8c14c03af07ee3a343db8ec91d561898041118d00102bf49ab9206246a2af09b2136026b4463c51b857a1c324d3416e0e6c⟩,
⟨2124,0x8003f41d00e406d83601a00c905c0258110087,15,0x337c64592f223504d0099f0dee19682da48b3118c1d123a3470c8e6c⟩,
⟨1589,0x6f5f645a6e06d81a4090008,66,0x5868f8f1898322c6b90ae5236039a48f78e4e10982fd471e8daa0eea1de83858a5a14c2212c57405ef0c6a17d012e84fa1d1a4db08c80144001048d49208abc26c84d802b20a3e146e2dbc2d3857a0e081edc7648eab0c9820b45d583740f6c463457e93571c32189804108a326ca4da89ad118f14fa39b09a684c8⟩,
⟨2124,0x6f5c0d804101800b404800c,2,0x17786a0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2144,0x69b82800fd07c03a01c00db06482b4122020,20,0x15ca16188ec8ae81ae439a48f7936c23204d909b0135a231e02085d58afd26ae3864736134d⟩,
⟨1363,0x34dc14006d8300100020,14,0x29085530a484d5c38207b71d923aac326082d0c4c463c041134d⟩,
⟨2144,0x34dc14007e83a01c00db06482b4122020,17,0x13352680417c74091e91c9c39044300fad15d0154c5d58afd26ae3864736134d⟩,
⟨2201,0x7e02000f907a03a01b0099,2,0x82f8e41⟩,
⟨2306,0x1a6e0f804001e20ec074036c192091,8,0x1fee36a46ce918f09f439b0264134d⟩,
⟨1589,0x37afb22d37036c0d2048,63,0x417c7270e411cd224088e011aa26584cd45379341268022208c90a5a1502213034b886000c418d453e918c1d123a349ae07ad09f40510004062615784d909b00564147c28dc416870401041edc7648eab15d0154c2d3857a17560dd03db118d15fa4d5c70c924111464d949b5135a231e4d3473604c8⟩,
⟨1589,0x37afb22d3703a01b6048,58,0x82f91e91c9c3904734890226584cd49a0934023242a04426069710c03a24746936426c04d703d684fa0ac828f857405530b4e15e892088a326ca4da89ad006204d018d40a2064c105a189891a870417560dd03db118d1c3202088c787b71d923aac0040afd26ae4d3473604c8⟩,
⟨1589,0x1bd7d9169b81b6048,19,0x446854e8e69222618d4451936c23204d909b0135a231e4d949b50a3e146e15e870c934d⟩,
⟨1697,0x34dc16c0a004981b60c003e01b40cc064030812404e020,28,0x998079c021854711cc1a8434a800b0288002057e9357146e386438207b71d923aac326082d053818988c78082099039b016e134d⟩,
⟨1380,0xdebec8b4dc0db,61,0xa411fe03fc46da077a0e161a8493b0a422456367453e826704ba2b9432988d70cac19400aa829c11b618d44258ae80aa61930382082d0b4e2eac1ba07b60af42b882b20abc231813e8746936426c04d6870c87b71d923aac8c6814400102bf49ab8626231e020891a9241269a0b7073604c8⟩,
⟨1402,0xdebe9b81fa0db04881b0092020,50,0x5728ff11096292c4eb0ff00b8236d03ba877a0e16154c746924126e21940133829c0c98051053e86541b3a13e88eb865626c84d809ad0155105a48d43820c5723181edc7648eab00102bf49ab8626231e02088f80564269a39b026402dc⟩,
⟨1402,0x6f5f4dc0fd06d82440d8049,39,0x28cc5d104e20b7415e88eb8e411c3229f455a865422e645986ce84fa0cac4d909b0135a02aa20b491a870418ae47c02b2118c0f6e3b24755800815fa4d5c3130082231e1320736134d⟩,
⟨1447,0x6bdc1f20f1074036c122060,4,0x13ec28cc70c8e6c⟩,
⟨1402,0x1bd7d37036c122049,63,0x40746da903c1ff44cd49a09340267c2b948c9084b1502154c2bd11d723d213883a705a71b3a0fdc27d0e891d1a49049b8865614fa2ad432a117322cc4d909b0135a26ca2940133829c0c9805103280155105a48d4313070418ae47c02b2118c0104463c3db8ec91d56002057e9357269a132073602dc⟩,
⟨1402,0xdebe9b81b6049,46,0x8168e6315d04074519895e0aa60f8405f02570b360dd02bd0ab51568195053e8155053845988b9936426c04d6870c8626231a00209031235248220b43820c5715fa4d5c8f80564231802088c787b71d923aac9a682dc⟩,
⟨1473,0xd91e9b82000e8070836c1a0060,25,0x105d0dee45105140a231cc63a247468e8a26e2390470c870418ae2bf49ab91f0231802088c787b71d923aac9a68e6c⟩,
⟨356,0x1bd7d37036c120060,62,0x78b0def2282322c5f4002f11461de881d11b926ca032c13280cc146427582e089bb1d1a4d909b0135a1c8238642bd0a7d0be80aa80a20ae812bc2a844ad05532482095c14c0374231a1c103db92060b363b247558164001019304168c5715fa4d5c8f8118c0c4c463c04112350ac84d3416e0e6c⟩,
⟨356,0xdebe9b81b6090,36,0xd401a1c12b02ab0ef40fc00b202570530166c1ba0e8d231a05100041206246a490438207b71d923aac326082d18ae2bf49ab91f00ac84630313118f01040b709a68e6c⟩,
⟨598,0x7f83f41f20f607883a01b60b0,18,0x8a88e8c23323fe899f9344266c4cd0999906e23183a347450e411c3247a48eb8e6c⟩,
⟨598,0xdebe9b81b6061,41,0xdb41fe040748d7903d238e0958572884b1b3a47288eb855315421e202710a3709f43a3470c924126e21c103db8ec91d5619304168c5715fa4d5c8f80564231818988c7808202c84d342640e6c⟩,
⟨1589,0x1bd7d37036c1a20b6,25,0x2c41b5436cc3ba901d1d1a4d68313070418ae2bf49ab91f00ac84630041118f0f6e3b24755816404ac0b709a68e6c⟩,
⟨1697,0x4cc0db06882440c0048,10,0x9b288a3146436a86d98e8d26b4463c9a68e6c⟩,
⟨1803,0x37afb23d3767441c00d1048818008203a01b80c0052005,14,0xa809030cce2a846d30da9058828c84eb136426c04d6832602dc⟩,
⟨1589,0x1bd7d3704001b60d1,30,0x1b28e630e161de835086351d123a2870c8626001020b43820c5715fa4d5c8f80564231802088c787b71d923aac2bd03f702c809589a68e6c⟩,
⟨1697,0xd91899c280100074036c19208702080e0060020,25,0x7e40a8e426c81e87ca0a882b746f7133f266840dc5f4101d0ef43a247468e8a26e2315c041118c1c9c38648f80e6c⟩,
⟨1803,0x36462660e404001d00db0680324122087,16,0x1908448c8d7913919162f7c66f918c1d1a39045b78e4e1c3247c09a68e6c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1697,0x1bd7d3703a01b6020,42,0x37b903723d22264830133725e84bc038586a11c9c228c9b28a320b824d689b88e411c321c103db8ec91d5619304168626231e15e80b202560c6a2ba02a98c5701042bf49ab91f00ac84630920934d⟩,
⟨1697,0xdebe9b81b6020,41,0xe872288398c519054e26ca056445191ca223029f4350863515d0154c7448e8a26b43864004124126e21c103db8ec91d5619304168c5715fa4d5c8f80564231818988c780820af40958736134d⟩,
⟨1473,0x37afac9d3704001b60d8,40,0xee2b743ba8e87239c0d9450485c1155e28c855f0e891d14386400413710e081edc7648eab0c9820b462b8afd26ae47c02b2118c0c4c463c04103f702c809582dd06a10c6a0b70736134d⟩,
⟨1473,0x1bd7d3704001b60d8,25,0x70b203a309460c8b392230228c9b285c123184d688c78e4123e015902bd0b6f02c82bf49ab8e190b741a8431a934d⟩,
⟨1589,0xf906d83640c0048,9,0x13651464228c7318e4e26b4463c70c934d⟩,
⟨1870,0xdebeb274dc0db,29,0x66706aa468837a8a32157c0510004062626e21c1062b8afd26ae4630041118f0f6e3b2475583f702c8170431a82560af447c02b2134d⟩,
⟨1974,0xdd584041f20e106d83601920c00500180082030,7,0x1b203a111a6234a463c70c934d⟩,
⟨356,0xdebe9b81b6036,35,0x448c8680cdc22722da497a8c15183235986d507750ef445987468b6f02c82bf49ab8e190b741a8431a82562230228c9b2874e0af44d688c7918c23e015909a68e6c⟩,
⟨356,0x6f5f4dc0db,47,0x1a1c17b05dd149016ec2e000620cce2a8410986c902c827583db08a326ca1d382e086350b741a8412b057a0c981c104168c5723e04dc42b2123523184d909b0135a0f6e3b24755814400102bf49ab8626231e020816e134d⟩,
⟨598,0x1a6e06d8280082021,31,0x4c607170a091b5028c42cd84e21d563b249ab8e4e1c3247bc88d88a326ca4da89b888db01044de40b2136c23204d909b0135a231e39b0264134d⟩,
⟨1380,0x69b8250101070836c140037,41,0xb69183246e480e85bf198446888b3118c1d123a3474507b71d923aac0a200080c4c2dd057e93571c9c38648f7911b11464d949b5137111b602089bc816426d846409b2136026b4463c9a68e6c⟩,
⟨1402,0x1a6e10885f82500db05b828010007f03080f806e030,43,0x24941ba07d301882b10522905e14c24ce09810b6916da38ac60c9166231818988c68008157a39045ba0afd26ae393870c91ef2236228c9b2936a26e2236c041137902c84db08c8136426c04d688c7934d⟩,
⟨1471,0x1a6e0cc83f81b60b6,35,0x406082f11b9266e4cbc5b48b6d25604ab08b31173231839045ba0afd26ae393870c91ef2236228c9b2936a26e2236c041137902c84db08c8136426c04d688c7934d⟩,
⟨1380,0xd3704041b60a002080dc06000c,54,0x5d08d9d06e801e42140be50b7e15e83c08ae423b039a8518856424624a3c91f123d2476154c12b04fa26de46340040afd26ae2af47208e4e1c3247bc88d88a326ca4da89b888db26f205909b6119026c84d809ad0ae80c9618988c7808210b64d3473604c8⟩,
⟨1402,0x69b81fc0e506d82000c204101b80c004001f,33,0xa690a6216ec3c5853c148a46e4530814400102bf49ab8abd26f24d909b0135a0c9618988c78082247c48c491e855310b61e04572136f26d846400b2134d⟩,
⟨1473,0x34dc0fe06d82d814209504882000fa06102080dc06000c,59,0x23f497d0f9025e22c346590903191620e48da0a550af4133059202e31bb237bc214118c09f43a247468e851c824dd49b40b7415fa4d5c72711ef2236486c944923c0aa616e842d8da911464d949b5137111b602087350a3e26f2059070c936426c04d688c7936c23201320736134d⟩,
⟨1589,0x1b7c13307382f80f1072036c1a00c604701f40c2041,15,0x34d88a09139120c20e48da0a551d1a3a28742936c23204dd49a68e6c⟩,
⟨1471,0x1a6e07f036c16c0a104882000fa06102080dc06000c,49,0x10181cb046e431a9337265e4bfc97a12f019642fec5c70cb40b8236a48b993681c822dd057e93571c9c47bc88d88a326ca4da89b888db01044a2491e05530b74216c7350a3e26f2059070c936426c04d688c7936c232040742df934d⟩,
⟨1471,0xd3703f81b60b605082000fa06102080dc06000c,23,0xfac110829806e816fc80e8626231e02088c69357240648f82a985ba10b62b909b7936c232005909a682dc⟩,
⟨1473,0x1a6e09404401fc0e006d82dc14209002080dc06000c,37,0xb0a068414f0962021a05540a606a783741d563b248c6814400102dd0451936526d44dc446d937902c84d909b0135a0c9618988c7808210b616e85fa8afd26ae386416e134d⟩,
⟨747,0xd376744250072038012008203e01d00dc0600290120080018008,10,0x1758a5a0d0e17bc12f825d04d0192c42d934d⟩,
⟨1095,0xd3704041b606102080dc06000c,78,0xfb034225ea0c7465904471916315007691b414aa15e829c84cc05c6019c17585c117ea16fc3e5078115b82b908eb91d81cd428dc51f136f0f6e3b24755800b0288002055e937526d02dd057e93571c9c38648f7911b11464d949b5137111b64de40b2136c23204d909b0135a0c9618988c78082244248ec90d923c246248f4901923e0aa616e82b20ae810b61320736134d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1095,0x69b82020db02080dc06000c,30,0x54f019d234428c42239231247a154c2dd05641c3202080040afd26ae4dc48f7936c23204dd49b4137902c84d909b0135a231e2ba042d934d⟩,
⟨598,0xd37036c082021,2,0x12b05ba⟩,
⟨1095,0x34dc10106d810406e030,72,0x19302d8c5c50d9d21ea0dd04818086107246e434386ae0bde14f056e025f04ba09a08eb91d8146e48c49448e6a146248f491e02550aa60958031031a088e216c8c6135926de1eb427d07b71d923aac8c6814400102af45ba0afd26ae3938451936526d44dc446d936426c04d6870c91ef26f205909b6119015d0192c313118f01044d3473604c8⟩,
⟨1340,0xd3704041b6040,23,0x28dc0eb07e5105a46309b9136e1c32002057e935723de4db08c808db26f205909b2136026b4463c041134d⟩,
⟨237,0x34dc10106d81f40ca036,47,0x32d02140b6901da29848b3118c001039045ba0e4e23de446c451936526d44dc446d937902c84db08c8136426c04d683260626010448f05fa8775231e2bf49ab8e190e5e48ec2a9825615d0216c3db8ec91d561f2829e134d⟩,
⟨237,0x1a6e080836c0c2030,63,0x29a42dd85310bda2660299053912d4133020402e300ce01881338a4501da2b7057211d723b039a851f09bb26de38640a2000815fa4d5c9b891ef26d8464055e937902c84d909b0135a0c9818988c78082247c4a3c90d923c246248f4397923b0aa60958574085b0f6e3b2475584470a781320736134d⟩,
⟨237,0xd3704041b6030,37,0xa9e033a1d088d10a3101da111c0040afd26ae4dd49b40e4e11464d949b5137111b64d909b0008226b4463c70c91ef26f205909b61190246248f42a9825615d0216c29e134d⟩,
⟨237,0x69b82020db,9,0x6ff01da14f08c780820f6e3b24755934d⟩,
⟨1095,0xd3703841b6036,25,0x10fc20543a3472708a326ca4da89b888db26c84d80041135a1c3247bc9bc816426d84640076877a0eea463c9a68e6c⟩,
⟨1095,0xd37036c180036,52,0x21ba46ac66e0bdc120436a46ce0d4f1cd4111c99612f3266c4b1c44c90411bde30645f4077522e63aac76484fa1c9c446c59c80ed16e8228c9b2936a26e2236c9b2136001044d688c78e4123de4de40b2136c2320386457e935723184d3473604c8⟩,
⟨1340,0x34dc0e006d83401800b7,49,0x10dd1fee33708d5932c25e62f7099b0d9d1132353c6f78c1917d045cc7558ec909f4446c59c8e6a258e2d5c7208b7423182bf49ab8e4e1c3247bc9b6119011464d949b5137111b64de40b2136426c002089ad118f01da4d3473604c8⟩,
⟨1363,0x69b84cc0f1072836c1a00b0,36,0x22723f4c89193361908416c27d0e8d22362d5c7208b7423182bf49ab8e4e1c3247bc9b6119011464d949b5137111b64de40b2136426c002089ad118f01da4d3473604c8⟩,
⟨1095,0x34dc0e006d8340142041,60,0x19300c685c705bf15b832d042591e91bde2b905ee0b542368154c6ce8d4f22e613e89b7936816721bfc3db8ec91d56111c5188e6a16ac4b1c5ab8e4116e8463057e93571c9c38648f7936c2320228c9b2936a26e2236c9bc816426c84d80041135a231e03b480e853c10b64d3473604c8⟩,
⟨1095,0x1a6e070036c1a0041,31,0x337c5fd8c251972111c727111b167203b45ba08a326ca4da89b888db26c84d80041135a231e39048f7937902c84db08c80e1915fa4d5c8c6134d⟩,
⟨1095,0xd3703801b6041,51,0x10a05f40079203a48088918087017244e4481837421ee43d46d484471cd428c48c60e8d1c3246340040afd26ae47bc55e911b11464d949b5137111b64de40b2136c23204d909b0135a01da193031306ff231e1edc7648eab010409589a68e6c⟩,
⟨1340,0x1baad4de5d81c20d106482400820300148080022005,13,0xd024622a7890110fb00904da89b8937526d04d9014c02dc⟩,
⟨598,0x69b81b6041,57,0x26714c61bd8645905d1450337881691440a780a601bb8d680f4c28f822382560dfe193042d918c1d123a3474507b71d923aac8c68144001018987208b7415fa4d5c7270e1923de446c451936526d44dc446d808226f205909b6119026c84d809ad118f01da4d3416e0e6c⟩,
⟨1095,0x1a6e094036c1a00b6,61,0x42100200894043086b24021a1c52a82570556192c2a983f004f21dd480e8e8d028800209ba93680fca47bc8c603ee075e1edc7648eab05300dd05d60afd11464d949b5137111b646349ab86260104400c7350e4426f2059070c936426c04d689b61190105a09588c784fa05b84d3473604c8⟩,
⟨1363,0xd37036c1a00b7,51,0x2d6c7d78fb325e64ba47cc933626684ccc4128fdc113237ac6f78be822cc446c8018e6a1c8820b412b04fa25ce2d5c7208b7423182bf49ab8e4e1c3247bc9b6119011464d949b5137111b64de40b2136426c002089ad118f01da4d3473604c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1095,0x69b81b60d0,43,0x481012b923307e0111c80e85531d1a1f948f7936c232046301f703af0f6e3b24755829806e82eb0416825615fa3864451936526d44dc446d937902c84d909b0135a231a4d5c313118f01044d3416e0e6c⟩,
⟨237,0x34dc0db,57,0x42800f22fa0325901d0ef4448c04392022272240c12b90f721ea25782238298075e39a81f703741c882eb0416825601da446c451936526d4236c55e91ef26e24de40b2000815fa463431307b726ae46307558ec91d1a4db08c8136426c04d688c78e1901044d3416e0e6c⟩,
⟨356,0x1e20db068832402200d,14,0x4008715fa24108d090f51ca438648f8136a26ca4d88076934d⟩,
⟨598,0x6d832006e030008803c01a008,26,0x19784cc004e021404780f400102bf43dc82d5058a463c041097b22cc45cc9bc937126d44d949b100ed099039b09a682dc⟩,
⟨356,0xdb068832402200d,12,0x146e2a8451981641ca438649b5116f26ca4d880769173⟩,
⟨515,0x6d83441200710180080022008,42,0x8928904005e021c046800004060a184330a30042e234c51b89bb1d563b24746936026b4463c70c897b22cc45cc92708a40ef409580b20226044248189bc937126d44d949b100ed12bc0b709a68e6c⟩,
⟨515,0x36c1a20900180080022008,28,0x2272449848309040ab646348d0914d1542080c3bd02561148059011302211d1a47c0903137926e24da89b2936201da25789a68e6c⟩,
⟨356,0x1b60d104800c0040011,39,0x24d087b83301542133051b80ad05ba28cc415861300100590729135c15fa2290312862405420a60101918f1c3202088b79173240c4de49b8936a26ca4d88076895e099039b09a682dc⟩,
⟨515,0x36c120010,16,0x6b618908c683741c3202088b79173246a4de49b8936a26ca4d88076934d⟩,
⟨535,0xcdd836c060011,23,0x9dc326066b10563944722029826b8468431213561c3202088f8123526f24dc49b5136526c403b49a682dc⟩,
⟨356,0x6d8344120030,41,0x1139224a241848200340ef4051014c82c10c1228c03f28c5800100e8c2cd8afd042e05908c60eab1d92463c7468e1901042ae84bd916622e647c09bc937126d44d949b100ed04064d3416e0e6c⟩,
⟨599,0xcdd036c062011,14,0x3048c58075a0f1c57e87b9231e02088f8136a26ca4d88076934d⟩,
⟨356,0x36c1a2090,17,0x82b1c880ec09ae11a10c484d5812b81640406386404111f026d44d949b100ed⟩,
⟨859,0x66ec1b6010,13,0x35b0c483864041116f22e648d49bc937126d44d949b100ed⟩,
⟨931,0x6d83440e0029,18,0x16605a71b522a2455089bb23182ae88b7917323e04da89b2936201da25780b202dc⟩,
⟨853,0x6d834416e029,21,0x3551460199051b83a3028838648f8137926e24da89b2936201da1ee40040afd06b60fdc0b2134d⟩,
⟨869,0xdb05b82440c0041,22,0x3d208a406ca398c7288a30231e3a247450e19010447c09b5136526c403b43dc8afd06b60fdc9a68e6c⟩,
⟨853,0x36c1a20b7,42,0x29a04cc0aec04dc48988c5126824104520db11b5e36a455084e2146e28f81b2860906aa26ec8c78e19244049c89bc937112bc002062c0afd06b60fdc0b211f026d402089b2936201da1320736134d⟩,
⟨356,0x1b60d1,18,0x51b8a33154236cc6da101d06aa05907468e1926d445bc9b2936201da45cc9a68e6c⟩,
⟨853,0x10006d8320160061,37,0x989037629584820ff01fcc073046288a413763a24746937626c625ec8b3117326f24dc40b20a3e15422a2451b8e19157446300040afd147e47c09b5136526c403b49a68e6c⟩,
⟨869,0xdb05b02440c2028,39,0x3fe082e132d266e4bd03858e4e06aa1580271061b0c0418248c784fa01043904920937926e205905448aba23182bf451f8a3d154228dc70c91f026d44d949b100ed203a1320736134d⟩,
⟨931,0x4cc10006d8324122061,29,0xff820b84cb499b8d9c25e82d5c38584fa1c8205905508a89146e2ae88c60b6f15fa28fc7270e1923e04da89b2936201da4d3473604c8⟩,
⟨1006,0x2020db05b0184082029,27,0x18d834207880a7c1580271064c231e49049bc9371231c28fc51e8ae823ae2a8451b8e1923e04da89b2936201da1320736134d⟩,
⟨1095,0x3920ee06d83241600ad04882000fe061,34,0x484090409bc3ebc49e0ff512483a140b20a3e0b742e845448aba23182a8451b8afd147e39047270e1923e04da89b2936201da4bfc978132d25e813209a68e6c⟩,
⟨1363,0x9981b60cc04001fc0c2020,14,0x26f0908127824d889189041d1a4d949b100ed147c13209a68e6c⟩,
⟨1095,0x1c9080836c19a0c905802b4122061,44,0x20bc37bc8dc0cb421a02e386828c9823a2111c99b92fa25504ac497a12f125e04bd47448e851c8205905448aba23182dbc57e8a3f1c9c2ba057291d8154228dc70c91f026e24da89b2936201da343c9a68e6c⟩,
⟨1380,0x1b608003e816406202d,13,0x7bf0d3a1a6c4bd916622e64a389bc937126d44d949b100ed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨931,0xdb06482d8122061,63,0x1a9c52b07bf12021a880bf85640d2e4be822392f116bc154c2dd0ba126b81e8441583ee13002b7457291d723b02ba01d18e4e231e13e87448e8526ec4d8c4bd916622e63904947137926e205905448aba23181ee451e8aa1146e002080e8b6f15fa28fc8f8136a26ca4d880768e1906ca4d3473604c8⟩,
⟨869,0x6d82d8122061,12,0x116a0b3045203a306ca26ec74680ed203a4d3416e0e6c⟩,
⟨598,0x6d832016c061,32,0x4ac180814c82ec059822904dd918f01044634048825700102bf41f80e8d203a16b451f91f0240c4de49b8936a26ca4d88076820306ca0b709a68e6c⟩,
⟨598,0x6d82d80c2028,44,0xd4017e029600b21cf813303c400ad0f3618248c780821c8248189bc937115122ae88c6118e147a2a8451b800815fa16b412b8a3f07e0080c1b28e8d203a393812b0e1923e04da89b2936201da39b0264134d⟩,
⟨598,0x36c16c061,37,0x330126c133048300ad0172031812b009107e0095c2d6820306ca40748c784fa1d1a48189bc93710f7228f45508a371c32002057e8a3f23e04da89b2936201da1320736134d⟩,
⟨869,0x1b606102800c0052020,54,0x171808c099814e056e8ae50ae4475c8ec0ae813560dd005c0eab09f43a247469206244049c89bc9371147c463407a000812f645988b989041670393812b0a89157446305ba0aa1146e386416609bb15fa28fc8f8136a26ca05909b100ed099039b09a682dc⟩,
⟨931,0x6d83240c2021,26,0x3d08ba109c416b42dd118f09f439045508a89146e2ae88c607b915fa28fc7270e1923e04da89b2936201da1320736134d⟩,
⟨869,0x6d81840a0029,55,0xb8c04604cc0a702b74572857223ae476057409ab06e8095c1b283a312082ce05ba0e4e059826ec75584fa1d123a34910127226f24dc40b20a3e15422a2451b8e19157446308c680f400102bf451f91f026d425ec9b2936201da45988b98256099039b016e134d⟩,
⟨1006,0x1b60d804881840a2020,51,0x4bfc9780d3719122f7c5c6893426a024202a98904167022900da0add15ca475c8ec0ae8135645984dd8eab09f43a247468e8a1d0a4de49b88164147c2a845448a3715744630004025616de2bf451f91f026d44d949b100ed1c324d3473604c8⟩,
⟨1095,0xdb06c82c00c2029,15,0xd5432e0e4e22e63864909937926e228fc8f8136a26ca4d88076934d⟩,
⟨1095,0x6d8184062029,37,0x1cc074616888eb83ee1356111c1ba02570e5845984dd918c1d5613e87448e8d26f24dc451f0aa1146e38648c6800815fa28fc8f8136a26ca4d88076825606ca4d3473604c8⟩,
⟨931,0x6d8184052021,7,0xa7012e08a4074626ec07682dc⟩,
⟨1095,0x6d83200c2029,11,0x1de845a82c511483a340768365088e4d3416e0e6c⟩,
⟨869,0x36c0c2029,26,0x1f2820312080fb859c0b741c9c111c1d1836502c82a845448a371c322ae88c60afd147e47c09b5136526c403b412b134d⟩,
⟨931,0x6d83240c2051,31,0x80c1f283ee09c418241b28a3d231e02084820b3804ac2a2455d118c16e82a8451b8e4e1c322bf451f91f026d44d940b2136201da4d3473604c8⟩,
⟨1006,0x6d83240c2011,55,0x4c000f98d371912314849a09360d5e0d0805800b20122095c7450e85240c46380058bf50c4a1388266013712082ce012b0a89157446305ba0e4e02c848809bc937100102bf43048365147a2a8451b8e19231e020851f91f026d44d949b100ed074639b0264134d⟩,
⟨598,0x36c192061,54,0x29c0ae50ae4476057409ab06e80fb81d184cc026e241059c0b741c9c26ec75584fa1d123a344bd916622e64880939137926e2059051f0a89157446308c6800815fa0958271060906ca28f45508a371c32463c0410a3f23e04da89b2936201da1320736134d⟩,
⟨460,0x1b6061,47,0x2c8013852105320f7c0c402030c361cb01aa91d7039823140d088a404ac0d9407a000815fa1ee45508a3f146e28f84dd8eab1d92463c27d0e19010425ec8b3117323e048189bc937126d44d949b100ed05b84d3473604c8⟩,
⟨598,0x1fa0db,17,0x11441d0e46947448e8a02c8398c51801cc1c3247c09b5136526c403b49a68e6c⟩,
⟨853,0xdb02800c0022005,47,0x23c418d0904219a088405e105b0b744be899a92ea1c5e4c5c98c114423442a24550875a22cc46307448e8a1d0a2ae8720920626f2059073191f015ba09589b8936a26ca4d8814c88a41ca228c00e60e1901da4d3416e0e6c⟩,
⟨599,0x6d8140022005,18,0x33580e70c48095c1aa8082246a4de49b8936a26ca4d887220e511460073070c80ed⟩,
⟨130,0x36c0a0011,15,0xec810b862426a22bf4582000804ae02087220a30039803b470c934d⟩,
⟨130,0x1b6050,46,0x84f11a60dc83f0c4680e7a1f142a8468d0d9c0e5840749a20b7b1aca359898b131b14122bf41bb835b0406020827d0e8d1d142ae89b88e4102c8398c8f8136a26ca4d884520e511460073070c80ed04ac39b09a684c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨535,0x1b6091,28,0x154222e46ce101d1aca359898d8a091ad013e87468e4102c8398c8f8136a26ca4d884520e511460073070c80ed01044d3473604c8⟩,
⟨130,0xdb,30,0x80e902d234424185448aa1126c0f801ee83de0406085c04108a41cc6394451801cc02c847c09b5136515744d880768e191d1a46309a68e6c⟩,
⟨237,0x36461e107883841b0099,9,0x11ca20cc41608d10e4123e04cd498c0082⟩,
⟨356,0x3c20f907883841b00b8,10,0x82d11c2237641648d11316262e4cd498c0082⟩,
⟨460,0x36421e107c03a41cc0e40708360170099,16,0x1e5a2dd070d8cc11c6842148f691b425622c0c98d931d263039b0041134d⟩,
⟨515,0xf083c41d20e70708360170099,25,0xdfd1d8e45547368b721bc838805948db71c3a076087591c31efa44388e31316256e0020581931b1c8805900410e6c⟩,
⟨460,0xf083c41d20e106c02e0132090,52,0x10a00581ba1364135a4d48451936009fc26f49a986280c4c19fc6fe814a13423b1c29d11551cda2de05b90de4085038805948db71c3a01c80ec110c1ef646f80e602031ab84c5895892b700102c0c98d8e4426c44d949b500ed02c802089a68e6c⟩,
⟨330,0xd9107841f00f207403841b00d005c0280132090,46,0x42801606e84d904d6935211464d8027f09bd26a618a0313067f1bfa05284d08b781d8e2fd029d1155165239b46f2042800e407607100c2a1b7838b898b131825624adc0040b03263639109b1136526d402089a68e6c⟩,
⟨515,0x4a00ce04101800a4022005,5,0x2670c980a600a202dc⟩,
⟨535,0x3c210007883941c20d806802e0132090,58,0x43007b0d20228c2a38cdf0f3a40743a90b73186c30cc31302030f942b7484987141d0039ec73f0e7d149c20b49ad03771c3a38d02dd014a237c298496e12b725e44c6099f931700102c0c98d8e4426ae4d889b2936a01da481891a924126f247bc0b20d5c03984d347360082⟩,
⟨598,0xd7a6b1c4620e80738360152099,10,0x4c80bf6134032f06660c5116e62c0c968934d⟩,
⟨599,0x6c8b6421e107c03a01c80e106c0340142099,33,0xcdf19162dd00c5825626c846d09b00714135a47b4416935a1c3a26d871a12b725e44c600040b03263639109ab936226ca4da891a937923de4d340410e6c⟩,
⟨330,0x6c883c20f807403841b00d005c0280132090,38,0x13201440ef620c438286280ea222949b007bb16ec4d908f68b2923be47980ec0072029430a8717131825b80020581931b1c884d949b5137623e648d49bc91ef1ab84d347360082⟩,
⟨460,0xf083c41c20d806802e0132090,39,0x1d4c313079d0a8a080c2aa8ae8149c085c53087141cfc20b412b83771c3a38d02dd014a0398490491a937923de05906ae12b700102c0c98d8e4426ae4d889b2936a01da4d347360082⟩,
⟨535,0x34dc12807c038416c0a805082640c8005,10,0x648a4e0c4c117c1bb8e34098c39109ab934d⟩,
⟨853,0xd4e67441f00c806002a0120005,10,0x320818b0c4c20b49b1123526f247bc6ae134d⟩,
⟨859,0x1b22d90e7403c20f807283841b00c805b026412807002880c0052011,26,0x45283dd26c824148f70dd626ea455453283b801924c5898b800816064c6c722136226ca4da891a937923de46e48df0082⟩,
⟨535,0x1e107883a01ca0e106c0264120051,59,0x450c8a2907c226827ec48305550742240c4998936105c0f741ef135b11464d80313862806b60f641ba1352269c4d4c1aa81d81c5c085c5308a3e26304ce498b132c26320020581931b1c882aac9b1136526d403b43cf0dea1c74407471e923526f247bc72081cc12bc3570041134d⟩,
⟨859,0x1babd6467403c20f807883a01c80e106403001740a802880e0050011,34,0x2fe00d71f502a047ea11270aaa0e844818933236020b81ee83de26c84d6c45193600c4e18a04af131626584c640040b0326364de49ae03d9269c4d889b2934d⟩,
⟨869,0x37afb4ed90ea701c80c805b01a407403801800a4022005,10,0x15587790d10228c061865a14aa48d40a202dc⟩,
⟨535,0xf083c41d00e106c0264120051,47,0x2ab455a026407c222949b211ee26ea0d94134014406b60f641ba13520f764d389a9835503b001c87170257042e4c600040b03263639109b1136526d403b43cf0e3a203a38f49bb11f3246a4de48f78e41039825786ae134d⟩,
⟨199,0x3757b22ce803c41d20e106c02d81500a004c8240070005,39,0x1f2856e854713f614b848184fe0ab6010845180720742444c417136426b64d8030186270c50031c1ec837426a442149a713531ab828f8722136226ca4da8903123524824de453e934d⟩,
⟨599,0x1a9cce883e01e20e906002a0120005,2,0x1aa9112⟩,
⟨199,0x7841e20e106c0264120051,19,0x31c71a0257042e47bc71e8e3a1c821e780e6136526d403b44af0d5c00102c0c98d8e44⟩,
⟨237,0xf084a01f00e106c03241500a004c81c40a2011,28,0x219e240c8aa936023ba336431403f317f6035880e8cb9183c30605ba095e262c4ac4979131800102c0c98d936a23e00f98041134d⟩,
⟨214,0x3c20f807083601500a004c82400a2011,25,0xd61c7a18a00a508a31e5c03b41f0095e263a4c600040b0326362a70063936526d447c091a937923de35709a68082⟩,
⟨214,0x1e107c03841b00a80500264120051,44,0x120605406ea8de40eea455460f0c180cdc19308f31360031618988f6882d26b44d4c3dd135206e803587181316262e4ac40040b0326361c8054e00c71c8848d49bc91ef1ab84d5c9b1136526d447c0041134d⟩,
⟨214,0xf083e01c20d80540264120051,21,0x1375033a47b44168e3401ac4d5c9b1123526ca4de49b50a9c23de47c06ae000816064c6c72200c7⟩,
⟨237,0xd90ea733a21e109403e41b00c005b82a013207102400dc060011,25,0x1155205e293032e8de41bde034410182ad1b80189841688a326c44c5899a931800102c0c98d936426c04d6804102dc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨237,0x3c212807083601500a104c82400e2051,43,0x3e6882c854e0aae1dec3f2937123c24da89b280ed203a1de81f983e006cc1c806ae0a3e262c2c0c99a931826444cfc98b8e44018e390406b05ba1c6838987110fa91cfa3a0070e92b7263602089a68e6c⟩,
⟨237,0x1e109403841b00a80508264120051,35,0x416453e8557019e19301bb8626105a4d5c9b113650e544da85500aa101da357098b1317266a4c600040b031c88031c72080d60b7438d070e92b7263602089a68e6c⟩,
⟨237,0xf083841b00a80508264120051,29,0x1116187624cc45183e807c04d941b3136a1dca2a789b89379246a03b49b2136026b438887130e3426322c0c98d92f22630031c06b134d⟩,
⟨330,0x1baace887841c20d80540264120051,33,0x3661d8e0f806fe88a30d022de05b90b7422b62cdc9b213600c4c4d6898b0c2225622c0c71000ed2636390406b0aa0018e35709b1136526d44dc49a68082⟩,
⟨330,0xf084a41c20d80540264120051,38,0x2103a10c9820c431408a307c00dd05ba02a80a0e4d48660935302944d94390136a15404dc491e920426f248c491992351ab84ac40040b031c88031c71000ed2636390406b134d⟩,
⟨395,0x35399d00f083841b00a804c82400e2051,34,0x12a0a7d0742033c6119364106218a044d08a511460f801ba0b7616e80aa09a90cc1210a4d4c98b12b100102c0c98d8e4101ac03b40a507201c8839b09a68082⟩,
⟨395,0x1a9c0f083841b00a804c82400e2051,27,0x3441b30e2e1800228c9b2016726c01898416935a03164d884af0d5c26304ac40040b031c883880076931b1c8203580a5134d⟩,
⟨535,0xd64e7442500f907082a014009904381c40a2011,10,0x6786640c4c1f9444803e0147c00208f0934d⟩,
⟨535,0x19d10f083841b00a804c82400e2051,44,0xa1621482668ae50c041824312117a206419f86fe8ec70a740d981ba0217262c3880720814a0e4039105fb115c18444ac45bc0b3623c24c6006b00ed16064c6c920937926e24da89b2818b099039b09a68082⟩,
⟨395,0xf083841b00a804c82400e2051,43,0x3ee07e4117a206424b449a0dfd1a560fa076383741cda4d488429353042e2de05b70bf6166c45708f093650316257898c12c3256e4b8497f93161c8830889588b031c4003b498d8e4101ac0208736134d⟩,
⟨535,0x6b203c20f907083601ae0c806302e814009904b02380a2011,27,0x24b81ef0fc811464d807dc061f22f440c833e8dfd1a563b1c4af12c325c24bfc98b0e4426ca39b495b8e20263639040410e6c⟩,
⟨535,0xce807841c20d80540264120051,34,0x82f0f2c23b847188df1155042e0dd05bc0b7216dc2dd09a90cc1210a4d4c98b131d266a4c607208e30184403b406b12b116064c6c9b50aa10316031c041134d⟩,
⟨214,0x7841c20d80540264120051,28,0x11462dd01638b37153a4d9032093600c4c20b49ad021726c44d949b50aa10316052807680d625622c0c98d8e44018e0b70041134d⟩,
⟨237,0xf083c01b00c00548280132090,9,0xd571c36303098c0b0325ac4c6c7360082⟩,
⟨330,0x1b21d4e07841f20f007083601900b60548284132051,26,0x82c06f515262a801e48377117220b49ab88a326c4391071d07b81d00387495b931b26c84d809ad0e34203a02089a68e6c⟩,
⟨330,0x6c843c20f907803841b00b00548284132051,15,0x3e145a391e126d44d940a50c6c12bc4b4471d0b7318562c0c98d8082⟩,
⟨214,0x3c20e106c0264120051,23,0xfcc1b30a9c029440746158e801aae38887130e1d01da03580638e441ab82c0c95b92d626364d347360082⟩,
⟨330,0x3400c005d8284130090,6,0x6a604f81d8039b0264134d⟩,
⟨395,0xda76c8444a0d806803241600a9,2,0x7a08f6d⟩,
⟨535,0x7841f00f007083601800b00548284120051,39,0x12c40e2024a09540d904168374069a0dec1f0029f1146062c9aa135726c4484c9b2937526f24da88f70a9c23de47c04af0d5c26300020581931b0b744d909b00e1201ac4d3404102dc⟩,
⟨596,0x6ea7645a6ece8e5dc3c20f907803841b00c005482600b40490180080032008,21,0x551234a2ba0128105809623e0c0e211df262c0020581931b26c84d807090f59095420b4041134d⟩,
⟨599,0x1a6e0f083e41e00e106c03001520a104801c40a2049,31,0x3e1483290590aae4dc412a0711095420b41ba034d06f60d901f00d5d262c4c5c99a93180b744d909b00e121eb20a7c9aa135701ac02089a682dc⟩,
⟨859,0x1b21d6387841f20f007083601800ba05802a4142070,30,0x7588e761a6a40e87c50f751df83c3454b8b6e234c311c6348b4020b0477c5498aa1262c4c5c98d0b0325c24b4498d933526303d647360082⟩,
⟨859,0x7841e00e106c03001600a905082400a2049,40,0x238a46c44918f7518d22d0077201ba1f103dc49b5137626ca24d09b18aba26c422b412b895e262e4b4497f9316266a4c600040b031eb20d6c10b814a258e4c6c9b213601c2403586ae0082⟩,
⟨535,0x3c20f007083601800b00548284120051,35,0x3ac473b0d3520743e287ba8efc1e1a46a45b711a61ee8311c6348b4020b022701ad8f59042e4c5898b931a16064b849689335263038480a500d6258e4c6c7360082⟩,
⟨859,0x1ac911083f01f20f70790390100071,12,0x135c45bc4d8117714ac46a49b8936a26ec2abc55f0082⟩,
⟨869,0x1babd3704041f40f9070830016c09003880c0040008,6,0x12c86f5203a48189bc934d⟩,
⟨931,0x10e83e41bc0d806b831816e096,2,0x8190dfd⟩,
⟨869,0xf083e41e00e106c03001520a104802240a2048,48,0x7e402841b2046f09ea156841689ae269e45bc1d1836524824de4550937126d44d5c9b288a411462de05b90b77055035740040b03263616e8396021715d03b9074791a626724c588d290581138384806b0f59269a13200410e6c⟩,
⟨952,0xd3687841fc0fc07c83601ac0d005482200e2048,26,0x451936519be0d6c87691b920302d487ba916a22aa4c5c58192d126364cbc98b12f21ee84cd498c0ae820b022707ac8082⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1006,0x69bc3c20e806c0340110048,7,0x22905b08b0326364bc898c0082⟩,
⟨1095,0xdd5e9b82020fa07c83841800b605081c40a2030,5,0x37b07e61bd480e934d⟩,
⟨1228,0x1e107c83a01bc0d806b82dc152088,13,0xc8e23520e8c5a88bfa262c4c5c58192d126363dd099a9318⟩,
⟨952,0x1a6d0f083e41c20d806002a41420880388144090030,26,0x6450cdf11464d949b51371088e13301dc0b0326364bc898c0ee41d1e469899c9316234a41607ac83ee113825787360082⟩,
⟨869,0x7841f20f007083601800a905082400a2048,24,0x22b632285430cdf11464d9455e136a15420ee01b2889c12bc2c0c98d92f226304d909b00e1201ac1cb010b8082⟩,
⟨869,0x3c20f007083601800a905082400a2048,26,0x49989091912240c66f8b5d16ee3db4451936526ea4da88f70a9c23e00d944af0d5c16064c6c979131826c84d8070900d6⟩,
⟨952,0x1f00f007083001420980480144092005,29,0x24a096212a80e2029f069a0d909aa1357105a4d881ba037b24264d941f0137926d42a708f791f01ab816e89b213601c244d3404102dc⟩,
⟨599,0x3c20f007083601800a905082400e2051,44,0x135c45bc27a102f14d6407452788b9036e4a505620ae51d1e2b749bc8f75234c4694574137103743e207b8936a26ec4d949b18aba26c4095c99c9316266a4c601dc036501ac0020581931b010413209a68e6c⟩,
⟨1006,0xf083e41d00de06c035c16e0a9,7,0x2de01d184cc17f44c58581931b⟩,
⟨1095,0x3757a6e08083e81f20e106002d81420980480144092030,10,0x49b090607bc1b501bd86f5203a48189bc934d⟩,
⟨535,0x1e107803841b00c00548284120051,42,0x2ab84aa105a11bc4de89ad13200fb822393571d1e4d8877211a6234a4d9482c136a15262a8055082571eb20ee01b289a00e58085c9b213601c24357099c931600102c0c98d80d60b744d340410e6c⟩,
⟨535,0xf083c01c20d80548284120051,27,0x2d745bb8f6d1206228c1f303e026c80d9c9ba936015384d948f6935a1442321c76f821712bc357051f0b0326364bc898c134d⟩,
⟨599,0x4620f107083041520a1,11,0x203073c8f4b21783d6042d92b725ce39b0041134d⟩,
⟨869,0x1b21d6387841f00f107782e81700a9,19,0x31f48dc11b016f03e286348b4018b44c6098b8b0325a24c6c7a4131626ea3e088f711f0⟩,
⟨952,0x6b235361e108003c41d00e705d02c00a2049,10,0x4548933120645047ea13161ff04cb098c895e⟩,
⟨952,0x6b235361e108003c81e20e805d02c00a2049,16,0x12663f284548f8a12063ecc89a11aa07703fe07fb895e262c4c609961319⟩,
⟨1095,0x6c8b58e118070828412005602480e0020008,12,0x96225a8125034d06c80dd02dd135726c44d949b5134d⟩,
⟨1095,0x1b22d6384601f40e105c82a414209002b0144092008,9,0x906126c0f741ef0447203a3d3c3cf134d⟩,
⟨1095,0xf083e01c20d80548284120051,69,0x250115e0d341ba037b033e0f785408a5f034424b87fa8a5516f02db81b28c691680111c7478add1dc846908d183b8053e228c0c581c81f044dd48ef91ee26a84d5c9b1121326ca4de49b511ef23e025786ae0a3e26304c5c96892ff26724cb098c800816063d200a512c7262c4d909b00e1204ae085c98d80d6269a39b016e0082⟩,
⟨535,0x7841c20d80548284120051,4,0x2c83d642238217⟩,
⟨596,0x6c8b4dd9770f083e41c20d80548260120049,31,0x2a80386137904a8484c24d0250105a12c40e2135308f826f09a90d5d1ab80020581931b02c83d649b213601c243d7814f935426ae4d3404102dc⟩,
⟨1095,0x34dc118060026012005801c0064022005,6,0x416859a01b202749ab934d⟩,
⟨1228,0x3645a6e0a0046018009804801fc0fa04901b8064022005,14,0x2af049a105a26f425c04b1088e129c9b213601c244d5c9a68082⟩,
⟨596,0x3645a6e0f083e41c20d805482400a2049,45,0x3ee227a11b023784cc203a1de89209213120c2b9456e9379126624d855003dd07bc0f801ba02541d1e46988d290581f06477c9b50d5c26724c580040b03263605907ac936426c038487af00d626ae4d347360082⟩,
⟨596,0x1a6e0f083e41c20d805482400a2049,39,0x41647c18557096c1bf0255049a04a020b44d7135308f826f03dd135206e8484c1f0137915424dc412a029f26a84d5c98b1317266a4c600b20f5926c84d807090f5e01ac02089a682dc⟩,
⟨596,0xf083e41c20d805482400a2049,44,0x135c45bc27a102f14d640745278ac4117206dc7ba929415ca3a3c56e81ba26f246988d28ae815424dc47c40f7126d44dd89b2936315744d8812a1339262c4cd498c000816064c6c0b20f59010413209a68e6c⟩,
⟨1006,0x69bc3c20e806c0340152048,3,0x3d884520082⟩,
⟨1228,0x7841f20f507903a0152088,10,0x62891a9199246fc786931716064b4498d8f59⟩,
⟨1250,0x6b274dc1e107c83a01c20d806b82a4110051,29,0x37d07e61bd480e902f09981cb05a38b0325a24c6c7af0f74266a4c6074791a626724c588d2905826e22a849b501641eb24d347360082⟩,
⟨1274,0x6b274dc1e107c83d01d00e106c035c152051,32,0xdea0df439603f318d240741ad902f1eea4c5c58192d126363d787ba133526302ba074791a626724c588d2905826e22a849b501641eb24d347360082⟩,
⟨1250,0x3593a6e0f083e41d00e106c035c152051,26,0x7df113d1f8637f478c0ee823d046fc78684fa16f02dd85b904e216064c6c992931602c83dd099a9318234c41607ac8082⟩,
⟨1006,0xd6487841f20e106c02a4120051,26,0x2ab84aa09341c64237882d135c4d3c8b784e215424dc49b5016420b03d649ab83ee113838487af00d604a825789a68082⟩,
⟨596,0x7841f20e106c02a4120051,30,0x5a910181eea322c64504cc19be2ddc451936507dc46987ba1058113809507090f5e1eb2257858192d126364cbc98b12f2266a4c6006b0082⟩,
⟨1006,0x10107c03841ac0c004c02400a2005,39,0xfc854e044a0aaa08c42ac84aa0792126814b80f0105a0dd023784e709ea26f44de09ad03ae4d909b00e12242649049bc91ef1ab84d5c9b1136526d447c0574134d05b813207360082⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1228,0x7e03e012008003f81c40b6051,20,0x12b627044e683f206e813c827984f513784a509bc91ef1ab84d5c9b1136526d447c09a684c8⟩,
⟨1006,0x1e108083a01c20d806b02a4120051,35,0xf801ba08a526a431b49a9862d26b44d809b201d7135a13305728a9c217c42fc85e03ee15d0257898c000816064c6c06b067b23e0484c9bc91ef04a835709a68082⟩,
⟨1250,0x3c210007403041520a0,10,0x7c50f331e6a3b5c7660f58262c4b9c98d934d⟩,
⟨1274,0x1a6d0f083e01d00d805481c40a2011,16,0x16ba2ddc48188a307cc0f804af0b0326364bc898c136526d447c09b21360⟩,
⟨1006,0xf083a01c20d806b02a4120051,42,0x45183b818da26e855104fa09fa0dd026c8515137826b40eb91df23dc4d909b00e1209c40fb84af136e26300020581931b01ac085c909937923de35709ab936226ca4da88f80254269a39b02640082⟩,
⟨1324,0x7841d00d806b83401920a9,7,0x322866f8b7716064c6c9791318⟩,
⟨1363,0xd9165dc2300c004c0158092008,16,0x96209404b5135308f826f09a9135426ae4d889b2936a26c84d80709134d⟩,
⟨1380,0x8c01540920410100064022005,3,0x27425504b1⟩,
⟨952,0x1babd6407841e40f107403841800a904c02401100550288124082011,24,0xf3c15545a003b81e90116c230847a0ac8166898b131725a20020581931b24264de49ab936226ca4d80709134d⟩,
⟨952,0xdd5eb203c20f207883a01c20c0054826012008802a8144092011,21,0x44709621e7823e8b40210a4d4c305082d07704c5c968800816064c6c33d921326f24d889b2934d⟩,
⟨952,0xdd5ed3b6441e107903c41d00e106002a413009004401580a2049,26,0x80e8cd107c226e827a896a07703570968931b26c84d8070903740aa60a7c9aa135726c44d949b5121326f24d3426402dc⟩,
⟨869,0xf083a01c20d806002a4120051,60,0xac825a823d05b7137420841b28ee61e9e3bf480d91b8228645046fe892316ec2dc81dc0c8c153813e889e893307bc0dd02a9829f11464dd48f7136426c0384896892ff265e4c580040b0326360358909937923de35709aa135726c44d949b511f004a826848bc852c07dc25789a682dc⟩,
⟨952,0xd3687841f00e806c03201820a904801f40e2051,27,0x31a452a8f4726a64dd4842135223dc0dd00dc936409f4228c9b012d100102c0c98d937923de35709b1136526d447c07ac134d⟩,
⟨869,0x7841d00e106c02a4120051,40,0x3203aec3af8f911df82dd85b90815188e334863510850c5a4d681dc0add153842f885e04e21eb0216c1b2852c07dc257896e12d125ce0020581931b0cf6085c909937923de09506ae134d⟩,
⟨952,0x674043a1c00cf03f01f00e907083601ae0d006783041700b0050026012008904381c409c030,31,0x6483bd0b87078c3a3c80d91d5103247046fe892316e42db851f12ff265e4ce4004121326f247bc6ae0a7d10b60dd09a91353191844f49a68e6c⟩,
⟨400,0x34d81e107083601ae0c805482400e2051,51,0x3af80c8101d0ef40f1874790bf102a3b4866983b8126622941f403e007b0257851f12c325a24ce498b000816064da88f8121326f247bc12a0d5c14fa0d947ad085b1d9618b433d82171c240358973931b20fe42141ba135226a64d689a68e6c⟩,
⟨400,0x1a6c0f083841b00d706402a4120051,10,0x8d50f7b1efa2a700c811791ab84c6012a0365⟩,
⟨952,0xd90e9b03c20f807483841820a90500144092011,20,0x120c477480e91a910263dec7be90bc126c2a701ee83de07c04c5c973931b0c5a19ec42d934d⟩,
⟨1006,0x36a1b2107883a4152048,5,0xab811143dec7be8aab⟩,
⟨1274,0x1e107c03981c80d80388144090011,8,0x7e640748ee88a023524c6098b934d⟩,
⟨400,0xd3607841c20d806402a4120051,26,0x9b201d7114a06400040b032636484c9bc91ef135a26f48f803b806e84d489a9935a1c2403581b28254042e35709a68082⟩,
⟨400,0x69b03c20e106c02a4120051,19,0x13e87b38f6603202a701f703b806e84d489a98e1226b4357006b021726ec47cc12a0365⟩,
⟨400,0x3c20e106c02a4120051,72,0x15ca1f6885f8ae8110021fc7690a51046c08d474f81b9099a141856e812c020212c47658f5801e007107a393530aa611f04de108426a40dd01f0029f11462a707b481c81f044dd48ef91ee26c84d800c80a7d06ca4d509ab936225284938909936526f24da88f791f004a8085c6ae0a3e262c4c60973800816064c6c06b134d099039b004102dc⟩,
⟨535,0x3643ac7cbb88c42000f807883041500a004c01a00ac008,31,0x9e001f0626095625a8408900126a611f04de07ba21084d4895b92e700102c0c9ba91ee246a4de48f7935426ae4d889b2936a23e0216c9a68082⟩,
⟨374,0x19d111884001f00c105402801300900380158092011,23,0x3b5c0bb101f1024029831312e700102c0c9bc91ef1ab84d509ab936226ca4da88f8085b269a020873604c8⟩,
⟨374,0x358e23108003e01e20d806082a014009804801a00ac049,34,0x6c84b1095625a8408900108e426f4842817606e8085c95892b725ce0020581829e19ca237094d0aab24264de48f78d5c26c44d949b511f010b64d3404102dc⟩,
⟨374,0x1ac711883e01e20e106c030415009804801a00ac049,22,0x15a83af0f6e18981bd047e1d703a6c76f85ba02ec42f09bc91ef1ab84d5c9b1136526d447c016e134d⟩,
⟨535,0x69b446222507c03a41c20d80540260120049,30,0x8a09bd26a6127023483550ff605d89b11235242607209b2937923be4da879711ef23e0357051f131d00102c0c9b2136014fa2370041134d⟩,
⟨596,0x6b1c3c20f907883a41c20d80540260120049,30,0xb18626135c4d3c25b003d08d2166891a921326ae1fec9bc91aa236241c83cf11cc238446ec0b2131800102c0c98d8a7d053c4d3404102dc⟩,
⟨869,0x3d00f307803a41900a8,3,0x3cb08e311be⟩,
⟨952,0x1a6ed36e7441e00c0054026012006802b0144092005,18,0x9b8855326f20dd091a83e002aa05641378649028818983fd936426c0237014f02dc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨952,0xd36e7441e00e906002a013009002b0144092005,29,0x4cd0420182408084c2057411f09aa029606e825d890983e005b21c809bc8aa126e24da89b29362077029f446e029e099039b016e134d⟩,
⟨952,0x69b41e00e906002a013009002b0144092005,23,0x1fec4201362242612c49b2937903884da85500aa107c00dd023e9352137a4d4c1dc0d5c26c84d809a68082⟩,
⟨535,0xd3687841d20e106c02400a2049,19,0x27c41dc01c806ca095010b88dc147c4c7498c000816064c6c06b019026c84d80041134d⟩,
⟨596,0xd3687841f20e90708360182048,14,0x88b08a320ca4d9485e9072190e4c64581931b266a4c609b21360⟩,
⟨952,0x3593a6ece8030015009804801c40a2005,26,0x4d077a09fc0f702a700a8049a12b01ba084008fa4d4884293530b341fec038935426ae1c80909922026f24dc49b5134d⟩,
⟨952,0x69b41e00c806002a01300900340144090005,18,0x134064c028818981dc12350e404de4550937100e24da89aa13650ff64d5c45188a4⟩,
⟨1274,0x4a00d004101800a4010005,3,0x9a03260144⟩,
⟨596,0x1a6d0f083e41e00e90708360120051,45,0x10652040129880e847d04b24d4c9ad86260c4e13e8038859a26a81fec3901358246a48188d88a9d23c047749bc910f221a446888b111b0770357098c933526300020581931b01ac06409b2136014fa095010b934d⟩,
⟨596,0xd3687841f20e90708360120051,10,0x9b291e1114646a888891c22376095098c0217⟩,
⟨1402,0x1bd7d916b1c1e00a804c02400e20680328144082005,23,0x67c4ae098210cc09340e2084008fa26f49a9862609f4484c91a807126a84d5c390936226ca4da89a68082⟩,
⟨1442,0x3757b22d4de7403c20f0070830413009003881a00ca008,32,0x19f644c485f050715022b74042831a1206067c2e58015037826240d300f006e8071023e93521dbe26f49a9936426d44de40a4800816064c6c9a68082⟩,
⟨1402,0x35361e107c03a41c80e106c0324120051,48,0x227a24cc6fe83e817f40dd0236077508f811bc13a81230c4c16883fd857a21d6470c52a8f30262c4c7498c0a7d26ea47b8909923526f247bc038935426ae03580040b0326361c8454e111326c835700c8136226ca4da88f8134d⟩,
⟨1442,0x1b22d63e74443a12808c03a41c20d8067832418c0a804c0258060005,12,0x1bfa19fc89e846c08de048c313135726c44d949b5134d⟩,
⟨1447,0x1e107803bc1cc0e106c035c19e0c105d02dc12c08e,21,0x8241d3e3f0c7e20e6d1f7e2e1c5f9101f16064b0c95b92e726364c9498b113d10b60208736134d⟩,
⟨1447,0x33a01e107c03dc1e00ef07303841b00d7067830415009804b024011c028,21,0xd2c0324406c30185a725864cbc98b000816064c6c909937923de35709b1136526d447c0842934d⟩,
⟨535,0x69b43c20e90708360120051,76,0x11f62ba006d053d0a9c20b825605a726b6189c4918dfd056a44f423e8e110b7242149a985a216e42db866c8c89120624cc1f303e806e8062852891ba21b846e4530857a0e422a7088988a326c4490491a922024264d949ba937926d447b88f791f004a8085c53e895e1ab84a7897b12ff262c4bc898c12fa267e4c5c0040b03263603580c8136426c002089a682dc⟩,
⟨596,0x6b235361e107083601ae0d0064831411204e,16,0x21a044708dc0922124637f489e893325ec4bfc98b0c8a16e42c0c98d8082⟩,
⟨1402,0x3643af4d63e9bb3a00f7073835c1500440100064022005,14,0x4200152426041c9bc860323de40c48bb867f01e00a5c9a682dc⟩,
⟨1442,0x1e107b03c41d00e706e034019c0cd06302e813a04c,10,0x47c0faf1a303e2863f131626342c0c98d8082⟩,
⟨1447,0x3645b21d4de7403c20e807083601920a804c0144040011,66,0x47c031a1f4000548d28fa102924de48bb0fbe14802a8054e05a21d4839b48ba113d1d8e37f478d057a14de46a4868090307c80fa012a0b7616e4337c9b10c8a155e4d944d68e1123be2af09b512b7264a4c5899a9322262e4d904378c8812bc4bc898c1085137a03c00040b0326360a5c23e9353010439b09a682dc⟩,
⟨1453,0x34db9d00f083841be0d806b8324120051,37,0x107c07e6469454e877a22f8442c0c9117522e83b1c99c9316266a4c600040b0326364d90842937023e0484c9bc93710b4e0dd09a913530b72085c9b0019001ac3570041134d⟩,
⟨1471,0xd4d87841bc0cc04481c40a2011,12,0x124423881f303e812bc2c0c98d92ff22384bd898b0082⟩,
⟨1453,0x1a6dce807841c20d806b8324120051,62,0x30193620108241011003e412443ef47e1872c228a3fdc8d10aa10b7e447086e90d0235445e88bb867f074637f42d68b7219be32288bc92f625fe4c9498b132c263200206440b03263625789791318052e11f48f8120624264de49b885a706e84d489a985b9042e4d800c800d61ab84d3404102dc⟩,
⟨1471,0x6f5f5379d00f083e41e20e807083601ac0c906282a0130090,41,0x48a0878174827f00a00084455407c83d00ff647703cf10b52216059098b1317266a4c600040b03263642143dd85b9052e0dd09a9047d26a64818909924126c44d948b7934f269a132004102dc⟩,
⟨1453,0xd36e7403c20e106c0324120051,49,0x102020bc477080e825923ba476c8aa8c8f12060f981eb0a9d0b7e4d389b1136522de16b4903137923e04dc49b805a7052e0dd023e93520b724d3c9a98d5c262c4cd406b019026c84d806440b032636257810b92f226304d3404102dc⟩,
⟨1471,0xd63e9bb3a210107e03c01c20c00540260120005,14,0x12a85520b3401b4326064926a820b8313135726b64d64574134d⟩,
⟨1473,0x6a741e00d606483140a2011,8,0x12080f988678aa122b84da89b28082⟩,
⟨1589,0x358fa6ece887e01f20f607803a01c20d80540260120005,4,0xb7e42f48d2917c⟩,
⟨1628,0x1b21d4d83e01e00d606483140a2011,9,0x10cf12060f988ad936a153847c09b20082⟩,
⟨1697,0xd916a6c4cc0cc02b01500a2011,10,0x49b0ac907c813d4481896a26d44d909a684c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1473,0x34da1e107803841b00d606482400a2011,46,0x49588e207cc0fa055086a116dc337c80e90ed237040e48d4911c21a2433c4c611550390477031a865c26c417046ae0a3e262e4bd897f9316266a002006b019026c84d806440b032636257810b92f2263016b4041134d⟩,
⟨1473,0x34da1e107c83841b00d606482400a2011,52,0x7c8240c49989761a7013d456a0ac822f62db86aa0f9d19be3ec47fc1145238e43b48dc11a92238436886890cf131845548ee10b52216468896b12f625fe4ce498b133526444c5c996131903204d806440b032636257810b92f2263017042640082⟩,
⟨1473,0x1a6d0f083841b00d606482400a2011,38,0x4f846f26ae0524481896a26c4295486890cf131807209b2937526f2456c8ef936a23dc47bc8f805c11ab828f800400d626c84d804378c8816064c6c4af021725e44c609a68082⟩,
⟨1628,0xd916b1f2ee22506b02600c0005,12,0x13784d5c4b51362131807209b2915b23be4da89a68082⟩,
⟨1803,0x3647ac7d3767472ee1f807403841b00c0054026012005602a0120010005,29,0xfb0eea10381189037110a03c02ab824a08f8193037e859a02881ee84de1354105c18989ab8a3e26b64d648f81213246a4de49b8934d⟩,
⟨1803,0x6c8f58f9d1cbb888443a1f80f807201d00e106c03541a00c90540260120087,46,0x34b0fb1011c46e000a910b234403c09ae8aa108a21eb826589b113781364273851512ec05244821365149e4d8838582a819be322c53791a9190c4344867899a22d2263000408dc10de32208f8137926e21320736134d⟩,
⟨1473,0xd3687841c20d806b0324120051,32,0xc6a442c9b111dc26ca45548ae070b23e019701ba05c112bc28f898b131725e44cd498c132c26320020581931b01ac06409b21360042e16b4041134d⟩,
⟨1589,0x358fa6ece887e01f20e807083601ae0c90540260120005,4,0xc6a442c33f8626⟩,
⟨1803,0xda86c8f53b9d110e87e01ec0e807083601ae0c906303141800a804b01c4060005,29,0x5cb0cba05243048a560d8e43403bd0904120c1b7856e8e8f15ca24d089c91a522e844f48be0dfd267221bc8f8124126f24dc49a68e6c⟩,
⟨1803,0xda86c8f53b9d110e87e01d00e106c035c1920c6062830015009804b02400e2005,18,0x2ac88520f02166857286020c121890819117a0cfe1c2c39011f024824de49b8934d⟩,
⟨1803,0x3647ac7ce887841d00e106c035c1920c5054026012c090,52,0xbec13682f285d80d40151c2ac872c0f0216687ef0ae50c0418243120a64235445e833f8ac40f3c45d881b910b02c84688550870b26ec4d949b193620c6a490491c9379190c47c09b8931625e44cd498c132c263200208bc8c8a16064c6c264134d⟩,
⟨1858,0x6d3b4dd9d111608943e01b007c03d81e20e8070835018c0c506002a014c098048021c0fe008,39,0x35482f00fe80d0e434c3500c7e1e3446e42a38add149c29943ef885604ba1554133858709b413e8320864c0b3420b8975135b26b24d5c0a20626001048d4920937923de3570264134d⟩,
⟨1870,0x1e108003c41d00e706803341820ba,6,0x8008fd426364c589961319⟩,
⟨1882,0x1bd7d37674436c0c105f02c814c09603280e8052011,4,0x7681cdc9ac934d⟩,
⟨1882,0x37afb4ed3767443c210007903c41d00e406a034018a0c10530258120029,18,0x3dc075a06e8421073d8e7e0e9c295486991a91ab84c5c96e131b25d44c609a68e6c⟩,
⟨1858,0xda769bb3a21e107f03e01ec0f207883a01c20d806a034019c0c906302a0130090,29,0xfbd1f8445147ef10dd23721d6885e074226344b58992931626584c6464402a816e42dd866f92f226302c0c98d862626f22b948f78d5c⟩,
⟨596,0x69b43c20e106c0324120051,47,0x4741a4872107d02a703a1123522e844f49ba93791bfa47b88f7867f26a818d4313135726c409509b2936a0e162dc866f8c8a22f245882e085ad191025786ae131625e44cd498c000816064c6c06b019026c84d8010b934d⟩,
⟨374,0x1a6ed36e7443c20f80708360120051,32,0x8f80dd008183e0153805d853b862606aa35700c8135426ae07208ef936426c028f898c000816064c6c06b08a326ca4da88f80254099039b09a68082⟩,
⟨374,0xd3769b43c20f80708360120051,38,0x40910bc095618b076f8a9c02f403643fd83e0096204501ba097408fa4d482dc89bd26a605d8451921326ca4de49b511ef23e035700040b03263603580c8136426c00950041134d⟩,
⟨1453,0x37af9d004c024008203801b80c0010005,11,0x13f802100b62482484c90305b906e84d489a9934d⟩,
⟨191,0x34db9d00fe07e01f20f707883a01c20c806002f016c0a804c024008203801b80c0010005,31,0x2fc254108e243648e053291b20abe4838906917a22ec4dd408a0e1126d04dc49bc85ad1ab84d909b009bd0b7211f41ba135226a646889a68082⟩,
⟨191,0x1a6ed36e7403c20f10708360120051,51,0x22bc22382b52426228c9bc936526e245bc708867a0c0602fc1ec87fb204041c43cf117c216a05908d11316266a4c6099f931726c84d8010b825400e24d509ab819000102c0c98d8176269e42142dc934e08fa03581ba135226a60b709a68082⟩,
⟨40,0xdebe9b73a00f0064026012004101800a4010005,16,0x154200a008a00f9056a484c4de85b906e84d48251047d26a64d3404102dc⟩,
⟨40,0x69bb4db9d007803201800a804c0240052005,24,0x4e004508ef937126f200a01ec87fb26c84d80038935426ae42144de85b9269c11f41ba135226a60510041134d⟩,
⟨1473,0xd6387841f20f007083601900c1,10,0x83289f1217a41c851f0b0326364cd498c134d⟩,
⟨1589,0x6b1c3f00f907983a01c20d802080e0060020,6,0x2ab917c236447708e311be⟩,
⟨1803,0x6ea74db9a208083e41c20c806001680820380180080032005,7,0x4509b885510aae46945740082⟩,
⟨40,0xd3769b73a01e10708360120051,46,0x1dc03e014f82a809bc85ad0eec408082c870b0c4e00a025603d90ff6170405f837408fa4d489a705b9137a42149a98d5d1ab84c5898b933526304d909b0021704a801c49aa1357032003580040b03263605d8041134d⟩,
⟨191,0x6c8b5eba6d13303200a2011,9,0x3e1114613d49b289ad26d44d342640082⟩,
⟨952,0xdebe9bb3a20c002080dc0600290100064010005,14,0x7d854704620784078000b0288484c91a84da248219309a684c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1882,0x35eba6ed36e7441900c005b01440820300148080022005,16,0x7c2228c55a13650196033426d124126f24dc405f864c203a1dd49a684c8⟩,
⟨1882,0x1a6ed36e74444a22110e84001f20e806c032018009804801800ac05102080a4010005,22,0x9bc83b826e211f032e03740eb426403ba867f204045f082c933526c84d809aa059a26ae1904041134d⟩,
⟨40,0xd3769b43c20e106c0300120051,32,0xb7e46948d1075a039018d4320864c0b341fec51f1316262e4cd498c136426c0085c12a007126a84d5c06b000816064c6c0bb062600500640041134d⟩,
⟨40,0x69bb4da1e10708360120051,13,0x5c1216a00a00bb1316262e4cd498c136426c0085c12a0082⟩,
⟨374,0x353a1b00c803c01c20c806002a01300900440144092005,31,0x84026686090962040408d047c26a80dc014b090406e825d839008b611560f8016c8aa11aaa0a78909923526f24dc49b5136505b81320736134d⟩,
⟨1473,0xd64e6eb2ee09802480dc040005,9,0x11008f826f0909937926e24da89aa134d⟩,
⟨1882,0x69bf3a22250fe07e82000f707403841900b905b02a01300900288104060005,47,0x422074791aa1d4845e88bb045522de04404d7090609ea24d848203e107bc156c02103740b8218082cd135402b61be099a829e114847848f81206242648d4920937926e24da89b293620f3c41c480e8e6c01044d3426402dc⟩,
⟨1882,0x69bf3a222510e87f03e00f707883a01c20c805c82d81500980480144082005,22,0x49a0fca11523e284820fb3226846e07fc0ff70e281cb03ad095e267222908d111f026d44d949b1134d⟩,
⟨206,0x69bf3a222510e87f03e00f707883a01c20c806002e416c0a804c02400a2005,18,0x4d709bc22de0dd033f80ce0c1220b03ad08a413444de49b8936a26ca4d88041134d⟩,
⟨40,0x34da1e10708360120051,46,0x2588976009411f42dc89bd26a603383cf103422f805908d1017624264de48f8137118b24da814f136511484d880140ce504a8085c98b12a825344b5899a9318267e4c5c996131900102c0c98d80d603204d3404102dc⟩,
⟨206,0x7841f20e106c03201820a8,16,0x13e20d9482c8164217a41c851f1316262e2c0c98d931d266a4c60041134d⟩,
⟨206,0xd3607841c20d806402a0130090,36,0x1026400485e077915380e0c3308797056a484c9bc91ef23e003386ae12e70e5242142dc885b1dbe0dd09a904a208fa4d4c9ad062826c44d946438e1216064c6c9a682dc⟩,
⟨374,0xd3608c41f00e104c0240060029,37,0x813200242f03bc8a9c070608c03cb82b7056a484c903137923de357097390850b72216c76f806d26a84d54004037426a4128823e935326b44d889b28c871c242c0c9a682dc⟩,
⟨40,0x1e10708360120051,18,0x88b1058208e42f48390176019c1ca470906280050064006b133526324c6098d8082⟩,
⟨206,0x1b2107c83c81d20c901800a4040019,3,0xad888782dc⟩,
⟨400,0x1b2111887e03c00f907083601a00c906082e814008701800a4040019,28,0x1d5e39e07e091c7103a20608d61099205c455c8ac905f22f828604f780ce208e411042d9072143628f885e92e125ce39b0041134d⟩,
⟨535,0x8c445a2210fd07802000f2070837c1ba0d806a032418a0c105d02e01620a0,30,0x3c8877a1d5e37208918fc121bc3c20747881d21a637987568e9f141644e4736913d1d8e45848ac8a3e10b64adc97092e725d24d347360082⟩,
⟨694,0x69b034c0f306c02c4150048,5,0xf1e1e48228444d91c6⟩,
⟨400,0x3643a6c11887801f20e106c03401920c105400c0040019,29,0x21713de322006702b610304bcc99c9335266e4cd899a1333032023705830628210a216c8390a1b143442f451f0edf26b44b2c041134d⟩,
⟨535,0x11884001be0c105d02e01600a0,11,0x39b474f8e781da4206c42d92b725ce0208736134d⟩,
⟨400,0x6c874d82310f003e41c20d806082a00a20300100064022008,22,0x13183e0056c27c4800821703204b2c5831085028800288390a1b1dbe4d6851f095e217a1288314134d⟩,
⟨400,0xd3603e41c20d80540260120051,30,0x62b11c9019c419c9bc82b514fa414099c019006e801b423e935226a842f483905b926a64d543948e120c502c18005135a1ab800a016e0082⟩,
⟨1882,0x6a6f2920f0066026012006802880c0052019,15,0x240c1f3136a15404dc49bc82b506e616e09aa13570574357016e134d⟩,
⟨1887,0x33019009804802180a2018,7,0xf7448208a426c411c01a58b04⟩,
⟨1882,0x8c02000f907083601820b80540260120051,38,0x1ee890411484d8831303580eb41d7c5028e7926a61ff09a9072c256a4b9896a93510fe02c045810b0413e2472488b8a7d20ca414099c095e147c4d909b0019010b639b0041134d⟩,
⟨1887,0x1b22d646a6c3c019a08003841b00c905d02c41500a004c0144080028,19,0x240c1f20a0b126639b489e8ec71c220d5c313136426c44d9450d8a3e12bc0208736134d⟩,
⟨1953,0x1b7ed916c87591a9b08003e41e00e106f83241700a0043814409a011,13,0x115b13de44f488d093315460f901f3095e147c4d90041134d⟩,
⟨1958,0xd916b1c3c019a08003841b00d006683241740a0,9,0xa121cda44b85058a1a147c0208736134d⟩,
⟨1887,0x8003e41e40f007083601820b80540260120051,68,0xef4045c57092350d5c2b9456e93791f822a8040e89091d3e24cc89c8e6d22e844f45090a08132026309ac87ad135a07109a9847c0f7426f09a903740f42240c3d3075f155e2af04f88c571ab84d909b0019000104d509ab936226ca321c581872c1340085c50d8a3e12bc00a073c92b70ff8216c96b12e70eb44d340410e6c⟩,
⟨1953,0xd91e9b82500b105402601200720388100020005,8,0xe811f01ab837426a84d5c39602dc⟩,
⟨1887,0x4001f20f007083601820b80540260120051,38,0x502093312060fa01f307a1246a4de454411b223be47188df0ab90ebe085c50d8e790ff8257851f002826c84d800c8085b256e4b58973800826c44d946438b030eb439b0041134d⟩,
⟨1953,0x6b1c46210007c83cc1e20e106c0304170098,17,0xe0f1db43a6c781080d103e4cd082d1065238c46f842d92b725ce0208736134d⟩,
⟨1974,0xd9084001f20f607903981c80d801800a4040019,8,0x14fa0ad48be1379266646b88d402dc⟩,
⟨1977,0x3591a6d11884001f20f607903c41ca0e106c035c1780b805902500a2011,17,0xc8c21c224cc49b03de114632207840dc820ae46fc8dd895e26c02c0c9b28082⟩,
⟨2091,0x8b443a0f607883a01ce0e106c035c19e087,6,0x5fc8f191c02450489e8c8e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1953,0x3643a6d11884001f20f107083601820b80540284130051,51,0xf904830933227220ac80e9337266632008bb11c20f6c1ee46ef867f131826404d003d112e826b47e78e7b1cfc39f473707b70c4c0de823f09b91cf23ae074d8edf0b744b7095b92e726ae4d889b28c8718ae1e849b2136016064d340410e6c⟩,
⟨1882,0x2000f907083601820b80540260120051,14,0x80082171dae286c3d0875f25ce1d684af0d5c147c00a00c8134d⟩,
⟨1887,0x2310f007202000f9078839c1c20d806b83401740b10540280130090,39,0x34e86a381f518a840746729123218e3a3c86a12e926723ab4506133726684ccc89c8e6d22ec45d070610e9227a3b1c95b929a2544002c0040b031436286851f11b923844d347360082⟩,
⟨1953,0x9f84621f908003e41e40f107383841be0dd06b03401740b80540280130090,34,0x7ce8fb1228a43b00fc0c54203a448c7478eca1cda3394753912e22ce27bc996132222aa4ce499b1334266628f895b929a0016002058191b9238439b09a68082⟩,
⟨1953,0x4621f908003e41e40f107383841be0dd06b03401740b80540280130090,16,0x1f3a3ec48a2912e22ce4670996132222aa1e8499b1334266646e48e10082⟩,
⟨1887,0x6b1c4621e008003e41e40f107383841b00d006002e81700b10540280130090,33,0x85610884a383fd8ae515ba4de49b10a8126e24d948a2932c22b645708e391c522c047a48b50ac322f8417c3d0875f20ae470850d89ca143428f8041134d⟩,
⟨1974,0x1f808003e41e40e8073037c1b00b8,7,0x46ac8b0116a20b645f082f8082⟩,
⟨1977,0x11884001f20f207883a01cc0e106f83741b00d606802e81700b10540280130090,28,0x1f623ef47c78f2403f03b287610ec41cda339475389ef2658455499292ee266c4ccc3db0a3e256e4a680058008160639b0041134d⟩,
⟨1977,0xd3688c42000f907903c41cc0e106f83741b00d606802e81700b10540280130090,30,0x6f8362114649609ab84ee225c26309b29379236226b48ad8e1126d447308dd91ca22221ee44c8136426c0002058189ca13401320041134d⟩,
⟨2144,0xd3683e41e40f10748338198051,9,0x8a91146240c499936526d447288889360⟩,
⟨2208,0x3591a6d0670330190051,6,0x45488a3120624cc9b29360⟩,
⟨2230,0x69b41fc0fc06703301900c0054027813009002880dc060005,11,0x182416281920ff6484c364137926e24da845002dc⟩,
⟨1977,0x8c42000f907903c41c20d805d02e01620a80500260120051,43,0x3ef47e1914521ba322045b077a22463a3c99611a826724c9499b13330f6c415c4300ead141844e47369174227a3b1c3dc875f26c84d800c8075a256e00205818a1b143400a051f095e0e584d347360082⟩,
⟨2230,0x8c43e01ee0f0072038810007c83c41cc0e407083601a80d006482e81620a0,19,0x3ef47e18eca228a39b486b8a041418434c644111116064adc50d8a1a147c0208736134d⟩,
⟨2267,0x46222411087802000f307883841ba0d806683001740b805882a0140098,12,0x1dfc38406e20e941bbe44c45060a3e22d2476c80b134d⟩,
⟨1977,0x46210007c83c41c20d805d02e01620a80500260120051,48,0x212448c313047c126c1b502ad88a91206236c45188b6240c16689aa12f325d24de499593260ff64d6099b133426ca46c882d11b123c041948f091dd238c46f88b487b90e584d909b001900eb400205818a1a005028f84af134d⟩,
⟨2230,0xd3688c43f810007983841be0dd06603201800ba0540260120051,43,0x8ec078070426a621587568ada224611f03dd135215ca39b449b0374227e3b1045483dd1140228c95b91dd23644d9448191e10b341fec038935426b047809b21360236246f88e3000816064d340410e6c⟩,
⟨2230,0x8c42000f907983c41c20d806602e81700a80500260120051,24,0x1910444445b10d425e64ba499b133420c6477c83291db237c4d909b001900eb42c0c50d8a1a005028f84af134d⟩,
⟨2267,0x10007c83d01e20e807083741b00d006603141700b0,8,0x21a843749748ff7266841b082f8082⟩,
⟨2267,0x2000f907903c41c20dd06c03401980c905c02c0140087,16,0x22ec4cdc8d4115525d84ba086991bf11b6322082b89ef222228f8041134d⟩,
⟨2296,0x8743f01e008003e41ea0f207883841a00a0,9,0x11c2143046a08aa8a3e237e45a8041134d⟩,
⟨2301,0x34da0f907903c41d20e106f8350198051,7,0x44f48ad886023944d909b00082⟩,
⟨1974,0x3f01e008003e41ea0f207883a01c20d806802e01600a0,9,0x11c51ff01ed88be132911f0286c51f134d⟩,
⟨1974,0xd3688c42000f907a83c81e20e106c03301700b00500240110051,29,0xd3a03ea3f307948ff81c1843a489e8ec7265846a08aa9337266c4ccc3db08fd22d446fc951000b00102c0c50d8a3e12bc00a0041134d⟩,
⟨2296,0x11888b44420f407783841be0dd06b82e81700b70520240110037,19,0x352469d01f50f1e371073a8de61cda3830874913d1d8e4adc951000b00102c0c7360082⟩,
⟨504,0x11884001f20f407903c41d00e106f83741b00d006602e81700b00540280130090,36,0x18a407e07610f8a1cda3ecc75391a822b21e8447c101d0ef4448c8ce0e8e1df44ce49770ff81fee4cdc99a133320d8417c95b800b0010339446d8b03253439b0041134d⟩,
⟨504,0x46210007c83c41c20d806602e81700a80500260120051,23,0x39b47538ec411fa21800fc07b619ca236c45b019016064adc94d0a1b143400a051f095e0f720208736134d⟩,
⟨504,0x23108003e41e20e106c02e81700a80500260120051,37,0x6fd0da213702c388560b3449043fd935715ca2b749bc936226e24d945090eca142639b4898912e141807e09b2136003201d6895b8a1b143400a051f095e269a13207360082⟩,
⟨1953,0xd9109981c20df06a02ec120051,19,0xf901ba0906210824cc89c9362227a4d948ad936a1d004d909b0135a210a4d340410e6c⟩,
⟨1974,0x1babd3703841ba0cd06002ec120037,27,0x14b8290854701b41dec3e507140b3620b48428ec009f00dd0842000815f04d5c7e30fa915ba44c4910124126f24d342640e6c⟩,
⟨1977,0x1bd7cdd02ec0b805501b8080032011,15,0x9427e8866013408f490980f400102be07e30fa9094e0a5c9a682dc⟩,
⟨2144,0x34dc26707083601820bb04801700aa051,18,0x3ad10bd144247bc9bc87b908f416dc80f8e441ab81de880e935706e8421051f134d⟩,
⟨2230,0x69b84ce0c005d8260120029,37,0x12322420045c04d068709fa1a800210547240448f411d010802881ee02db80f509f04d500040af81f8c3ea4253877a052e11e89ab837421081c504169085269a0b702640e6c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2230,0x3755a6e13383841b00d706002ec130090,34,0x8d10d5720a03c5096a12dc25ae4b686fb8f8618a0189845b0e7e1cf6477c9b8936426c04d68842902017f42be09ab8fc61f5240c88f78d5c203a02089a68e6c⟩,
⟨2144,0x3755a6e13383841b00bb04c02400b8055,38,0x9010032047405101d786221442218045b0a3e0f7047bc6ae05b701ea13e09aa000815f03f187d4829708f44d5c1ba108422b626309b8936426c04d68842934d01040b702640e6c⟩,
⟨2230,0x1baad3704401c00d806082ec16e09804b0240070029,46,0x5f88a6303ac22a00a9811d07d404f411f0a3126e44db873f0e7b13703b0007a84f826a800c81d787b800102be07e30fa90b6e0a5c23d135706e842108f78d5c26d0477c9b8936426c04d688428082269a0b702640e6c⟩,
⟨2230,0x6eab4dc11006c03041760b70540260120038,37,0x75a217a22d880f8032075e18883dc00080b6e0a5c23d0374210847bc6ae0bfa22b626304ba09b809f03b009b8936426c04d688428af826ae3f187d4934d0104132073602dc⟩,
⟨2230,0x69b84ce0c105d82a0130090,43,0x228c4601107135022d88f7937126f248089b282b7047405101d78c590c4435703dc136426c04d68842901d0b6e03d427c135400102be07e30fa9094e1de814b847a26ae0dd0842008205b84d342640e6c⟩,
⟨2267,0x6eab643a6d06082a40b40380100064022005,19,0x39053e08a3007a441c9b289a71ebe3d74510936a157a47bc9b8936426c00a5c04102dc⟩,
⟨2230,0x34dc26706082ec130090,41,0x7b9097013c064309a8013808f4909937911b6208845b085b1ab84d909b0135a210a40744dc0ec00b6e03d427c135400102be07e30fa9094e1de814b847a26ae0dd0842134d0104132016e0e6c⟩,
⟨2267,0xdebe9b817609002080dc040019,18,0x27e809a00844904909920600102be09ab8fc61f52129c14b837421081c509a682dc⟩,
⟨2296,0x34dc26708c02ec130090,40,0x10c0121425c04bd135008fc04d023d26c84d809ad00f526a8002057c0fc61f52129c14b8374210826b49b8937911b620b445b108508f416dc3bd09b826ae13e0760134d0104132073602dc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<77 then (if page<38 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x7e00f801e83b8007800ec01d0039007000dc01b0035006800cc0190031006000bc017002d005800ac0150029004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a201402d6804f009c013427d004c009601280248048008e01180228044008601080208040) else (if page<3 then 0x17402e405c053c016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805084470140027c2bd009e0ac8027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c021404200830102020003f807e else 0x1fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d501a8034c06900d101a0033c06680cc0196032806480c80406031806280c40186030806080c0017c02f405e00bb)) else (if page<6 then (if page<5 then 0x27a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e0e160434086010b021404240840107020c041408201030204040408000ff else 0x2fe05f80be817c02f605e80bc817802ee05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a581490290051c0a301450288050c0a101410280170409f813e) else (if page<7 then 0x38207000df81be037a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c981920322063c0c7018d031806280c48188030e06180c28184030606080c08180 else (if page<8 then 0x40007fc0ff01fd03f807ec0fd01f903ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae0d542df81d603aa07500e981d203a207400e781ce039a19700e581ca039207200e381c6038a07100e181c2 else 0x482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a0890175822304440884110021f043c087410e021b0434086410c0216042a0850109821204220840107820e041a0830105820a041208201038206040a08101010201)))) else (if page<14 then (if page<11 then (if page<10 then 0x5080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b00954129825204a20940127824e049a0930125824a049209201238246048a09101218242 else 0x5880b0c16102c105800afc15f02bd05780aec15d02b905700adc15a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a82940526154c149029105200a3c147028d05180a2c145028905100a1c1430285) else (if page<12 then 0x6060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f010980bbc17702ed05d80ba817482e805ce0b9817282e405c60b8817082e005be0b783e582dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c5 else (if page<13 then 0x6860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c181828304 else 0x70a0e103dc838307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d901b1836206c20d801af835e06ba0d701ad035906b00d5c1ab035406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a28344))) else (if page<16 then (if page<15 then 0x78c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d103a107400e7c1cf039d07380e6c2d3839a07320e601cb8396072a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386 else 0x80a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd005f83f307e40fc41f803ef07da0fb01f583ea0d420fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7) else (if page<17 then 0x88a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406 else (if page<18 then 0x90c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240446 else 0x988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c249049111b61240247848e091a123024580ce091412242440487))))) else (if page<28 then (if page<23 then (if page<21 then (if page<20 then 0xa0e141828285040a061408280850009fe13f827e84fc09f613e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a132c26504c90990131c26304c5 else 0xa9215202a385460a8a15102a185420a82150029f853e0a7a14ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a1614282848508) else (if page<22 then 0xb1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af215e02bb85760aea15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab06350aaa15502a905510aa0153c2a7054d0f1015302a5854a else 0xb9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e005be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5816ac2d505a90b5016982d285a40b4616842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b)) else (if page<25 then (if page<24 then 0xc1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d0 else 0xc9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c81760c7018dc31b06340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c2618483088610) else (if page<26 then 0xd201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb6196832c86580cae195832a86540ca619483288650 else (if page<27 then 0xda21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c3490691 else 0xe241c44388070f0e1c1c34386070a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d2)))) else (if page<33 then (if page<30 then (if page<29 then 0xea81d4c3a907510ea01d3c3a6874c0e961d283a487480e8e1d183a287440e861d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6438c07170e2c1c5438a0713 else 0xf2c1e543ca07930f241e443c8078f0f1c1e343db078c0f161e283c487870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075e0eba1d703ad87590eb01d5c3ab0755) else (if page<31 then 0xfb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee03db87b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d287a40f461e883d0079f0f3c1e743ce079b0f341e643cc0797 else (if page<32 then 0x1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc else 0x10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820a84148828104e20984128824104620884108820103e207840e881c))) else (if page<35 then (if page<34 then 0x113a22701f702b61136226844c0897112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c4218442f885e else 0x11c0237c46f08dd11b8236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a31144228444f889e) else (if page<36 then 0x124c248c4908920123e247848e891c1236246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c241448209031202240047f88fe0b4423f047d88fa11f223dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e1 else (if page<37 then 0x12c0257c4af08a0005009503d080d6018e06403ad01f812ba256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a704cc129a25304a5894a129225204a38946128a25104a10940127e24f849e893c127624e849c8938126e24d849a8934126624c8498892f125c24b4496092b125424a44940927 else 0x134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104300983130426044bf897e12fa25f04bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b10961)))))) else (if page<57 then (if page<47 then (if page<42 then (if page<40 then (if page<39 then 0x13c8278c4f109e113c0277c4ef09dd13b8276c4ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609aa135226a04d389a6134a26904d189a2 else 0x1450289c5130a251448288c5108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f513e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e5) else (if page<41 then 0x14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a431484290051f8a3e147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a29 else 0x15522aa01ad8aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b)) else (if page<44 then (if page<43 then 0x15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab else 0x16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb) else (if page<45 then 0x16e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b42d645ac0b5416a62d485a88b50169e2d345a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e16782cec59d0b39166e2cd859a8b3416662cc85988b30165e2cb85968b2c else (if page<46 then 0x176c2ed45da0bb317642ec45d80baf175c2eb45d58baa17522ea05d38ba6174a2e905d18ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82de85bc8b7816ee2dd85ba8b74 else 0x17ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7)))) else (if page<52 then (if page<49 then (if page<48 then 0x187430e461c0c36186a30d06198c32186230c06178c2e185a30b06158c291850309c6130c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a0c2a1802304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0017fe2ff85fe8bfc17f62fe85fc8bf8 else 0x18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b) else (if page<50 then 0x197c32f465e0cbb197432e465c0cb6196a32d06598cb2196232c06578cae195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c649082b192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e else (if page<51 then 0x19fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633046600cbf else 0x1a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6868d0c1a1634286848d081a0e34186828d041a0634086808d00))) else (if page<54 then (if page<53 then 0x1afa35f06bd8d7a1af035dc6bb0d751ae835cc6b88d701ade35b86b68d6c1ad635a86b48d681ace35986b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f039803b447c08b60e8435380a5075f1a9a35306a58d4a1a9235206a38d461a8a35106a18d42 else 0x1b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c90d911b20363c6c70d8d1b18362c6c50d891b0a36106c18d821b0236006bf8d7e) else (if page<55 then 0x1c0037fc6ff0dfd1bf80e8c6fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc2 else (if page<56 then 0x1c8639087208e401c7e38f871e8e3c1c76095871d0e391c7038dc71b0e351c6838cc7190e301c5c38b47160e2b1c5438a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e01 else 0x1d103a187420e831d043a0073f8e7e1cfa39ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591132396072b8e561caa39507298e521ca0393c7270e4c1c9639287248e481c8e39187228e44))))) else (if page<67 then (if page<62 then (if page<59 then (if page<58 then 0x42e3b3c2710ece1d9a3b307658eca1d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d243a447480e8f else 0x1e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb04ae3b643d30ed81dae3b5876a8ed41da63b487688ed0) else (if page<60 then 0x1ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f4203163d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd07990f311e5e3cb81b28f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f10 else (if page<61 then 0x1f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f620a583d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547a98f52 else 0x1fa83f4c7e90fd11fa03f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f543ea47d40fa71f4c3e947d20fa31f443e847cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f92))) else (if page<64 then (if page<63 then 0x2036406880c9018202e405880a901420244044808100f201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fdc3fb47f60feb1fd43fa47f40fe71fca3f907f18fe21fc23f807ef8fde1fba3f6c7ed0fd91fb03f5c7eb0fd5 else 0x20b8416c82d016420b2416082b905620aa4150829905220a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205840ac8149028204e40988129024204640888109020203e407880e901c) else (if page<65 then 0x213a426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f01d3883b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2417c82f105d else (if page<66 then 0x21c2438086f90de21ba437086d90da21b2436086b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842e885c90b8216e42d885a10b3216442c485810af215c42b485610ab215442a485410a6214a429085190a22142428084f909e else 0x2248448c8911120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e621ca439087190e2)))) else (if page<72 then (if page<69 then (if page<68 then 0x22c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c8931125 else 0x235846ac8d511a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c88082231646288c49187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117222e245c08b7916e22da45b08b5916a22d245a08b39165) else (if page<70 then 0x23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad else (if page<71 then 0x245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee else 0x24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e))) else (if page<74 then (if page<73 then 0x255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e else 0x25dc4bb497592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae) else (if page<75 then 0x265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef else (if page<76 then 0x26de4db89b6936b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f else 0x9bc937826ee4dd89ba937426e64dc89b89370))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 10, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank78172]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4874) : wantedMask i=outRhs i := by
  by_cases hh38 : i<2432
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
    · by_cases hh28 : i<1792
      · by_cases hh23 : i<1472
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
            · by_cases hh27 : i<1728
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := outPg1728 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
      · by_cases hh33 : i<2112
        · by_cases hh30 : i<1920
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
        · by_cases hh35 : i<2240
          · by_cases hh34 : i<2176
            · have h := outPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := outPg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
          · by_cases hh36 : i<2304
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
  · by_cases hh57 : i<3648
    · by_cases hh47 : i<3008
      · by_cases hh42 : i<2688
        · by_cases hh40 : i<2560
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
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases hh44 : i<2816
          · by_cases hh43 : i<2752
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := outPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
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
      · by_cases hh52 : i<3328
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
            · by_cases hh51 : i<3264
              · have h := outPg3200 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := outPg3264 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
        · by_cases hh54 : i<3456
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
    · by_cases hh67 : i<4288
      · by_cases hh62 : i<3968
        · by_cases hh59 : i<3776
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
        · by_cases hh64 : i<4096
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
      · by_cases hh72 : i<4608
        · by_cases hh69 : i<4416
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
            · by_cases hh76 : i<4864
              · have h := outPg4800 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4986, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank77622) j)) : ∀ i<4874, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
