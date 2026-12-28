import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<70 then (if page<35 then (if page<17 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then (0x378a042503041404081d0705032eab028b3001804f0908100804019d0c40030d03150702048631d95040130c0809070a0309130d0231a20180083817280603028d432eac02eb064238080f111f0b0301c02018030402e9019d32917f0a07070907090302b301c0201906050336e31c031127020211080202e9019d32b908103c03291009022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c008241804033782010603c00829130403019d5b30b6260a0180360a0f0702180c0401c1021d030501c30419030531c001c0110f100f0603019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b080304872f8503e51620090707080903019d31c178082f112018070903048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c0303060902432eac02b301c02f100c05080203ad04030c3d050303ad04031138050337930b2d030336ee04350305040321140321060336f22d0803041d060337820c2518040303b00451030401d50a0c1a04042d33cf01a20d2505053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d0801018301015c010101e301f632a9500f45060132c601c0300807210602427e010707130e0408010402040300,582) else (0x33815001901c0311060230a40482020601b433fb01b629120e1508080235df50580f3005031b02bb1601b119100f0703039b3a080715030507080102bd32a52060610607051d0f0a0333d973450107071f0702019d5b30e601801f280f0a1001150b0233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133d420180187040233c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c0102380103180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a0704018633a9020f150b3a2f080533a35b19030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301d60a0e02080106070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c07022d02a45b2e9002d6780816310807320c02048732b8084f09010728080236d7032404282506023484671040392f06032d01b432a56f403f0a270803049d2ebc03ee100f210719080401c027110721050201c0300f031e050201b55b33e748082f0908030d1c0b0336ef03211304091c070201b55b02d031df37090b0d200903318a018040200404318a0180411f1805032d02a530e62f1008396008042eea1b02bb166a4020070430e601802f141d100603019d2eea5a039b020721070302020a0709180f0203b1030809271503050800,574)) else (if page<3 then (0x31c01850590e191707022d02a5318601830434200704018732ff38019f09110e08210903019d31c1019f21010608071a09032f8502bb01c106040501c00304190404019c2f8503a340180f1110080301c0011f010f050302bb01af14030602bb01c0031d0405028f02a531951008394f1108054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af112001100503028f2d2f30fc01ff09087f09080f0712090e0301c0011f030501c10619030502eb33b60e67070a10010e0902019f1c44030334e82024030334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030c050201c116020403ad07050c0728060332c202e901bd0226050332d658280838201f0703028f2d33c60c0401a10604378a09200b040333b101b70719040501c30c0821040401c020020501c11f1807040301e1180608040231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c0901019f210f21040401c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f03046e32e8102f100c060208010231c604172107018806033c01031c01030c01032f8502b301e11e080408070103db2fb103a31054201807050900,521) else (0x1c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080204872f8503ea0c38050336f60c14240403028e34e80722180304070237820c2c020214060102a5328804082f2029070232de78081f2808111808022c0102d032b9082f0c0c20110a0231884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a060201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a0231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020533d70180080707020f070334b30198010e040301e0100b04040333ac10107512050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c3006022f8502b30180402027060203db328b0420018c111f070236e605300f040336eb2b11031c050233fa482a1d310837070334e807112004035a33de200188040434a601b730030401c027020434a9018629081805035b019d329b7c040431f12a562611050301b5019d32df38030e060301c12611030402e8019e3291060476060a080401c03008030401892d01b534b5040501c1300707040336f22d0b04180c050700,582))) else (if page<6 then (if page<5 then (0x2d33f901df1208062407012d33f901df120e050301c01f19030430fc019008580807032108014001022d33d901f0080724060232a96e0c0904020801020420020136da28020636fa081904060e1f07014330df7a0640210603028f4331df4f121706022eea02d6166a4719060331e643040c0d1006025b028d432eac02b30180370b2d0903318a018040200f090602019d319101800189070b051b080132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c0318060131a4032005033d381f25170a0133d160100309062f16080101e0130c032d050202e9339541081f30060332fd28580f20050301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06025901019d31d7090f21186710180b02019d31a93f20019905032d35b0090718081117080201b532f4087e4905032d33fb01b7030533fb4202733018060301c001200e04035b33f93801c004042d35ae45030401c038020401b72819030435b235040807050301c039020401f1070106040301c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a20030401b718020533b101be11030501c00f1217040302ff30f931019738050401c02f090714050600,544) else (0x33d2303720040234a2200840381f0602318a0180083817050201f92f8502b301804f05032f8502b30180400f05035b01f632a940030d020d083c0a01432d32900a1e37213b08015b30e1029e585827091f0e360a012d018732f2600405019d31a9303008186e07022d01b532c468185f060332f41820183612170f0802019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114020330b0131b87a060859050201f92f8503b3372a3206012e32d650121e37200b31090136f2010603a4101904062d06012f853f02fc03053192740c2f180503030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060330cf02a3300818300f391f110a0231f32070082b050101805b150c030917070236e6240c14040236da301d032805015b01f72f8502b33e423738080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b35d2337092f070231b8018037030401b52eef03da101805032f8502a20191430c050334e8070a072005025b02e72eef02a3383523501f09021f0140283005032f8502b301804017050301b7010535ab7d102808180602029059019d31e170030c21070f110b0234970807110f050201c11e020401ef1a0807120e060201da071f030401d6030710080719070332c760020532c530300187040432fd28580827050433df01f8020534d43801a7030501c01f02052d34e942020c306b0c080501885b34ed0208070811080330fc019008292f050435823801a708090504048631d97b0c370208070302e9019d32e0091b0c07020107070b0231a93001873a080624050800,605)) else (if page<7 then (0x1b1020e020d053c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c30501300805130f019406012d30fc02b3423e0193060101cb31d930081818018b07012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c131c050235a9083851040302e9019d32910a0e100820080335d540450c0f5c060101b732f3612601115b070132d4701037095306015b33af0180030302b343020402db1b3d4104022602b31842040402f63d380952050136da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb06423806064f080136da15020436e3030903180502318950302047090b070236e6090310040336e3130903084806012d34aa0401830128060236da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060302e8338e1040200910070436da1c09030436e31804030c050201892d35a1030c0918010204440b011b02834902018c09100f080301e010080703410601101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060102d231b85030570502029134a90c041c0503029133d2440710050303010616303c050e00,551) else (0x36d70f091f1a0f0f070201c0011f030532dc01c0160a10010e0702019d5a30e7754b160a10050a090b010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101b532f10c284c1b0750080233fe100711040333fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201c0211707040301c01722060f020807000e0220030101c0032c03041001e1070709071207011e0210030101c0201807050d060108080201301002030101892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b0706021009020423050602eb010702e7010702e3010702df010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e0141050102b2150901070a06060311060f09015130100102bd2e6f31d302061f11062f09014f082a0f0101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a01019d020849040301c020100f040201e0100e010905012c040802051d04060800,558)))) else (if page<12 then (if page<10 then (if page<9 then (0x1c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b035b33ae270201af050433ae2901882718050331bc03f02e110f050301c001300e040336a10108634f29070509060301a70e2311040401c030020501c12f0205019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602192603020c0505019d319118680a373e070a070504180d01019d5a30df58683f060232d301a70a0e0a0730070204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c035b01f73197018622050401f72eac02b301c02018060302e932ee07413256060532f004aa0d070907060201c01724041105012f854702ec40140c14070332f003f33804080705100802318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101b532a501806106071633080202bd01f730f6070118217708300a021b02bb186027084018080230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a100f09080a00,600) else (0x32f004b7020536ef380709040301c03305070402028e34e8020635af019b091724040f07014330df7a064f1101170c090201c12e0907040301e0010e090106050a080133fe3a020401b70930010e18060201f107010605050301f00807030213060201b70c1e1e08070a070001ca31fc100801870501018001011030020220200202380810030140020e03014002060301328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b183709600701019d31b95828122e060201f81731fa181012250950090132dc78081f28050230a403cb0f1018050261480c0305073507420f0f0b0203ab30df5828420d060201e332ff4f021101851008080233bf01f9020601b430e301c101e00e02080741090101e30d0807033e06015a33cf06020198050533fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060202d231b850303707041e0f090201b5019d31e17e38030e070201a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c03008050334a807010801b2050401c031070721080600,502)) else (if page<11 then (0x18060100f04040180601c0305018070020601e0100c03030638070136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0234b875018b030536da0106038f0c41030436da113c030436eb2b11030436eb0106039d300c030918060130e6018040071910140701348401bb0b152411060133fd60130903320f0701048931e1020604872d31b6045c4106032d30db1f1c04019c210c080235ea045c0305019f1c41030401c01b21030433ad01bb25030501c0201c03090502048731e304253741080408090130df03d1040807150305080102e9019d3291430c370a0c0411030b0101c020100f03020c07000b01002c01b532c53828081847084f0a0132dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a260a0103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e020f0f0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f1207071f06013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e33807100502338f180191030401b7181217070f0a0700,518) else (0x1c03f02051a0619030204081008000180010104a05002016020400301018001032008020201f00f043804014001021001020220020108180201201010030140010320010302040c030104040803012f8502cc0231330201860702201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e01090602018060100f050438070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060101c502191e040335ad4737120d23071701110a0101c0201e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002020c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020108180201318a6120105e0913070140010320010304020e0301202002023010040301240c0f0312050301c020100c030501400103019d3382152904032002020d0400027e6010020d0603018060100c04045b32fb01804f0c1b06030909022d32cf0180700c0606380c0900,401))) else (if page<14 then (if page<13 then (0x33fe210f18040302e9019d32e009181611090f090120020e030130df03d10408070c060220040c030101e00718032d05022f8502bb019f241d17060233af01034001032008020230e36e01986a040a1068500903019d5a2eac02bb019f21160704019d31c1019f1012151a070302e902019c2f8503f51f0e0907080a0102e9019d32911810082f0841070a0101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea2020019105015b01f731d7292017060232af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b90180030131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022eea1b01bb0196193128017709012eef03aa081376050102ea20203004022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b05015b01f61731c9405d06025b01f731d729285444070101e01f0302043806012eef03aa085e2b050132ae01a808100f300928080132ae01801f0819480820080101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030201c03f03020418060101c0102f0304020a0608100a0131c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68020c05012eef02ea4003032eef038a200189040231db40026f040232fc1a200f2305032eef03aa1b6e040201c0201f050408100700,568) else (0x2bf019c2fe001ff0918204f2009270b0102bf019c2fd2020282040203317f0901260d0133c477020233cd010333ae4f02033398010418370203019d32b3022b400502339867020330100202019d31d80801b7040333ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e19060201f730b7018018283f1107024330b70180403f0a071f080140010310021e030140010310041c0301049d31c2200121018d0602049d31e201211d70060233fe1020180402019c2fc701e101b60228070a080302e9019d32ec2b030e060231b7018f0203400103100103019d3397020432910186020431d8724d0908050232e9018801211d1356070302eb019c2f850395460f310703048630fc290e09100f3108094611070d02049d31c90a0f0121097e06180a0136d830020636f018110e01091507012f8503ea020332a2374003022f850104432eac048a0303202002021010100301019d319101800a3660060201b5328d0180184b1c03043a090233d7092810181225093809022d01f72f8501eb01e01f09092f090233e9601f03112d060230a1028b01c03f07021807022e6e319001801847080919170a022d2e019d31c02f1009207809036e2f8502bb685820060302a5328604480f0908100f110a00,538)) else (if page<15 then (0x36da1c020534e04d01881309050436e3010603a40106039c01060399010603950106039018040311050235af01a4020536e3130903080930070136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c01060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0136e3390314040303953804021209070701028e34cc1c07162b060231a769772010050201c0200117010605070101c020180703021407000180010103db328f045c04022d02bd2e2fd802e508083118470a0209100f2019092650080102bd308802e802035009071315110b0202eb2fda1b02cd0202523709084f0b012d01883087039e7705021b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d03031b03cc021c040310100202018730b5039a76020340070120010310023e030120010310043c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030134b159082f19050234b161020534b129382f040434b1610f200811370701319702b8274a46050232c51b02ce7c1020100702338a48780f30110600,475) else (if page<16 then (0x2eef03b35d230401019d2f86028b01a808103f09200901019d2f8603a307700502019d329118106705022eac03a3102740050233c511081f310f060233d6084f0709190601338c671108070216301109022f85028b43250b370e083f030608180d011731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a31708611006013288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f06002010801020240020104a82802014331d906610402380820030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f090810090801201808030140010320010302040403013808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1180601113006014331c70180403806060702018040380601051c070101804038071105020180403e0305018078020601c0380601050c10070101bd12110f0f0109070134e807221807031607000180010131d21603071007080a0802041c02720401600101080102044002012801012401011e01013c0415030001872d0187019e2d5b2fce01af49072273140d00,467) else (0x32ef400202083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f0908100a022f8602a3101c018b1d2b070334a807092001990709070801028b01ff03020c110602028b01ff050c01100602081801c0030340010320020603010180403f1113050240010320040403010180601f060b350219080002d22eff0297091f11019007012f850104432eac038a2001890501328a01022d31df020231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c0201803166f070133d601030233e609181810126e080101b231b908514805025a34a02326040234a220382315114807012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101f80703023c050101b533ae18102629060232c6681810301f31070101f8071130040133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a7383128040131df5d23180400,528)))))) else (if page<26 then (if page<21 then (if page<19 then (if page<18 then (0x33e960220e30050230fa01802503183f061b08020180403f060318060201807f06030810050701403c020220200202601c02023e01031e02020233e961021c113001040801403e0202601e02023c01031c0402027c020203014331dc020431bc207d030301c0201c0303200c020e02011b07001a010033ac01a702010180010132ed08514847050134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140050108023e030108043c03015b30fc02f1423e01053b080132c4018037280402348101042f33d4019a03030810020232d667081107390603018832ec2a021c100838100f0a02020e020203ab30df582842050334c2018007030d0502040c30030134c2087803030851271f2805012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a06022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b1080232ae01803a06480817070110010231b801b70c1d0f050230a402db01c0030302905932f0020c0f2118280f11300c0335bc03072a0710190700,436) else (0x32b20102328701021732850180030130c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f03e02012001030408380301200103041002020808300301038c0b06060520240701400102042002015a31d10290102137030c35090233cd7c010b08301f0701018040013e0a0713070110100201202004030104ac021d0300328601022d31db018003012ef102d92018077d060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040103980105038d3c03111005012f8504ad02022eef0390019d030230a3039f1b02710502019d172ffa01c03f0908106022021c0c001c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f21060140010201fe01090833050201fe01111023050201fc0309182105024020020204200201081802010180403f06030815070103f031bf3c18286006020180601f030501806f10060338051b0800,432)) else (if page<20 then (0x318a018708022f20060232ae01853b3f0905020180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070101b501b431c111070918050430460b160d0102bf30fc01ff050418010f1001800a0230a102bb01802f18050330e601804304190502019d31910180404205030180403f030e050201f72eac028b01804048060335aa01072d34e93f081801a0060430a1028b01c0030535af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050435af3c5f20040402a532860408400f09070335b03b450a300505359815019b030601c31c20030605030180403f05040401807f020602a601cf30030204080702019d319101804049050335ad0201bb03042f85028b01c03f0a071007010180403f0504090f0701019d319101804044040c0c080101f830e601802f140c18070230cd0199100f300a0e07020180403f140409060130a3028b0198283f0908080809010a760a3709152009011106200c000180010135d81e384704031e02400301200103020838030120010302103003013e0220030134e8437e0a080d23070201fe01090522111f0701400103020818030132ee10317f050c1107011b01cd01ff0c271d060202100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d3191018040480810011f0900,554) else (0x2eef0390233704022f8503bb02032eef03b3020428082f030210280202400315180307060332f5073208080709071101260b0225400201040c30030131d702f21e7a04022f8503b302032eef0390230303329c0204570402712dfe03bb030332860c02032eef03b302040204084f04022f850104432eac03ea030330a3039a084804032eef03bb2f0303202020030102b126190908700602019d31d1180e2a072101471f0a014004020202021c030140100202020e0202040c02020808100301133810700721060002e9019d3291181018600701019d319101801828015f070102860180600f10063b0701018732bb6f110f084907035a2d32bb01800f083811080302e933ae1810081028070231ad01f0030c090830301f03060b025f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f030204050301807f06030805020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f090133e9600f100905030180601f03060b06025b32e7018060011e09080309020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b08010180601f0a080629070130e302ec018910031d2107010180400b34031e0601019d319101801828441c200800,545))) else (if page<23 then (if page<22 then (0x45328a2065040232ff10018303037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002010207051c2105012020020101fe01180920170601780810030140010308040c03014001021001023008020202080201300e0202380103020836044405050280080a0f01070307190f082d04360e0308060227040036e1050a180623060136e10106038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e010108040321019b05023c0425030036da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e0601039931ae01c0300f09010a0c41020a0c0101b70a260a0e050231c2027701051c1d11080301b70a300707050234c90f053408010605080101c030080703022407000180010132b801037131b1086f0401270414180a66060133ac5f0202400848030232b80103432eac03b3030333ae283740210500,416) else (0x1f81731fa28082f0828080230a303bb4f030333eb40020330100202019d32e0020432914f37030303cb010433de4f0709080501029033cd0702104811162819070b01100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b147040431c401c3350a1e050231c401f1070c1c050233840e0a161a050a096009013488010434aa073119215f060133c6225e030101f80105020703023c05015a33a026182f1029070101f8072103020903021c20050132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0133977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c04280600,462)) else (if page<24 then (0x3381010332910180060c040271329b018003032e2ff503957c0408022c080032f5010402010320010231d8010502160a03023801f80708190101ae070101e301f62fd901f818070722018f09010180010131d7010502203f6f040120172f680401203e120302200e31070a5e06012e2d34b103032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c0301019d172ed41b02bb01800a07021c380b012d35b8020301e334de02033486010333d7018702030101b5019c2f8502db10064a27090335b1010403970104039309020308200202021e0202041c020234a9018609051b050201b432ee1010018711060236d30c20030101e334d70703021c1f070108100201020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a08290700,408) else (if page<25 then (0x2d01b3019d30e101f00f091801150a0b0135ad023c7f030606020180403f03020408070135aa080801b0040335ad023c030435aa0818217f0503018041023c04030e0901090e0f0a07300900018001010e0240030102083803011001030220020208182003013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070135ad023c7f0908012f08003390010232d301024332d102024332cf0180030134ab040f0301338a01044532c70878082e0600018001010c0440030110010304083803011001030420200301400102041002010e010132c901800903013c0102301002020c040201022d020032d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f0918200501019d32900401830e0501019d3390020432fa02080b040131fb430c3a070406013490010201cb2ed803ad70040232cf40200303338f081863040234b20103019d33970c022c0500,383) else (0x28e31d3102f2307020c30090230a303a34d1a1005014004020202020c030133ac0104019d3291020431fb186e03023291183737040235b20816324e20060233c40104019d32a90204329367020333c6184f0303019d32e0020432ca300709040140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c040302bd019d31d00818210a01860801018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d0109060301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f0903150602019d31c11e0a300807190a25110b0232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f091803061708012c33a30847100850070201811e21030301f72fa002b8080f410709103f0a022f85028b01a818013e060201e331ba1f4804040b1509081f0b0201ff030607110f060202bc32ee0818214f28070330e601802f14040811070101f730e1019f0838110f092e0a300b00,573))))) else (if page<30 then (if page<28 then (if page<27 then (0x2b803152a1705043c0707090712060201f72fab02a50711270a0f10110a0201b718260a040401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101ff111020040102f33b010701090601090f2714160d01010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b00018001014201014001010a010103d6010303d3010303cb040333040001804f20030501805f1009060105320800018001012fa002ba3505050e096f080133c4185f03012ee902e73f1809071256080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303a3020418181f030233c6221540040110043c03011008020202060202040438030133ae010431b7184d030230a303bb1f162a050102d231da350505174827080110200202021e20030103907317030103907a020203d931e14867040230a303a32245040201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b050333de0104019d2f8603bb1f0403103010310400,487) else (0x40010308047c030140100202040c70030108200202041c600301071a210707234f0701081030030108200202101020030101fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe0118090f050301fe011117081107070135a4020b013604060130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b020232850102338705018003017132c3040878050133b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101b5080437040501c335060121050201c0380601051c0602019d309b01b706381b0603318801c03818040331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e310707031007026b01f50a0e03010f60080102cb3f0a070703060307090308102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d1251360700,490)) else (if page<29 then (0x1fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612110701028101fe01092f09060134c901021f02011a033e0900018001015a329104104005013801012d2fb002b0241d07185008023c0402014002023d040035af7c06030401fc0303060830060101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc031113041906012eef028b018523183f060201ff110b050714053c0800348301012f850102432eac049003010180010130a303ad026104012eef02ea401056050102bb2eef02eb01802505016a021405040135a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e050101807c03030301807e020401fc02012120050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e670804010439020032c401800f10021f30070131b8018008391f050103f17130cd3c1818103f09380a0003af010238080180370400,496) else (0x19d3291020231fb0180020131b7057b030133ac067a030101c03f020601df20030204087007013302d8272304023c0e020232fd400869040101c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f090201fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133cb01032f6f32af08040202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f9262002180f070207110e0217071f0a51090133ae181008500501221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0201b40101f62ecf02df290711480901019d31d1180e200a07091801470b011f071909082a060240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b07010565021440050001800101040c300301019d329b096c040230a103a202660402023e023f040001fe01050408050201fe010c05303e0600,550))) else (if page<32 then (if page<31 then (0x80102042002010f0c041104012d595b31a501d7091051080331a701cf0809110a463208022001020801020410020110100202100c020218080202080404030101e01008040345060044019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e010080703024407002f01880201038a0180020133cf08486704016057020101f72fa002b8274a0502319702b807180831060401f731d82729080f0a460801028f33c90e6f4005015b34b60864023e060102023c030102bd019e32a810081f060235ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070135ab027b030335d80677030332ad18039a4b200502021e0202041c02021010020232f330660520050101b630a102db180f30060332ed0206510f391f070101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a0501318a01800838170501318a0180082f040334cc03190c040201ff110b050714060103880c11030d130601029001cb31d8071112022c0f0a2609080f0e0135af0197020401ff180414040201ff0903150f0c06012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303018830cf02db183f39180741090033ac0102338301022f32ff0180400400,503) else (0x10010308080803012001031002060301200103100404490400018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b2103021b10116f040135c1010301b530bd02c7030332f41002032f34b0084061050131c601b31b270960060132f91b3203021b10225e04013393010432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e070231dc01e107031e40060101b530bd02d8082722060231a701e00e0a371206025a31a501d02008190e21013f0a0101b434a20f190f121e09090902340c0140370228040101f80105020703021c050103ac318559082f19060101b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b2408011020450300,430)) else (if page<33 then (0x2c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301f00c03030638060201f1030c15080403050c30400b013201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a1404012d33ba100183040233fa010433cd027e03022c33a327384b024c07000180010101f00c03030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020332f5010431d90801870302019d31d9503f040234aa50221d04022d35b0020333fe010333cf010432f50187020335b101040393010434a9060180010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101e301f6328029040301e301f6329019500f060108020e03010804020233e9630c19030c06012f03d731b5313f050201e32c339b1f070a37133509021b02cc02018c04031b02d1018903031b03cc020c04031b03d1092004021b02d1019903032d31ab01f0010e09384f080333c80e0109382a2507031b03cc021c040332c51b03cd021b0503101008490400,493) else (if page<34 then (0x1f00f0302041806010180601f0302040850080003af010210100180030120404003010e0220030110010302081803011e02100301020808030110100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070131f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e01050438060202a6100e060407050428100a0202af10040b093503400801018633a320080711080722090201e0100e014602394e0800039a01021c01030c040180030120010310087803011040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c0410030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae04012d30b502ec09200185060133fa010233d101022d33cf0180030102b510020a02010978080132ad1802e50838050232ad1802e510307506012d30b54202a40f091f0f0a640a0130e002ec2940040201e7090c0309171c45080130023e018c0311030409020d3d0c0202b510020d0918100c444c0a00,447) else (0x101002012eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c01020404020102550200349e01022d33f502022d33f301800301070c0312040101e134e411030103940104038d071110040134ef01025b33e64903032e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a0235c601035b34ed020333d710473f040331c202c419212d050303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e70180060402540600018001015b339f0204770501028009480302318c0280090f3905020280010501f010093f09050202b1070810091e02100808083f0c0110021e030102021c030110080202040418030133a3046703021b02d10189030331d501e0100f41170603100103038666091010050104a0010220020e03012004020202020c0301046810010e160a070120080202020608030101d71810030203510700,385))))))) else (if page<52 then (if page<43 then (if page<39 then (if page<37 then (if page<36 then (0x1fe010504050a095e080001800101181b02d1018d0402020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f0030130a302da40084e05012eef02ea20204605012eef03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c09011801012eac03a3102716050135af7c0f0c0a5b06002d31a803f10301349d01022d349b02022d349901800301349501042f3493067a065a06000180010138185003015b01f732b8030302d030ff60030301862f01b331f2040430a403833037080501200206030101b533a567070159060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f101103106025b349f0203180731030302f62d104104011c0101180741370a05011e020803010401011e0102060257030001e333cf01a20301349c01022d33f101800301028f33d27926040135e818361c04015a2d33cf6b040756070001800101082002011e550200,430) else (0x1ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b2d013f090131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d08010196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d01432f9701e01f030608370802019d31d008510f050202b0030418070208070401e0031c0c053006030c10090b2d07060201e01f090305330439080102a80e1109040430093709011503020401070a260a360a012708092f040201e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a011f0302043807030e28090133e71f020307020f19073a060238182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c18071209025b319702c80e113806035b33d6280f29050301a001901f090f19100f080302d131e017110f1f0a0703011e0a073705045b01f731de01102127080a090201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234b1130617210f0b26080118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0134c2010333e76d020234f0066713040132eb0e32510402319902be1811380a17070201ff03020c040233de096e02106006000180010104041803012d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe01050408105e0700,619)) else (if page<38 then (0x2650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b01030397010303930c02025d34b10c740a0264070031c20198020102ea0180020102bd019d31d33e18103707013019182f0401060209100f31080926090132ba20020132ac018018281f050102021c030102e9019d329118370502280102020e0202040c1061040034c001023497010233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd1201800401200102339501020279010101e01f020603011107030204087009011802e702316c050102e7021c100869060134a30711070302040819570a0138010321171849040132ed083803035832f6110e021719070232ed0830090403018901b532c44818081848080101e01f030204380602019a020b1109050401e01f0306040401e01f0504083040600800,397) else (0x18833d502018004015b34ba79030134af020a0274050131c21f0169040135c1010335b1010433ce1002035d31f102be094005025c31d701f00e061c200739090102ff30cf091006200a070907290b0131bb1b02ca0927103021080135ba6020030101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e0301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b20848030235b20104019d31d93003032e01e033ac0304018733cf0803040328203f0401329f01b008280e2928070131d908483609050132fa2b57030231d602d30828071040080801100404690400018001010c010133d901800903010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a000180010101e333de40440401081002010e01010801020c040803010c01020404650300,418))) else (if page<41 then (if page<40 then (0x33af01fc0d261140060133af01fc0d124421060135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a0003840102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a204605017c02027b04001b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34bb027104012e35a2670301349e01032f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b1094037720500018001012e01b42eef02bb170719490a150a0135ad027b10040131a802a50302050e640f080102020c710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018934af020180700500,398) else (0x1af121f03052f8501bb01c0031d0505018d0401cb040d0505019d30c101c0030c070a07056a01e13f090406019d2f8602cb260a0f070208100f0b030401dc010f0405019d30c10401d20a040c040b090301c8070a160a15060402ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca2117190404029f3807050418080509090212200601060b060302b61e1221040402b6102e03052d34b9220f070713080609020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b010103970101028d31ba071110050333c707110e0220060233c7070819011f32070135aa01020c0918202a08012eef039d022604012eef02da400804023386270406070723070102cb26190908101a07011c110803052d34da120707090f0b080101c020100f09050101c020100f040201c02018030301c030020401e010080703050132f5111028040432fc0a2e0208072102018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad01807c0400,498)) else (if page<42 then (0x602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e010060501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0020731ff01d010100803060401e01009020441060231a701e010030602be0a0e020b04033e080201990711100f0504018934a10e0109100b0411300a0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072128040407050c0e021e0a0704019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e020630a901b7280f0208072108022f8501b301c0172805030199070729111f060302be0a07091e0a071008035b32af019f1f3a050402ac07180238050401b70a020501c00137030401cf0108019f1802201805045b32af01b707231707070301c038010604030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b516a018f10303008032f851a02e10f111f0603018d01c003130a07021608032f851a02e1200405019f221f100f090101870800,510) else (0x34a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b707110711050431df0910080730060332900104380104280103201d020402cb0c190522050331cf030e1008021e011e090301af121f17040302ac2237030402d90820030509100f1108100604572c02019e090b1005090e110b05453e0201a01807110e030e0a0502e1200709070503100f39030412200703040b1d100106050302d90804200c040307030819010e0f1f060432fb11060a16110e070401830201be140c030e090502080a0c012001d00f09010714051720090b0138010220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0103080705040705030208090101bd031d0a18050301c02007170111060201af1819100404330c0a0e090f06032f8502d9220315080a060806200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af181910040401102908070906041c140c0309040f07030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e010238010318010308080201870400,454)))) else (if page<47 then (if page<45 then (if page<44 then (0x20200202100102380103180802023e01031e01030602100301029e091e0108390602029e270108182106020711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f01090602060204111f050302d3061a1e0106030f080107070a1f121e06030185019f07183a050401c02018030401e10e0907040301d007021e021d02050d09012d2f2d31ff01d70910070402be0117020f050301e010090604030401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c2004035b32f901b7390f050301b709310e040301c0013703040d010901102706042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060238019f09100f050501c1010610090603052f8501bb01c304191006036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e7040311040404060e030407090f1904050a072003040a07090f0902019f1e2a030501c0200717040401a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d100404018d01d603070907030c080201b60d040f0a10050a0a01870a00,500) else (0x3e01030e0103060220030102ba050901182906022d32f901df030501af3002050a0e0208071907031f090101c0300807051d0601029d070305090107080120161a0c0102ba1509011127060201c00f110717011807010c10030503042c160801040d110e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c0708043006022d32af01c00f020f1f0702029e1e0a0e12050330c302c4111c041e06022f8502d901090738060302c910111e040333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050432a101df19030401c031020525021a0601070710080201c03807050c0d06026001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f290703019708043d040402a507113004040a0e0208071106041c0c110c180503019f301217040301b007183104041001b010030501b70107019801a618022f050401c0210e030402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e507070907050202b81f1108071f060307180a070f1a0502120901301001870300,464)) else (if page<46 then (0x1c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c03090303020401880a001002a705090106090108480a0101eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e820020234b11a17030201895a33d70f19073a07010711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102af050901211728070101b70a040c040b06030008319902d602080720060208070d0b04110603018801b629020f050331d8070109100f0f020f09024f01b0220e12050302b1070831040402b8081021090e060201a80705020a020e2808031f0208071905035b01b3019d31d10f102011080301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020501b0070109100f060534b11804020b050534b118020807050531f302b30b0a0e020b04110904030c0c092004060402d231df180208070f0208090301c107073b04040a0e0208071206047501a9172a07070707022d32f901b7390b042207013488010333d038020334aa0731030307020f1907192107012001023010020238010308082001870400,492) else (0x2b30806011f2018070201c020100807050120040401890400328101d10f1003050741080101cf14100c04030198071a030501e0100807033e060101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060101d90801060509130701432ecf02b611091e021f080231d501b3019f5904032f8501a201b0075205032f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f090711060102c9102f030d050334ff0d1241040401c03807030e05012e309902b13311070510080201c0201f030401e0180703020c060101d70910030501e007090f0335060202801116111805022fd81b2702a303050817201a0a03019101ac142803050f070201c3041910030c0602018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a09020283111e0f0109050908010801d80808080a050336080a01019f1031030501c00106020b01091820060501c31d100f040301c1021d13040401c1022d030530f92d031d030d030c08030401dc040c040b06030401af2d040c050a030601880a00,544))) else (if page<49 then (if page<48 then (0x2c3010602be010602bb010602b6010602af30020502b80a290e010918070101c02002050183019f0d1e1605051f03020408121e0704019f1e2a17010908070101920401a811071c041f020301070c0101c0031d030d0f03018e0800101002020c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040140010320010302b13c060510050304020e03010206080301043c0202201c0202300103100c020202bf0409131112050504090101c0300c030401400103200103100202018d040001e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c070008043c0301380820030108041c0301201002023808100301083802022001030818020230010310080801890400,372) else (0x20020e030102c03c03090705024001032004020201c708111c030c060101b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090133cf27043404021018020232fa0a0806020f2007032f8502f3270810050201fb04030d040240010301c0201908040202d9211707040202060202019f303003030404020202b81f021e1f0208070101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f030204380601303102010501022b010101c0300f03021c060101c0300f09040201f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060101f0100908181f060201f1181817090709070101c0201f09040231965101e00707010a06090810060207090808110201c03f020501e01f030204080190070010043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c030120200202201e0202319601f0080718050230010310100202300e02030101c020100e01018f060001b001e0100f040401b001e01e030501b001f0020601e0100e01050438070102b510290e012106014e02b20e0a080f05041820018e0b00,455)) else (if page<50 then (0x1ab110722040402d9010502d5010501e9010501c5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c03011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c09081609025b31e746019a031c09040b0f290b0132cd0103018731ca4003022020020230a1010401f72eac038a030330100202019d31e0020402c0010402b337020333ab0104019d3290020430a31a02f0070920060101f0030c091b1d1f070140021e030140041c030101ff090310251b0601319802c92718040231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d329702043281010402f7090803020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a030320200202201010030101d009100305029107090f19100f070140020e01910400,386) else (if page<51 then (0x2001030204040301201e02023808020197040002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0102a41b0601110f2107014201b607031e1a07070302aa35020502c3040216060111070201c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0102b7031807112d060201b70c020501c0031d1807050202cb2817032104030196080060010101fc03031e470501044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e3308020404020102c841020302dd010402d9010402d4010402d1010402cd380403019505000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad180403113006010402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602ad3804060e10060102a1030c190309042b080201bb14200d0309060107052b29040302cd1721070501940600,422) else (0x2ac0718030333ce0916030334bf01045b010533e6010402ab1107030333d710060140050101f807050c10050201ff030e030d3f060120023e030120043c030102a4180d0308050233cf270202340501338e18020231f302b00707181106022010020202cb09070c040202af010602a81d07080430060102ad180403112b0601202802014001020820020101f807051d2005020201023801f807111f11011e08012d319602c9010f2f060210010232ef07090f072908070202c9100f190710060101c03f0302040f060102af28020602cc041904060e0b070131ef4002022f85038a2008040102bc1d38030202cd1b1d030207031e031d180602018b01c02602171110070202b4100f19040430d60a0e021e0a0709070901400206030134a604184404024004020202d9010501e920180304050131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e018020401e5130711040202bf020407030e060201f80703020c30060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041408050201c0201f03020401980700200102080102024001970300,449)))))) else (if page<61 then (if page<56 then (if page<54 then (if page<53 then (0x1c03f020501fe0105040810019e07001c0440030101fc030c0c093f060133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202080830030140010204200201100102030c0918031d0310080102a4301d0309070601202004030160019c0328280d03070103ac02019d030001e01c03030e050201e01f020501fc0303060830060102a83c03030915060102a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101e10102041107093d08015b33ea04033b050133ec07112a040131cd0401fb04111f0826080101e01e01110f24060140010201fc030918210502040102022002010818020102de0e05110401202002023e01031e02040301202002022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402030101fc030908300502019f5d020301c0201c0201019b0600019a010001f80703021348060101895a33d7030333cf08020333d4031047040131d101f807050c050302b007070a0e050230f701f80f0b0c41060133f92002021808020233d001045b33ce1f030302b70718014001990600,423) else (0x2cd010402c8010402bd380403040140010308020201a5040002ad030c1804030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a8080403212006011302a4020308040e1112130a0102b8050307170a130d080102b81138030301c0012f01070705070101c0300807030201a4070035b752020120023e030102023c030120100202040c3003012f850104432eac02ea030320202001a104006b46019a01021c090816090202ab0830071a0501018b01c31c2003060602018b01c03f060318060102d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f05040503018b01ff0603040302b1211e070208060201c11e2005050710070121171803024e01fd3f05130502018b01c31c2011070901a008001e02400301200103020838030102a20d130b35050120010302100202080830030101e0050217012806013e0220030103901c02014001030208180301018b01c03f050408110701401002020808100301019d329002130d0501202002019f040001e01e01050438060101e01e01050c050201e01f050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c10019e0700,460)) else (if page<55 then (0x2e308d02c91f040307240c03032e32cc1804020b06032d31fc02cd030502bd10080719050201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a07070801010e09181908060240020603014004020201c001300703040601072d01f00f0504012d0e0301a90b005b5b32f5232c050101f008020401f5030721040201f80703021c20060101c030050a09050101c0300f03020401a8070002400201380810030140010210010202080201380802020806020202e30e0302040101b709300e040201c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102a3030e1028050302c91f19030302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f804032004011801011401010e010102b82b0c090401400102380102040802013c01020404020102bf010302b4450301a50400,404) else (0x2e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010840040110010308023e030110010308043c030102bf0809073005012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040231d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020331e8010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102bc080403211b06010830020218200202211718030130be02c0280f11050133b301024001020810020102b007070a0707022008020804030d0b04110f080102b007071a21050202c9031c0303080403180412060202b1060502310a060202b1070831090502020e020132cd01036f31e002032f851a02c0400402019d31e0020402bb010402ac370203019d3290020402e307090801a90500,396))) else (if page<58 then (if page<57 then (0x1c107070121050413029d0e01091806042d01f00f09011703070302a40f09190213060232862d01f00e01091b040f0a0a0102b31020090801b006000e0240030110010302083803011001030220020208182003013001023e021003010c010140010302080803013e01020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040801ae07006f32d202010c0440030101fc0303150402100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c010201ff0418052b05020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a0334100601019d3290020402e002080b04011a02b1112e050408040801339001026f32a302022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea0c0201ac0400,391) else (0x2b007120f0f12060102a60e0901210f060101fb04030e270a0601083802023e0208030101fe0105011b05030501050c07032007080132a701fd02060635010408014001020802020101f80711040c20060202b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f80711102001b606004201014001012501f8070315072707010a010102f7010302f2010302ee010302eb010302e3040301b3040010023e030102023c03011008380301041c20030140020e030102020c03010201fd020403053302010a0a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f906050517050201f00f0309150502070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d01090714080202b0010732b301f00e010919060301ff05040118050301f007080c16050301e331d701f00f091801021d090101f00f0a18061906012801c80f090304090f03160a01030c0903090c0c14080101090503060a0e120e0901030c0903090c140c080101a90e01090714130a01b00900,489)) else (if page<59 then (0x2501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c050233b2010532ab010531cf01f80d1b040202a5070204319902b10608040332a601fd0c031905022d2f2d31cf01f807060431d101f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c050201e80810090402042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060101f807031e031d0601319702b026030502b0071f0202021c070101f807062a040201f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b107210f1201b70700,482) else (if page<60 then (0x8180202101020030101ff040d030301fc030908101b060101fb04031e040201fb04111004025b31cf01f906110e021701c1090001ff0302040830060101ff03020418050201ff03020c102001c0070002043c030102f00102020802020404380301040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe01090810200601010501030e0a061a01be090004023e0301380101021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1101bc0700338301012f85010201f70103432eac0390030101fc0102110729060201fc01022107190101bb08002d2ff40391030101f903031e23050101fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a02033901b80800,462) else (0x1ff030510180501101002021808020233d001045b33ce1f030302b7010502ac010502a407180110050120020e030120040c03011b02cc020c2005021b02d119030310100202100808030120010310020603012001031004020202020401c9040001f0080703021c060101e005130711050101e0100f03020401c8070001f806013004011001020220020120010208010202100201100e0202080602030101e01002043201c607210208060101c7090002fe0703040a0709010701090b0101b001e0100e010504070101d709030d0b040301c608000801020420020108010204100201181b02d1290c0501100802021c0408030101e00711030201e010080704012002060301100c0202180103080103040404030101e0100c030201db1d020301e018020301f0080403040108020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c2001c10400,366))))) else (if page<65 then (if page<63 then (if page<62 then (0x2ab18040201d405000390010210021e03011004020202021c03010206020204041803011b02d1091010050103a0010220020e03012004020202020c01d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e021003012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f06012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101e01c0303060801cc0700101004030101f00c03030101f00e0101cb040001895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b34b00203015a33d6030331e0010308010302be010820040110021e030110041c01c90400,369) else (0x18934af020302be010302ba010302b7010302b3010302ab0c0201e40400020602020404180301020e020208081001e1040031c219020101ff030204081001e0070002041c03010208020204041803010390100201021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e0301020e10030120020201dd040001fc03030e1005010102030408020e0201dc090001db010030f201fd07030e070701da080008021e0301081010030133d001045b33ce18030302a40711070101d9060001f807030e10050101e1030301110c0401d8080006022003011c0101021010030101f8071101060a06011801021e020803011e010218080202060201d703002d33f3020101f806011110050102b7041b0401d60500080102042002011e01011c040803011c0102040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af18040201d40500,372)) else (if page<64 then (0x34ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c030104040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b707010801e9050006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010233cf12020234b10c0201e40400,314) else (0x35ae010101f0010101eb010101e8010101e4010101df010101db02a9020001ea010101e6010101e1010101de02a7020001f4010101ef010101e302a1020035b8010101ed010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d020002020401f9040035b00101358701012d358502012f358301f80300,285))) else (if page<67 then (if page<66 then (0x19c0101019702ed020001af010101a8010101a402e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001ca010101c6010101c1010101be02c7020001d002c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020035a0010101ce02b7020001d7010101d302b10200,288) else (0x7b03a1020001920101018e010101890101018501017e039f02000194010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c01010187010101830399020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019701010194038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb0200019102f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200,283)) else (if page<68 then (0x5401014c01014703d902005f01015c01015801015303d102006101015e01015501014e03cf02006301015c01015701015403cd02006501015901015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a01017e01017603a7020001900101018c0101018303a10200,230) else (if page<69 then (0x2701012301011b048102003101012d01012901012501011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901013501012e01012603f702003f01013b01013801013301012f01012b03f102004101013d01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005703d90200,220) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200018701012b36a102002b35f702005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c9020002a701022d712f8504cb040004ca01002f04810200,198)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4459 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4459, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1961,0x1ac711803e01e20d9068824410e041,67,0x35087678a2b11fc28245008fc10a221e683cc8a0c156a347068d8d0e099c14146180c09185c30b01838cbc0a9042c03d490c7218c2b80672019f11c01eb48a5115522b01eb844b8ffd20ac41e8884913722780e08540087018e604ac4240c360f56454c8a687aa22ba3ffc4aa8c74000a40b88b50ffe22b43e9c6861141⟩,
⟨3791,0xd63e7441f00f106403001740a104c824410e010,20,0x21902b8067210b202ec30c0189914a22aa45608ae80051ffa3ffc81f916a1ffc45687d39141⟩,
⟨4459,0x36f9b2107903c41b00a90500264122087,4,0x16222b806720fa7⟩,
⟨415,0xd6388c01f00f1068824410e041,35,0x2048243019f02ec45ac7678ab60f5225544240c74186c1eb48aa87ab000a3ff47f7103f20ac45a87ff115a0704454c3fa114d0f5445608ae8fff0f5c11b06861141⟩,
⟨1961,0x1ac711803e01e20d8068821c09a041,63,0x3d6c6890c831f24283050085090a2613404630f8415f62e5864e04a308e004ac8a38897205c41e88b50ffe226e239053490c70a902e748648a5d19c820504aa8a5415080cb06fb01b90f5a00147fe915a18423fb83d588f10648067c1c1114a22aa1fd08a687aa22b045747ff87ae1a183e9c2361141⟩,
⟨2066,0xd63e7444fc1fc0f803e01e20d805d02c01520870408184098041,30,0x7788e2216403f047020e731faa38e441b0a09140239343cd0799141845548ac0ffe19c81eac6fb0ffd22b421208a9914d22ba3ffc7d39141⟩,
⟨1961,0xd6388c01f00f106c034410e041,54,0x25888a308e0144828184c110243da0679882c10901ea440a09550a9029505ce889720f445a87ff1122226e454c3fa114d184223c4192114a219229746fb0ffd22b43390196115507042a100dc819f0f5c1eb43d5115822ba00143d58fee1ffe11b06861141⟩,
⟨2066,0xd916b1f2ee16007002000c2058028013c092020,14,0x25888a308e0144828184c111e245288aa915822ba11b06861141⟩,
⟨2848,0xd6388c01f00f1068821c098041,58,0x5f90b4d1452386c7e08e041ce63f5471c883614122804726879a0f3228304090f6819e620b042408971fdc41e88b50ffe2244454c3fa114d18420c906720a8406580e086fb01b90f5c1eb43d500051ffa45684700cfc0f5614ac4a787a9033e45288aa915822ba3ffc8a08fa7⟩,
⟨2136,0xd7a6b1c46021d08003fc1fa0f807883801b20d106402c015209d048021c0ba04d,26,0x59e0ef2184830747268e261dba3f5459f8d3a1f1c3f0445a085810a623f87ff10fc224444dc6fb0ffd1ffe45684a78d33⟩,
⟨2136,0xd6388c01f00f1068821c102041,71,0x2a886cd0fce10d63d347cc0b711c9c3dac7aa88c610e0134026709040a2221605048a010f341e64506089720f443c087c112222a6453447208f1218c29746fb0ffd19c80cb054201b90f5c1eb43d50fee11c033f03d5852b08e0128c0958b20129e1ea4002902e22d43ff88ad0324033e0e088a3914a22aa45608ae8fff1f4e34302361141⟩,
⟨415,0x6b1c4600f8078834410e041,33,0x4d010aa1450289085808e004ac590052b19f8253c47007a90648067c8a5115522b045747ff87ab000a225c817107a22d43ff88ad038208d834308a08fa7⟩,
⟨360,0x1ac711803e01a2087040016009a041,50,0x4ba019e0f8e228c43804860f602acc33906810d4205a03d7889722cc3ff482b108622d43ff88a989c222b420945270ce419f63fb854207ac064e34240cf83820f5645288aa81850fe845343d5115822ba3ffc3d7000508d834308a08fa7⟩,
⟨360,0x1ac711803e01a2091043820009a041,63,0x153c2af08b415aa2c5459f06e8140239cc37388e41e1a06384f7848a090c121038c0a5410e03da033906a1156c31c83240c36000a225c8b30ffd22d43ff887291531384456841287f4229a1ea83d70ce415082c441938382229445548ac115d19f634243d58fee1ffe1eb00cf81681f4e45042360d0c⟩,
⟨360,0xd6388c01f00d1043820009a041,32,0x12ee18d430006550cb01c7c341032402d045288aa889722cc3ff48430382104a1fd08a687aa22b045747ff87ae02c445a87ff00051384067c8ad1141⟩,
⟨398,0x358f9d10d403e01700a9052022010e07103401980b404d,15,0x23585d208a3167e06784c58974000a45987fe8fff22d43ff88ad1141⟩,
⟨360,0x6b1c4600f8068821c09a041,72,0x1de42be05fc0aa115f23e146930f8f1a7a309476e8edf1dac38847e8897b12fe063870d8d820c1c453c38a88f10e3e0c906108a090c901e803d10680141805a00b1000522cc3ff48b50ffe21f844dc8a989c222b420943fa114d0f541eb86720a84162242ac85d10aa16200c9c1c1114a22aa45608ae8fee1ffe1eb067d8d09033e1eac7d39141⟩,
⟨360,0x358e23007c034410e041,62,0x5e58d3317de3278686891b1f1635587cc8a0912761e803d10a0c0c7e1c7c341032418423d60638082c109005a085b90b0215642a85880ce4064e33ec4ae88250f5834244e1019f0fe8454c8a687aa0704443c8a5115522b045743d587ae112e3fb88b30ffd1ffe42188b50ffe22b43e9c6861141⟩,
⟨398,0x6b1c4620f805d02a4132071,9,0xcce19a0253c684895d13a242d46860fa7⟩,
⟨415,0x358f9d111883e01a20c8060026410e04c,21,0xa5a1b8837d84e1018e150833900dc8c21186c21208a9914d22aa45608ae800522b43ff47ff90cb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨898,0xdbe6c873a023107882a4132087,12,0x167a2ea07018dc51bec2d205420ce422cc432c7699141⟩,
⟨1961,0xd63e7401f00d10540130082005,30,0xa58202017e0d343398073064830d8416084802ee1eb48aa915822ba1eac3d7089722cc3ff47ff9015207e45a87ff115a0e4045148a31141⟩,
⟨415,0x358e0f8068821c098041,15,0x27081c1018e0f523b4c0cf87ad0f561eb8002915a1ffa3ffc0b41141⟩,
⟨398,0x358e23107c03c0174041,5,0x18e0f5827083d5915a⟩,
⟨124,0xdeb83e01500500268104022005,2,0x42007c⟩,
⟨124,0x358f9d007c034410e041,20,0xf500ca0192007c070406388a28ed3228c1eac00288971ffa3ffc8b50ffe22b405a00cf9141⟩,
⟨415,0x1ac7ce883e01e20d10640300150005,27,0x1804aa8268090c31d02d40176133c06e48aa889722cc3ff481f905622d43ff88ad07f4229a45608ae8fff22820a882360d0c⟩,
⟨415,0x358f9d10d403e01e20d10640300132087,15,0x29686e20c2115c037d85420ce4033e45548ac115d000a45687fe8fff⟩,
⟨124,0x1ac707c034410e041,14,0x6110ab619f60638684819f00f8432c0b407ad0f561eb87d39141⟩,
⟨360,0x1a9a07c02400a0041,11,0x40548b503801ffc0c9061407ae228a45188a69153⟩,
⟨384,0x36420f8078034410e041,70,0x6390f681a1e27f076d0c9e0f3e1e803d10a0c030018f47e686e81e581b9873987431b522fb056c0c3209562fa0252018116f42e1460510c914b042b484f10a6226e44508828b9f161433386720c3302ca253c825103f0d3a25748b509c21ffc1eb43d70005228c3b387698a8006500e800b40897229a454c8ab807c0f5634308a08fa7⟩,
⟨415,0x1b20d3608c03500f807803841900c00548264122087,50,0x65b0ef21a3038947c38bf5193c32107e68d0d17d83cb05ef831e1b442cf46d48b4315fc436085910bb16f4399873990ab21542e905850c0a149c16645880c3318aa33902fa0ece1da62a0019403a0229a3fc86c9111419fa34307d39141⟩,
⟨1960,0x2300d404a01f00f0070834410e041,19,0x19d80b2819f19fa25943d687ab0f5c0014390114d22a605a08ab807c112e06008a08fa7⟩,
⟨328,0xdbe69b02500f00540124082005,6,0xa406760b541c808a69141⟩,
⟨1960,0x1bd7dd588c03500f8078034410e041,59,0xefc0c309fc18de229026a83c210e421cc3e487d20d461f1c4c686e80e8636a42bc86e61ce62e902cc818c134831544e408160a5c25744ad07a80f5a3b4c479114d15003648821904a20ac33903d585a10be8052081f89d313cc3fc80c007f60f5c00140b4089722a6455c03e1141⟩,
⟨1961,0x37ae2210e806603200f807803801b20d106602c810e041,43,0x3e1c7c7041919082e545f30c9c16f4129054f012b1e542128235114615000ca01d0114d1b2440b867207ab0b4217d00a4103f13a627987f901800fec1eb80028168112e454c8ab807c129e3e9c8a08d0c⟩,
⟨1960,0xdebeeac4600f8078034410e041,46,0x64e0d0d15322a685c287a91ccc2ab867d10ae215042c058890ca218e43183d4110021f83b4c5400328074045346c90ce40f5616842fa0148207e274c4f30ff203001fd83d7000502d0225c8a9915700f83e9c6861141⟩,
⟨1961,0x1ac611884701520a404c824410e041,30,0x2520c9c02562e544250afe170a253c5d20c0a199c432c85490af000a45187670ed315000ca01d0114d19c816842fa115322ae34307d39141⟩,
⟨1960,0x37ae0f8078034410e041,32,0x33e2c444ad094f12ba273080007a80f52052081f902e0f5a00143fb07ae06500e800b40897229a454c8ab807c0f5636484e989e61fe406007d39141⟩,
⟨415,0xd9069b01f00f007083601900c00548264122087,11,0x67c6670b111da60ca01d0114d1fe434307d39141⟩,
⟨357,0xf8078034410e041,46,0x2a9085b117225e4452024900a8013882a013704d040f481d05aa02ca067c0c2884a10e431c0639095a129e1a744ae89cc22c62688800116a0f5006003d687ab000a1fd83d708f2229a454c0b4115700f8225c1511141⟩,
⟨372,0xd3603e01c00c00540180092005,6,0x48581741ffe1c808a69141⟩,
⟨384,0x1a6c07c03c41a20910398104060029012008003e008,15,0x188011604e0209440fc264916a0dce3ff84f589e613b41eb42e49141⟩,
⟨384,0x69b01f00f106882a012204f0268124082005,45,0x80d029a228082a05d105c00f7481f103d20720bcc1e605660458188027004c90dce27ac388079a0f3225808449030208c09140c0049b007c14b80ba013704d0172433b05aa0f5a225c4790720229a31d08a082a2⟩,
⟨989,0x13305801f00d1043818408201c,62,0x6420be61ccc3e385bd0a45218e431845b0a9914d231544730d9213763ff8429879b0a2213044790c7413a23da029704ce093632702520a62150033904700ccd1fd831d8632018010e431cc4250c7102ca1fd83d7000506500e800b408970f563b4c8a21145228c45348a9915700f834308a08fa7⟩,
⟨989,0x9981f00d1043818408201c,56,0x1f1c3e1c6420be6083239985bd0b95148a431c8630a9914d231546c909bb1ffc45a883d03dd14c433347f60c7608d43b4c8a2114515000ca01d00c6413a233900c0087218e62128638816502d0225c3fb07ae000a32702521146229a454c8ab807c0f563e9c6861141⟩,
⟨989,0x1f00d1043818408201c,42,0xed8f2118143f5c7ce90c9175242b48738aeb167c2c1473983dd1938129000411461d9c3b4c5400328074045346320ce4030021c8639884a18e205940b408970fec1eb88a9915700f800143d59141⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨989,0xf8068821c0c2041,71,0x38986948a00147232786528ca80f381e6484f0b95226e441486305041618296052e0b0d18aa20587f902bd13763ff883a905e20ae45a857c9029205640a081704bf095e022809584a5096e0f7429710031da623c854003280740453463a0c6413a20614672018010e431cc4250c7102ca05a044b87f60f5c454c8ab807c000a1eac7d39141⟩,
⟨124,0x7c034410e041,32,0x199a25504a783dd030021c84250c6418e631c463a016506500e800b41144228a3b4c8a3114d0fec454c8ab807c112e3ffc3d587ae000a34307d39141⟩,
⟨357,0xd806802e81600a90500264122087,4,0x157a2c286860fa7⟩,
⟨384,0x7c03c41a00a904c824410e060,12,0x22a6455c55389551862059455b094f18a23e9c6861141⟩,
⟨989,0x3e01e20a9050824410e041,44,0x1faa282472b879a14183f0426f0ab5223e412835d10cb219045a83450ab61a3434706fb0ae01ffc3b3c8ad11571fea454c7fe114d065015203d6915522b045747ff87ae19c80e80628818000f81eac8a08d0c⟩,
⟨1284,0x3e01e20bb054824410e041,48,0x1418137862d104a09cc45a87ff0be822b41ba084f0a9022ae1ae85860a5c22a63cac6f7114d0a6c1a2855b04961a3434707698e180f5a45548ac115d1ffe1eb86720a8412ca06008801122155a0f743d58c5100f84504686046c⟩,
⟨384,0x1f00f1054824410e041,15,0x2c306f70abd02ca141055683dd12ca060062887ab00f834307d39141⟩,
⟨989,0x8941f00f107003641900b00548280132087,3,0x3cac58710fe⟩,
⟨1284,0x1f00f306c82c01520a0048021c0c2041,15,0x39cc4028b0502d01fd888011571e563fb87f60fff0f561eb84b29141⟩,
⟨1334,0x36420f807903c41d20a9,7,0x27784e98def1be237d88b39002⟩,
⟨1722,0x1b7d07c02400c2041,11,0xe2419201680fec45148ab91461ffa3ff07ff87ae⟩,
⟨1960,0x1a9a07c02400c2041,9,0x1145064845181c4914d02d01fd88a987ae⟩,
⟨1962,0x44822107c03c41d00e506c82c01520870308144092041,58,0x960501094622d03180d2f1e3218847020db61c6a3bdc504914c1ca8395450608e40e2a45187b18e3c11e21c7c8a2884810e00c903fd07fc07121eb48a3800500f833903d58c21209445a87ff0c2812ca14ac8a5115522b045747ff91570f500600470111f227c360c7d39141⟩,
⟨1968,0xd916b1f2ee07f030817c0ba05a,11,0x12c44518470119813488a5115522b045742360d0c⟩,
⟨2136,0x6eaf645a9bcbb87c01e20e8072834016008003081600a0020,17,0xa0110ae3f384240f631caa28243d805140a2445748ab851012ca41e88b51141⟩,
⟨2713,0x37561f007883a01ca0d005802040c2041,5,0xfce140239583cc8a0c⟩,
⟨2733,0x8c044822107c03c41d00e506c82c01520870338184092041,41,0xf8e0f8222d042407b9030a095003002650648216028908e40a201ea8002905620f445a84b2852b229445548ac115d1ffe459835d11570f5023806c18a99223e3ff8614018000f80a887d39141⟩,
⟨2733,0x1f00f107303641600a9050021c0c2041,55,0x1b9452284dc017c0db819211450e404518767114d11c81fd02408aad1532262c7df000500f840b8825107a22d43ff8295914a22aa45608ae8fff22cc1ae88ab87a811c0447c1ee89650f5c296061090c714ba3390586853618502a103d58504030045047d3846c⟩,
⟨2734,0x6eaf5e9ac7d3607c03300f107403401740b005002641100870308104040011,12,0x148a1b9405f06e8228c0dfc767114d000a40b88b51141⟩,
⟨2106,0x3e01e20d905802a41400870400184082011,65,0x83a1eca0b685008f0e002c0efc07508c210aa230c45188fe0f9a1450289024f04ca0e240c387f4155c2390240807c20ac41e88b50ffe0a5645288aa915822ba3ffc8ab87a811c043c888f83dd12ca1eb852c0a84184233908728b0d0a6c14103d5813b12f63f2855691660d7430a00c0000505443e9c2361141⟩,
⟨2734,0x37561f007883a01ce0d005802040c2041,5,0xfd51412395c3cd0a0c⟩,
⟨1285,0xd916a6f4da23010e87c02c010007903c41d00e707003401900ba05802000b0020,9,0x50510e022584240f6f1c7c395c8ae9157⟩,
⟨2066,0x3645ac7cbb858010006102c013c092020,4,0x10241ff04b29141⟩,
⟨989,0xf807883641600a9050021c0c2041,59,0x21b454f8fb2172a3bdc6530fe21f08394c7cc0b721ede2cf043808120a0a1fd08a69146228a0c9041d0aae167e2ab48630a5d14b02c3429b0504227c447c87b03dd11c01eb43d7007c19c82a103d58c2120f445a87ff0c2812ca14ac8a5115522b045747ff91570f5006007d39141⟩,
⟨989,0x7c03c41600a9050021c0c2041,13,0xa5816100f746720a840f5630847fa8df60d7430a00c00fa7⟩,
⟨989,0x3e01e20a9050021c0c2041,35,0x2bec5ca88c6017c23908a3032c11e0371046b03dd000a40b88b50ffe0a5645288aa915822ba3ffc8ab87a814d237d86140ff50d742a10610818019c81eac7d39141⟩,
⟨1284,0x7c03c41620a90480184082005,38,0xe9904e049e095005d817204ca0e240c308d90fe81c80451832c0b5e23c06e208d60d421eb800405f41842405482b116a1ffc30a0295914a22aa45608ae8fff22ae1ea08a082a2⟩,
⟨1285,0x3757b4ece807c01e20e806802c012006102c01580aa0490208080022005,24,0x982126c55701d30104262c8270016049e095009d018602e409941c480081850415883d116a12ca1c808a082a2⟩,
⟨1285,0x19d007c03c41520870308158082011,61,0x83f09ea34445f200d109482120096019d0e0e45381b7037f1d9c1fd028288e0172c2bec46308a30f5a1eb803e116614d20f7452d8c210e4002f847208f2205c45a87ff11570f504518295914a22aa45608ae8fff219429741c10ce41bec30a0282000515081eac7fa86ba03003e9c6861141⟩,
⟨2106,0x1babd646a6f4d99fc0f803c41d00d005801840a20410180080022005,9,0xd109ea2120438038e07201eb48b51141⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨174,0x1a6cce803e01e20a90438184082011,59,0x396879481b403aa1b1025b82fd097e126c04780ae10742cf857d03840dca13d0374114e06dc0dfc76707ae001001f02fa101522d43ff84b2852b229445548ac115d1ffe1ea01ee8a5b18424518390112621a2431852e838219c837d86140504000a2a103d58ff50d7406006861141⟩,
⟨895,0x6b235379d0118087428011007903c41d00d005802400c204902080c0022005,18,0x5060e3e09e2212001486410f5a3084295914a22aa45608a29146071209941511141⟩,
⟨2106,0x6f5f5e9ac7ce8043810006102c015c0a002e0100044010005,12,0x3de02080e1049b09a014501a30008202a41e84b29141⟩,
⟨174,0xce803e01e20a90438184082011,50,0x7df0aae153220e8805029706c20d8c1bf8265071223643fa00ae0a0a431852e88e407041c8047907ae00f84054825116a1ffc14ac8a5115522b045747ff91570f503fd452d8504000a2a106fb06ba185030840c00ce40f560a887d39141⟩,
⟨895,0x6eac4601f007903c41d00d005802040c2041,3,0x3ef85570a99⟩,
⟨1285,0x6d3b6439d107c02000c204101d8080022005,37,0x8d03de093c17e07cf10681b9c04a06e8078613f028a013a11b2122824307ad22aa4054825105620f445a87ff0965071209943fa114d22b045747ff87ae228211b068602a2⟩,
⟨174,0x3e01e20a90438184082011,44,0xc000bd804184f103ea023c1b6850506fe09941c490cb0fe829688a680ae0f5a1eb803e1015209445a87ff052b229445548ac115d1ffe45987fa8a5b0a0800145420df60d7430a0610818019c81eac1511141⟩,
⟨1285,0x11808003e010107c03c41d00e7070034019e0c005b82c014c087,5,0xef71fc43a387298b3c⟩,
⟨1962,0x7c03c41520870308144082039,64,0x1c66350068b0e541caa1b0c7b187aa1f7c141459f07080dd01eb44b290c72190435c89f90c910e020481bf8a5b0648236418b91570a5645288aa907a22d43ff871f08480ff41fd08a691580f5c1ea08ae8fff218c3fd48658a5a065002b81ee8df60d7430a05420ce40f5614100028c21030001f06861141⟩,
⟨2106,0x69033a397711088003e014008083e01e20e807283801a00cf06682e81600a90400104070020,21,0x4ab0946136c69786211c0838d477b8e541caa3d8c6c187ad228e45288aa915822ba3ffc8a61141⟩,
⟨1285,0x3e01e20a904381840a2041,63,0x3fec4028ef71ce63f882828e5316782cfc7df083a0f5438f842407fa0f5a41284b2871506264318863913f219221c0409037f2196296852d8a841842339028200051bec3fd435d007c06481fd046c914d06501eb818b80ae0f560f748ab852b229445548ac107a22d43ff8614115d1ffe1ea00c01141⟩,
⟨174,0x1f00f1054821c0c2041,61,0xe041c3a2a8c7a6886c1e3c394c5b90f6f16782cfc4820fbe0a282160282887010e620481bf90f521dc432c86308d90fe829688a68328062e0c900570a5b0a080f746fb0ff522ae1ea035d052b12ca45288aa915822ba3ffc3d7000500f8339054207ab184241e88b50ffe185006007d39141⟩,
⟨209,0x358c1f007c03c41d00b0050824010e041,27,0x13d4068887210940e201c3836e229c0ca03900ece229a05a03fb115322ae1eb43d587ae000a01f0610916a1ffc30a02a41141⟩,
⟨360,0x7c03c81e20e805802a410e041,18,0x85a8a5419a0255c0688b081ffe253c0570a5814b62a10610818019c81eac6860fa7⟩,
⟨209,0x3e01e20e805802a410e041,17,0xb9f01a23ff07f70ff502d0296c52c0fff19c82a103d58c210300253c0571141⟩,
⟨360,0x1babd3667403fc1fc07d03d81e80f1060010406e011,2,0x374037e⟩,
⟨209,0x1f00f105802a410e041,29,0x168227244d036b83241614454c8a28cde22ae45184aa0fec1fd63fa87fe8ffc0a6c37d806887ad1ffe1eac7ff0c280300253c0571141⟩,
⟨174,0xf807882a410e041,27,0x25548ab8cd0173e454c85a10aa0b5e370c6e10dc401a2253c0570c2103002a1067205f422aa45608ae8fff0f5645046860fa7⟩,
⟨209,0x34db9d007c02400c20560270104010005,27,0x93c0e9904e071208140b9081400101c8082b116a1ffc45680c308a322ae454c47907f422b045747ff87ae064845148a31141⟩,
⟨209,0x69b73a00f807882c410e041,54,0x270070900521cbc60d0893140224fc49480d31ed833784ab894f01a2212043804f3017e0d3419200730b4023180a588d60d421eb43d5800500f802b88a11155228a451847208f20fe845608ae8fff0f5c4054817103f209445a87ff115a22ae454c8a08fa7⟩,
⟨384,0x2800f107083701a00a004c82400c004101f00f0060020,9,0xc1a12801c2450604e009e21eb44a79141⟩,
⟨384,0x358f9d007c03c419e0cd048021c0c0041,40,0x99a12fc5048d511f5e250049f8892005206003978a011252034c66f0957129e1eac03e1015205c41288b50ffe22b401cc3d700050ce61c808aa915822ba3ffc057034d064845148a31141⟩,
⟨191,0x69b73a00f8078824010e041,36,0xaf802bc041849b056212dc1c4816a0300212043804f3017e0d340a583240ce6455400280ae0e4045148a307f422b045747ff87ae202a40fc8b50ffe22b4455c8a99141⟩,
⟨384,0x6eac33819807c03341500a004e824410e06102080c0050020,14,0x374058809cc29146168c9c0f5a45548ac115d1ffe2a003d59141⟩,
⟨894,0xb001f40c2058028010404001d,5,0x51209681e644b29141⟩,
⟨989,0xd2067f73a019e0b0050019e0a004f821c10006102c0140082030,11,0x2cd448207460dc6145027884dc0f5a25942971141⟩,
⟨989,0x6eaf4819fdce807c033c0f1076034019e0b0050027c10e06102c0140082030,9,0xf711412396c3cd0a0c07ba412883d116a⟩,
⟨1269,0x65d81fa0ec06803341600ad0520280110010,2,0x70d8320⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨331,0x34db9d007c03c419a0870308140082030,70,0x78c88b4108e12c447f02a90112160427a8a9302562a681ee8f6514020df80738aaa15f2129068681800b52052c8a2914611c8453c8a11155205c40fc83d116a1ffc45688560a36037602b83d680052244290429708140fe845608ae87ae1ffe23c88ab9153217442c085210b7214a28f819403a000f8034454007ab017e3e9c6861141⟩,
⟨384,0x69b73a00fd07c03c419a0870308104062028,74,0x27b883614183b1c76e8edc1d8216207398b95148a3e3865308b4096223f815482d00b0213d454984ab0256039c5550af9153412906868f65185a28188a2914611c823c88a7914222aa45608ae8fff205c41288b50ffe22b4455c8a990ac146c06ec05707ae0f5a001489b8a410a5c42c085210b7214a28f819403a000f8034454007ab017e45047d38d0c⟩,
⟨989,0x37afb22d63e7400fa0610280124082005,12,0x9a0126c451837e0a26064083d09650a5c20504791141⟩,
⟨77,0x1a6dce803e01e20cd04381840a0041,43,0x2aa802682681a1a0600616814b216e42c085290a4147c01f00dd80ae0f5a23c88b30ffd20ac03445400328074002fc3d58a0107ba45a83fa115822ba1eb80028fff1ffc45688ab915305443e9c6861141⟩,
⟨331,0x1b4ed6385200b40580280124052005,5,0x5c0bb009a08ad02a2⟩,
⟨384,0x6eaf645ac711803f41e20e806802c014009104702200c20580280134082020,10,0x5048508170c0dfc7f7107a22d444884b29141⟩,
⟨895,0x3645a9b0b0033010006102c014008e020,7,0x1f3446185140a2445744b29141⟩,
⟨77,0xd36e7401f00f104381840a0041,56,0x118614443e307cf10e61e6c1bf818c134806007398a451938129054f012b0f1421200268a0107ba4518817105620f445a87ff115a148242b051b032807402a0006881bb015c1eb43d58005017e01f04b2852e10281fd08ac115d0f5c3ffc479115722a645046860fa7⟩,
⟨384,0x37561f0078834019e0cd05802040c2041,8,0x1cb63dc47b28a0914021e683cc8a0c⟩,
⟨1284,0x34dd9d00a002d815008002080d805c020,7,0x135c2c405fc0f5a1c808a11141⟩,
⟨1269,0xd36e7401fa0f8078821c0c2041,63,0x2a505a00ce70a0813dc5048fe81cb638d431b8dfe09ea2a4c2558af9094834346168f6522aa06ec05707ad000a45148a30fee209445a82970a9e2160429085b90a51480060042407fa10e01ff002687f422b01eb88ae8fff2244290419403a0150002fc3d580d11ffc45688ab915300f845047d38d0c⟩,
⟨1284,0x34dd9d00a002d815008002080f006c020,6,0x2e484db0b1014103d69141⟩,
⟨77,0x69b73a00f8078821c0c2041,64,0x17f2354857c84bf09921d1827e86e80a0834904028e73148a327845a072f0320280427a8180217442905200a9e109021c03fd07fc009a2050297115511c823c83fa115822ba3ffc825116a1ffc45688ab9153215828d80dd80ae0f5c1eb400291222262290419403a001a201f054000bf0f5634308a08fa7⟩,
⟨77,0x34db9d007c03c410e041,11,0x24544ab804d017e3fb88ab91530f5a3ffc3d59141⟩,
⟨191,0x1b22d63e7401e20c004c824410e060,3,0x24544ab8fee⟩,
⟨209,0x69b03bc0f207883841a00c005d02d814009d04c824410e060,34,0x56b8e351a8638146a0893f17be3edc69c0bd012263e0451a8cdb14a0293057f10a721ae429085b90a5170e2a7c5cc10ac146c253c6330ece15003e9c6861141⟩,
⟨191,0x34d99d007c03c41a00c806002a01320910438180070030,39,0x45a881f8ffe04623fc8068817404d01fd88ab80bf0948129425f8ce714982e7c88490ac148228d81940c6615000e807ff91672004451876701bb026e16a8002894f054445047d38d0c⟩,
⟨209,0x67401f00f10438180090041,58,0x7cc863e09883e1469e80c0125024bc4a0089219bc15d04ab89e222ae1fd84e8894f06823b380dd804b045440fc09b8a0c0688126c252003d20940d34192114500e645608ae8fff000a40548b50ffe185002fc2e485aa0cec1c8002680ae00f81eb83d587ad228c3e9c6861141⟩,
⟨191,0x33a00f8078821c0c0041,43,0x24d042509e21124337827980c902e803442520a0c007a0d101a0904a202a45a81a68ffe064801cc61400bf129e45608ae8fff00f845148a30ece03761eb83d687ab000a19d839005c90b5401340571141⟩,
⟨201,0xd3667401f00a80480184082005,29,0xa090f340e5c1a203410dce412880a80c209cc45a88b30ffe0d740c906141145228c3b380dd87ae0f5a1eac33b07200b9216a82971141⟩,
⟨209,0x34d99d00cc0500140099044021c082030014809c04001c,13,0x4e00c4013242b306e6148a3270252049b0f5a45182e49141⟩,
⟨372,0x6f5f7579d007c03c410e041,64,0x108e429478c88b41eca060051f0a4c096223f842404bf055204ac25280d122ae01a403287f60468051c2b009a41cb42824273115d11c823c87ff8137215828d88910a4106500e806330ece03761eb83d6807c1500032400287ab205c40fc3cd04ed209417242d5052e0cec02b8390004d017e3e9c8a08d0c⟩,
⟨372,0x37af9d007c03c410e041,16,0xfec455c0a3915a133e3ff80ba103f0f5c00142d50676009a02b83901141⟩,
⟨77,0x19d007c03c410e041,53,0xf711cb621c87b287fc1094280012c80560f381e64506105409da40f481d0149102c051c13407f622ae45684cf8ffe22d405d08910a410650319854003a0019214b805f85c90cec16a8767004d0e4023c8801807c037602b83d707ad0f5600148a082a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨59,0x7c03c410e041,60,0x7a20fa44650251030e25d035102370dc4291464f08b411462390242048500761a440bb022b028e4158821903f215845a851b0ffe1d9e45681341157026e17246300a8007401fd08a985a8133c06e48a6804d037602b83d6915522b045747ff87ab0f5c001403e0fa708d834301511141⟩,
⟨77,0x12807c021c082029,18,0x11781470cec1c80134114d0fec454c8ab87ac026e17242fa07ae000a00ec8a082a2⟩,
⟨174,0xf807802a0082028,4,0x22a6455c2d507ac⟩,
⟨191,0xd3667401d00d004c8244110028,7,0xca02cc03a01da634307d39141⟩,
⟨201,0x69b02200f80780300120049,4,0x13840a8061402a2⟩,
⟨201,0x6f5f5359d007c021c082030,59,0x1a9c35184e0131a06303a18b3f139020045d209d30f341e646c909e609da26ec4e10f2b0dd014b84ae89650dcc39cc4a788e0160843200b28abd1468269019400bf0b420e8006487f622a61eb43d7000500f84054821904a20ac339054200ae009a40fc01d87ab1da645046860fa7⟩,
⟨201,0x37af9d007c021c082030,28,0x128428243d107a01620191866f0cfb12ca27087ff018e1a123fb88ad064822ae03247698fff0f5601f0057004d207e00ec7d39141⟩,
⟨372,0x6c843320f807903841b00d005002040e2041,7,0x250850487a20f403ff84b29141⟩,
⟨374,0xdebec8b3a22300cd03fc1e40e106c03401740a004001f40e20680338124060011,35,0x3d7445a08e4127e1ee02430faf04a0180049887d10c6a1870424066004960d9c1b4838a04ca45548ac115d20ac42188ab9153229a25948878fa708d834301511141⟩,
⟨384,0x69bb3a217004001f40e20680338140074030,5,0x6000c3818d432f8660⟩,
⟨374,0xdebeeaf69db22ce888c03320ff07903841a00a004c824010e08003881a0092030,46,0x7798cb616e22fe05508af91f0a0c647ae8d35127e24c47b7084810e01fec3fe81800e3e0c900bb0977033628044a1114a22aa45608ae8005210c4568610896519f6455c8a9914d221e42ac85d10b021543e9c8a08d0c⟩,
⟨384,0x6eac4fc2300cd03f81f80f807903841b00ba050021c082030,15,0x24c450286e71df0280431d87ad00f800ec4b29140141234307d39141⟩,
⟨384,0x6f5c1f00cd050021c082030,74,0x300048a0c6e0aec4f70e0412f60b6876e0c8217e233d07c90bcc1a66327048d8f7f1a1a3db06a8893f1ec045546720965221e44c489b90b7215621c00c008730c982824843017602e826c44f39166104a1fd08ac115d0f5c01f07ff90b021542c400c70cfb1ffc45686108648015c013481f8d0922ae454c8a687ab00763fd47fe00c908d83e9c6861141⟩,
⟨372,0x37ae0f8050021c082030,41,0x9771322195432c07fb10900600504817602e82c4003e1086104a1fd08ac115d1ffe1eb87fa89b113ce45987fe0ffe22b433ec684818e18421920057004d207e1eac8ab9153229a032401d8fa7⟩,
⟨189,0x1bd707c021c082030,49,0x4a4097a00800c300ea00501238451838c07140994693071d017a3358476832719a815200ba09b11a12279c324115722cc20943fa11531ff84534064914a22aa45608ae8fff0f561eb8002901520ac02b8026903f007611b01511141⟩,
⟨201,0x1bd707c021c0e2041,24,0x1a1230c48ab816522a6253c341069d12ba1eb48aa915822ba3ffc3d5807c015c013481f803b0d421a2805e9141⟩,
⟨77,0xdeb83e010e041,58,0x15802da0948235c5e98fcb19383e1c6ff0fbe172a42948520cdf167a2cfc57f0b871cce2b545838c0a129e2c1086410ac02ca2af41941146017e3b388a6915307401ea48ab8c281b243fc88ad09c201921a2835080bd15083390057004d207e40b83d5807c00763e9c6861141⟩,
⟨174,0x35e5ac60a403841a00ba058026412208703881a0092008,31,0x42dc61504a4214a21282528b8700a812fc54f88c7194829305cc0a51173e336c8560a36000a2a004a7895d19bc45188a6915322ae45047d38d0c⟩,
⟨59,0x3e010e041,66,0xf861d094a22e44bc8ce1097e094c12487fd15362a684390b7b1450433885382da215a0034518018601d4231c45208d6015c415081e903a04d004dc47301480b5423c80cf8cde156c45344ad094f0fec454c4ae8a800740455c4e61163185045684d1100120003ff88b5004d007601f000287ad0f561eb88a082a2⟩,
⟨77,0x3e00e2041,37,0x20107140994299030219c819204a787ac0d0e25744e8846a0f561fd03d7071f229445548ac115d228c45148a20a241fdc3ffc80a916a1ffc45688ab9153144c00ec8a082a2⟩,
⟨124,0x3e0120041,60,0x10981b9c69204de1f6e2830498892919a021cc4240911129e0e201c38389112e07f01b68265064614c83d691470f56288c8980a22216628843fa07ae1da41c7c8a5115522b045748a31145228828907f70fff202a41288b50ffe138401348ad115722a6289801d91411a183e9c23602a2⟩,
⟨174,0x3e0150041,27,0x813405c902cc2088344059522aa1fd08ac115d1ffe1eb88a311452288289081f916a1ffc45688ab9153144c00ec1511141⟩,
⟨59,0x1f0041,28,0x141a2f004dc0ce4015c318003e09c2009a3fb88ad114622ae3b488a29153228828985118a2400761eac8aa915822ba3ffc8011141⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨77,0x1b22d3703c81e20c8054026410c041,35,0x40ec0b990460bae13c000184ec0a7023647f3092c141834187ec87ad0076288c8ab9153228c451438f88f12294451051206880b9216543fa115822ba28988a08fa7⟩,
⟨124,0x69b82020f0054026410c041,22,0x825116a09e0342829c0965125828303d6803b228c45148a20a2422b4455c8a98a260d1017242ca9141⟩,
⟨174,0x1b7ed6383c01320610248104060029,10,0x81f828f22d42724685095d12ca45681511141⟩,
⟨189,0x37ad9ba0bd04001e00e106c026412208604081c40c0041,31,0x27bc7b40e7318e031c8744892b1ff02800388079f0f401e9c01d8a23225628888b0115a22ae454c513071f11e245105120301074011a88a08fa7⟩,
⟨189,0x6c8b4dc0f204c824410c041,57,0x8701edc199031f892d101424ac33480bd22cc456c841108822d440ec81c903f02e605284888004015c01f02ea804d0fe827548ac09e222ba442850f1146228a45688ab9153144c1c7c2ca868806042f045ce8301074011a86750a2122882890680003b144645287d39141⟩,
⟨201,0x1b23d3703c81e00a804c8218082008,16,0x9600104d2095d1a0c271c03e003b14461654344103f22d445887d39141⟩,
⟨189,0x34dc0f204c824410c041,33,0x53809e024b05060d061fb40324825116a22c402f413885c9173a1a202ca8301060445283d68a21228c45148a20a2408d433a81d00d000076288c8a08fa7⟩,
⟨328,0x1e40f104c824410c041,43,0x144840108130fea2f043738b9d09ee0c0447885380e5e23e87da895614023ed87f30a0c1412341875a0fda0f5a28848a20a2408d433a81d00d000076288c825107a22d445888ae915822aa02f48a08fa7⟩,
⟨358,0x1e40a804c824410c041,41,0xcc21f2a31e04728eb90c8823c432101670d081eb48a20a24225628888550a1e19d43400511916219e40670002003b13c0459c8ab08200fc830c44ab095d138e05208ae915822aa02f47d39141⟩,
⟨189,0xf204c824410c041,10,0x208016612ba271c0a4115d22b0455405e846a⟩,
⟨328,0xf9079826410c060,24,0x81e26e44960eaf1d6c24404a7912b144445188a29144144811a86750fea1fd63fb88ab9153144c3f087eb8fcf⟩,
⟨358,0xa904c824410c041,39,0x368c3710a1909f4360875e8ba6175026e45e0112b21942888675114b1fde41288b50fc312ba14e06300d0812ca052001d915722a628987691146228a45105120fc21fae3f3c05e9141⟩,
⟨189,0x4c824410c041,38,0x1004b04d026903fa0ebe1d323f9827305c90d1016540b30d080a7025940a4103f22d445607e18fc21fe03fac7f50fd71f9e02f43d6912b1444455c8a98a2619d400ec1511141⟩,
⟨358,0xf305c02a010c06102080c0040011,35,0x1fd01c48e9903f8283013203660b2a1eb401d912b144445188a28fc222b03fc038f914b1fde45105121015209445a87e18fd71f9e455c8a98a2608d834301511141⟩,
⟨328,0x79826410c041,43,0x7f01c482650fd037a84dc816606ea0c8c80a8d080e3e451c8b5052b12ba25948a58fc31f8405207f78feb1fd43f5c7e7912b1444455c8a98a26228c45148a20a2419d400ec05e846c1a180a887d39141⟩,
⟨358,0x1a6e07f03f01c00c804302000c20500180080022008,25,0x5120f6023641a4116220ee2820500116a202440541009146228a45808ad115722a6289838f88f1229445105121141⟩,
⟨372,0x99c1f20f206c02c0152086,3,0x1be473986e7⟩,
⟨358,0x1a6e13303f81f80e006402181000610180080022008,7,0xe580b30d24226028888a08d0c⟩,
⟨358,0x34dc0f1054826410c041,52,0xc0018c004184f200f6412880a87f4141245a88ac116212b02444002016602e82f181388d24141a3f9c7f30a181f6c1eb45131130144433a86108d000a640db41919147017a1c7c8a51146228a45105120a0c1a0c37e05118148007645046860fa7⟩,
⟨374,0xd3709981f40f0070026410c0600180080022008,20,0x3f80e6480a89c722d424446851146228a45688ab9153144c1c7c8a51144144811b06861141⟩,
⟨384,0x69b82020fa078038419009004301c0082008,15,0x1fd08ac020422ba26d04e387ad007628988a20323228e45285121141⟩,
⟨374,0xd3703e81600a904c82180c0041,51,0x19888420a081400459880990151346456c100839c073206007dc8fb819a005d88598a2122c045688ab9153144c14c81b68323228e1c7c8a51146228a45105120d0602cc05d06800271178c283461080bd1bf0288c0a40cea007645046860fa7⟩,
⟨398,0x1fa08083ec1f20e1,4,0x1a483ee47dc0d0c⟩,
⟨374,0x69b81600a904c82180c0041,44,0x71407f03fa101522b0271c8b50958122234280c70176178c09c45069130144445688ab9153144c33a8610853206da0c8c8a380bd0e3e45288a31145228828906830df81446052001d816608d834307d39141⟩,
⟨374,0x69b81c00a904c82180c0041,45,0x6d6197a3a083a3034909e40d9482508c622d4238868507ad21aa44ac511115a22ae454c5130cea1a0023c4299036d0646451c05e871f229445188a29144144828306830df81446052001d816611ac05d87d39141⟩,
⟨374,0x34dc0a904c82180c0041,56,0xcc442105040a00202640548b302011346456c1c502040fe845608ae840f03002f18138818e1f723ee05d101760f5a28848980a2222c045688ab9153144c11a86750c211a0014c81b68323228e02f438f914a228c45148a20a241a0c37e05118148007605988a08fa7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨384,0x45810107c83a01b00d705f02dc132036,6,0x36b0cbd1d0443548958cea⟩,
⟨358,0x1a6e054826410c041,53,0x7f407122f1832d8a0d11ac23180c00746069213c81b2915820944054472115d22d4271c685095d12ca05d80b30a0c1a0c37e03d68a2222b4455c8a98a2619d4308468001480076288c478853206da0c8c8a380bd0e3e45288a31145228828908a08fa7⟩,
⟨65,0x1a6e080826410c041,71,0x3d8c6bc0f111fa025ec2ac055e04e80790000004110901bbc121838e07121b9c8b3004d22ba07f02ec872f13ba456c8b11012207628205000702208e41188250fe71fcc3f644ae836600f824b050607ad0076288c8b0115a22ae454c51301480a640db438f9146228a45102e482640b2a059819191472294289005e82a2228211b06860fa7⟩,
⟨65,0xd37026410c041,42,0x5707f413aa456048889e222ba2e880648a111fb23d20683004104c816540b3036d06461c7c8a3914a1442426850f115722a628988a31145228828906750c21017a34000a4003b14463e9c1511141⟩,
⟨77,0x100054026410c041,32,0x174409884ab026912ba28443fa89be134833c468307ad14424510512109a143c33a861080bd1a00052001d8a2322ac45748ac1155008245041510fa7⟩,
⟨124,0xd3788c02020f20748264082030,14,0x4ab064212ba1fd44df0f480f5a00ec8ab116222ba45608aa9141⟩,
⟨124,0x19ba054026410c041,38,0x2c38355030001f03a304f11f2a0d941b608e5064614c8478871f228e1eb45111146228a451051200bd1a00052001d8a23209441e88b5116222ba45608aa8041141801347d39141⟩,
⟨77,0x54026410c041,25,0x14c0b8c00107db0cf20b4c25987da807c009a1eb401d9146228a451051200bd207e45a88b1115d22b045540209141⟩,
⟨65,0x26410c041,55,0x2130197887308e021dc1e284760a2c14481ca08fa0e5e28246920a0102e822bc1918fe71fcc28604789147138e14ac4b3095d12ca28302080de7009a41e8817116a22c445748ac1155008234000a400bd08d400ec5119144144844ac8980a22228211b06860fa7⟩,
⟨77,0x69bc20205a0208080032011,21,0x376139213bc7db095608c20844131803b22ac4584811116a22c4457422503c1115e45608aa82a2⟩,
⟨124,0x69bf37410107402180c0041,49,0x46e099a12a881304fd0bfa0a6427c072f0c2418a05048a01139213bc7dc8fb81f6c25584a787ad007644ac5111146228a45588b0904a22d445888ae915822aa283047887160e3e3b44225043c083e451c0209144144811b01511141⟩,
⟨124,0x34df9ba08083a010c041,47,0x3f984e38a0111140e9028a007107b81fe03fa800008e0099c13881e004f808441e5846112ca01f01e0843c089422bc20f88f1228e00ec8a20a2421d02878020902220f445a88b1115d22b04554506046c1f4e0a886861141⟩,
⟨189,0x1a6f08082a410c041,45,0xa14189c0c1823787f508500cd82a406e10c84109c276063a0cfe11285048a01139210407dc8fb81f6c3e8c4b30fb500f828303d6803b228828906fe116722ac4584825116a22c445748ac1155228211b06860fa7⟩,
⟨189,0xd3782a410c041,30,0x10883c104ce1128457841f11e2451c29c09660ff025404700de7017a40888b5116222ba45608aa803b228828908958a2200820a888a08fa7⟩,
⟨201,0x359210005482180c2041,31,0x1a842730a0d1ff009c474f0df922c408747ca8ff022ba1eb48958a221ba200ec769044a0878104c02088e511e2452805e9144144825948a08fa7⟩,
⟨328,0x69b82000f90548218032009,21,0xa0d1d7a313c3f7032304ce098c1388a26225628888a311451ba23b488a20a24228e45281511141⟩,
⟨358,0x10007c8360152086,11,0x37b07518eb6144644ac511115722a628986e88fa7⟩,
⟨374,0xdbe6c8b591a6e0b005002000e8058024410c07d0308160092041,33,0xe571c6a31cc4e2862110e01a1c26d881208621cbc3cc87ad224228888ad115722a628988a61146228a112821e041300821c5438f914a1da445105121141⟩,
⟨384,0x33759770b002000c205802b814009a020,9,0x47009a012bc28a050f12ca11b06861141⟩,
⟨374,0x4001e20b005482180c2041,63,0x31dc7398a1a141628203cd01801090316840191210878231874f0ff8140005d85080a0d1da4426850f07f41e764560064915b20ec4078824102022c045686fc0fee144644ac5110dd122ae454c51308e422c445a8811026111c005983d69146228a05202098041007623c48a500bd228828908a08fa7⟩,
⟨384,0x3755a6d0a403c019006102d0160092008,11,0x7a440009a3138c45688b1116622b6455c8a982a2⟩,
⟨201,0x10005482180c2041,32,0x2ec28600c007f422b00324478914a20a6407c79d916222d4408813088e00f5a45188a29144144805202098041017a059801d915722a628988a08fa7⟩,
⟨201,0x8002a410c041,4,0x12a203240b3003b⟩,
⟨57,0x1520860300160092041,33,0x68709d627188b50fb81f6c408801c826104ce1eb401d9146228a45808ad115722a62898225043c082601048a500bd2288289050600c9000845047d382a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨328,0x11905482180c0041,29,0x9c51f6c1a1c228043122b64588824116a2040408801d9146228a45688ab9153144c10f02098041229402f48a20a24141803244a79141⟩,
⟨57,0xa904301800b0041,31,0x313c506832304e2026c1308de90fdc00e43d68a26225628888a311451ba200ec7691147089410f02098041229402f48a20a24129e00100a41141⟩,
⟨374,0x69b81f20d80548218032009,21,0xa0d1bd2313c3f7032304ce098c1388a26225628888a311451ba23b488a20a24228e45281511141⟩,
⟨415,0xd64e9bb2ee1010790104032008,16,0xd0e13bc4e48fb613aa45888b0821d13c8457401d88f1089410f08a51141⟩,
⟨441,0x1600a90430180090041,50,0x1cc89c6031c3ed8228020122c440488b51047209411141b68323178605d050687ad226045188a2915a22ae454c6e88ed2228e1c7c225043c229428303fa1158033e37a43f7112b144405d84a7803b0192104c02080bd228828905131141⟩,
⟨441,0xa90430180090041,67,0x3a1465b8e731e443db01cc8870031c3e141c88450040223084e31162202402888b51047208c41281918445189e286035081b90fe845600cf8de90fdc1eb450f912b226028888a3114522b4455c8a98a261da4451c38f8a0c019200e41f6020602ec253c01d843c22944510512044a01cc001020980bd008205208a08fa7⟩,
⟨57,0x5482180c0041,34,0x34384ef13863ed88b111610344114c22881b9042005d801c814801cc00104a787ad0076455c8a98a2611e2112821e04130082452805e9144144803248a08fa7⟩,
⟨328,0x37ae0f00548218082008,25,0x9c70d0e11802188261209440883d6915722a628988a3114511e210f02098041229402f48a20a241418032401c9141⟩,
⟨328,0xf00548218082008,29,0x104820401114130868708c027188b1116a02901eb48a3114522b4455c8a98a2611e245288a20a240894104c05e80411418032401c9141⟩,
⟨374,0x1b22d6469b84cc0fe07e03c41d00c005482601120860400184040008,34,0x40287f4086c2f0c83b0a0814000c8c80f1022068e09842301146228a45808ad115722a62898209914711e24510512096522b028608a50d24226028888a08d0c⟩,
⟨441,0xd80548218082008,42,0x5e1845e064609841b6902209cc45a88b1017602e837a450707ad144c44ac5111146228a451c38f8a0c043a10f04b280390894104c02088f12288289050c114a017a3f987f38fdb029000ec0649141⟩,
⟨57,0x548218082008,41,0xa0d02ec3fb88b106e722d413e4811026111c006e47ed8fe71fcc28600a4021d0f5a45188a2915a22ae454c5130dd100763b48478844a0878104c020914a017a45105120a0c0192259401c9141⟩,
⟨57,0x2a410c041,53,0x9af0d0e13e827086e2209418586d1916a0c1c28647e18d821fae3f3c4ef8ba61750283462787ee0646099c131827100722830064914f0e2a10f0225071f228e104c769114a017a37443d6803b219428888ab9153144c45188a29144144801048a082a2⟩,
⟨189,0x1a6e054026010c009,4,0x4cc165420982a2⟩,
⟨201,0x430104032009,62,0x27207410d081e604ab0c6d1322264c3778b9417262ee44c60a090b0e39cc7930f9c1f3c27a87450f951f4001f04728f49087823c43fc07f5061a1698133826304cc11283d6803b225628888740a1e228c45148a20a2404e2459c8ab0ff0212c45a88b1115d22b0455405e8039008245047d382a2⟩,
⟨189,0x218082009,20,0x8243e8c7da9147083e03248ac1155017a1eb401d91441448455c8a98a26008200e47d39141⟩,
⟨201,0xd648218082018,16,0x8243e8c7da9147083e1eb401d91441448455c8a98a26008200e47d39141⟩,
⟨328,0xd37e6ec10c041,63,0x395c7eb0c65141e262838b0bbc046611bc38989f00d2011ec2430493096623947398f841f2a3e8074505f61f6c26c04e38113026e00107d185a612cc3ed43d6803b14464510512112b2242288884d10e8143c010401c80bd13c0459c8ab0ff0207e45a88b1115d089403248ac115508d834308a08fa7⟩,
⟨124,0x69bc10c041,59,0x212476b01220956280423804f807ac28242c38fc21f3c17e47608f9b1f403a2874e807c12ac0010232846111c0081810883c11f2a22bc472843c11e2052022500c9209440b8811116a22c445748ac11550f5a00ec511912b226c28888a311452288289001c80bd08d834307d39141⟩,
⟨201,0xd64836010c041,27,0x1e782f2116a0bec45887ca819f13c83fc08ae803b144644ac51100bd082601042ca803911ca23c48a5007c228828908a08fa7⟩,
⟨328,0xdeb840010c041,25,0x3c400dc3710e77043640fc81107ad007645188a280bd0b2a1a2001c843c2294104c03e0041228828901511141⟩,
⟨201,0x80036010c041,45,0x45320401fd081e8f4804863e802f185f90bec23188b308d111c83fb84ee915b22c445a80a407ad0076288c8958a2222b4455c8a98a26017a1654344003911e245288a20a240894104c03e004122b003248a08fa7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨374,0x40410c041,29,0x26108c040788b1104622d410c4290046914181eb401d915722a628988a31145017a1a2001c88f108784528209807c008245105121141⟩,
⟨3,0x10c041,38,0x181730bb040f03fa1158203e459879d826004c2456c8b1095111c045a8064814802ec1c7c2ca914a00f802f401c804122b445188ab914522a645105130a240f5a00ec7d39141⟩,
⟨57,0x1bd6d9165dc232100078839c1b00c60540260082008,61,0x6db089e32d057f810a0f34088c3108a081c6e3f546cd10db21ac449c8960fa00bf22318218843c11a2107c3d6803b228e412081007151da42390478914c1348012c7f70579045404dc00280030cea1c7c8a505c92078407c2d4115522b045748b0115a22ae454c8a69146228a3f288a08fa7⟩,
⟨57,0xdeb6eab2ee11908002a0082008,64,0x1ce63d4c3ef0a0014103da03cc879a1e62255c2780a6a177233402a40c2b216a3a9c5428b191a0c33a801c8f3b16e01fd02f7116622c026242eb8fee22b645681199157134804dc2e49153009616a08a68675228c1c7c76911450f5a00ec0028003229445548ac115d22c440f080f9048204045046860fa7⟩,
⟨65,0x3755ac7ce8e5d842210007883601920a804c8184082008,35,0x2e505b804d9131221201198a6a07fa15205428b1920784048235115a1fdc45988ad9153229a172409b85a822aa45608ae9162000a000c7538fdc19d400ec8a08fa7⟩,
⟨124,0x69b84620d804c8104062029,7,0x30ac34505be007634307d39141⟩,
⟨65,0x6eab58f9d1cbb04642000d80540264082008,32,0x1e66255c5dc8041150a2dc03fa09890bae08cc025807c1d4e34187ee023b026e17242d4114d000a000c8aa915822ba40f080f8cea00763fb88b10fa7⟩,
⟨189,0xdeb6eab58f9d0cbb04642000d804c8104052008,63,0x23584518e500306282044283830f34255c2788cd40394225c25104a4093602d0013034d064830ac68307be1312175c7ee0246046a08cc115004b047616e409b85c90f5a00200028003203a40788109035203840f0809101f20904080675003b13c63fb88b1116022b4451876988f20e4045046860fa7⟩,
⟨201,0x1baad63e9b73a197608c84001d00e006c02e013209004380c0040008,19,0x2a1453507f4109005ac0210d0a12ae00148ac115d203c404880f915a1fdc45888a99141⟩,
⟨201,0x1baad63e9b72ec11908003a01b00a804c8104060008,31,0x24e068683421636334c58c8cde12ca03241a68324185642d47540d0600064574809101f19d400ec7f7116222cc456c769804122a63e9c6861141⟩,
⟨328,0x67432ec23108803601400990388124082008,15,0x7d8041033b064812886158005000633a801d91461da634307d39141⟩,
⟨374,0x6b234db9d00f004642000e106c03201500a002080c0022008,18,0x69894010900d08015034d000a000c814901d2024407c8a311530fe845604b29141⟩,
⟨415,0x1bd6d916b1f5379d011806682f810007083601a00a804c81c4082010,21,0x7871182212047f0a00126225004958315007645747f7116022b43b4c4b28cde221e34307d39141⟩,
⟨189,0x6f5b755ac708c84001b00a804c8104060008,58,0x7ce0a4b131223184628252030a01543cf884810e019a46380c72033e42c85290a80064805d8887814819bc271868507f41fb83d2c4d200c900760014001915822ba4070845901d2106414c809101f22b43fb88b3115b1da62390479116222a616a805e8041007234307d39141⟩,
⟨65,0x37adbaad6384642000d80540264082008,23,0x3f6468309c518561a6c33980bd0e403b4c0208fee22b645683d6803b22aa45608ae916200723e9c6861141⟩,
⟨189,0x6ea846010007c83a01b0099,5,0xeb81a0c44b06750fa7⟩,
⟨65,0x1bd6dd504642000d80540264082008,59,0x388c6890ff80c1e280030b072f2268138075a81ca13681288252049b111c00f41a20202069a0c906148c2b017a26908a70233046808a876705b9026e17243900ed3228c16a88a6915322ae010467507ad007600200028003203c40d480e103c2024407c8241020007234308a08fa7⟩,
⟨201,0x1bd6dbe6b1f3a023108003c81e20e806c035c1700a104e81f00ac041,24,0x1c6e36685b98f9c168238188938fc51c463ac076d8d12118a2800001916022b444d075a803b1a2234408a08d0c⟩,
⟨328,0x4640fa0550220104074030010007c032008,21,0x2cf074a005014b04c908561380460872f0f5a407080e9048204011280730005000611b01511141⟩,
⟨374,0x1a6e0a002a008203a018009403e019,8,0xaf810ac09b81380ab800140019141⟩,
⟨415,0x6f5b591a9bce865d83f811908003c415009002b01540880410180080032008,31,0x3b7469b0f651090021000781761a66231450001480948126c01e832422aa4560809101f209040808b0115a22ae4518390044a01cc00140019141⟩,
⟨328,0x6f5b6f9b22d36e74046211908003c41d00d806b82e015009102b01540820300100070032008,50,0x28884ce118621c02280c73112e2a44548046305b42b5062d000f019228000bb01480948126c8aa9158203e41208101076203c3fb88b010a9228c23c839000e6000a1ef08b30ea722ba000c8ad115722a6447c75a803b18be3b4c8a08fa7⟩,
⟨328,0x37adbaace808c423210007883a01b00b80540104060008,50,0x7e18f631ca039546388a0810901d0809104e0084e12ac0a40c5f033e0014814901d2090408001c88d122c03b4c29a8cc6089410808a307bc115823c88b3115b1d4e45748b1000322b4455c8a98cc700821eb488f91341d6a00ec8a08fa7⟩,
⟨64,0xdeb6b235361f008c84001e20e805802440b00550220074010005,12,0x30612c84608a0018b42120020101d204245808ad1157⟩,
⟨415,0x1bd6d916a6f3a02240c805802000f1074036019a0b004e82440b0049020808003e019,17,0x4c10f3211404380c49140038f05610c5a000645748b0115a22ae3b4c88f9141⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨415,0x37adbaace808c423210007883a01b00b805401a4082008,59,0x25dc12a08bf0ff403942280ac40b0200c8424019f0948126c02004510b2216e433986a10290447c3de0eb513a24074829907c203e41d880f115a11a245988ad90a91d4e00ec3900535115823c88ab9153198e1eb48a7914222aa45608ae916201cc10808a30041000a000c8a08fa7⟩,
⟨415,0x1bd6dd5674046211908003a01b00b805401a4082008,50,0x49784e500883e64633844f14001e6044707a70f3e135834d89c61346178c0cf844a1f18108066305351da64518002800322aa45608ae9012203e4120810003913c63fb88b1116022b4455c8a98cc700821eb485a8ea8007634308a08fa7⟩,
⟨441,0x37adbaace888c423210007883a01b00b80540240090041018006401a008,60,0x1a801adc3620e8d021418dc5dc88910446180044b844f1410020c05a047c0fb40d4c19205301842451c8a5101c20244120810003922c0456886b10db1d4e00ec2bc822a16e02624119903c203e04dc00285c90b5045548ab915300061fd08ac115d22c4331c02087ad1a1845042360fa7⟩,
⟨443,0xe403c41d00d80648318122087,2,0x5ca0a82⟩,
⟨441,0x1bd6dd508c423210007403601700a80348104060008,79,0x2605ec056803720b683070600001e18581e20a00151444a82700e8d0f4a2ee48a785f50e84088c28f88970e2a05f850400b408f81f681a983240a6030840dd8b700f7c262411a82330454451c8a5101c2052407481e1012203e4120810003913c64580753803b0b9204dc00280030bdc45988ad115b0fe8175c2d4019f22aa455c8a9915822ba458866380410f5a3e9c8a0846c⟩,
⟨415,0xdeb6ea846211908003a01b00b805401a4082008,30,0x5b788c6037623902df069103721fd02f705d70b50067c753803b000645548ac115d22b423448b1116622b6455c8a98cc700821eb47d39141⟩,
⟨441,0x6d3b643a6ece884641720a802a8104062008,20,0x12ee08d80b604840e3018202d981370cf41b882d407ad000a000c80e87091cee00ec2361141⟩,
⟨482,0x1bd6da76b2353621807883b415a06902c0154088005,12,0x30621504c08848140025ec70e8e231c4045808ad1157⟩,
⟨27,0x6f5b69dac8d4de68846211907882f01600ad05202440d205802a8110010005,11,0x12b8252084800362f7c5f082da17ae078880e9021⟩,
⟨513,0xcff674046211905602a00880310140050010005,7,0x5016806370b0238183901141⟩,
⟨516,0x6f5b75423108c82e41500980348104062008,39,0x6c3398201030c11442c8914f0b7210808a10720228c06e407509c411581a6c34886a1000a000c8aa915822ba458880f107c203e45688b3115b22ae454c66387ad1d8236248a08fa7⟩,
⟨27,0x1bd6da76b235379d0cbb08c42320f105e02c015a0a805201a40b005502201040700300100064028008,20,0x2ec003c24d82da007a2f5c00d81e2000a000c8aa91582042404880f9048204045183901141⟩,
⟨482,0x33fd9d011884641580a8022010407003701800a0040008,17,0x49b0992022427000140c2c18dc2c08e060f5a1c800741048204000140019141⟩,
⟨27,0x6f5b69dac8cbb08c42320f105e02a0148098034815408203801b80c0050008,46,0x25081830e5e1cc4270016b0c9400f431605a0052c006c30e81e2030c11442c889d1203840788109070203a404883e101f22a6331c3d688f20e4003a08241020000a000c29a8420228c453c8a105a822aa45608a082a2⟩,
⟨27,0xdeb6ea846211908003a01b00a80348104050008,55,0x24bc2728f9918ce348c4a5817e14001e60447079f0f4e27184d1801b1f1822b026e0cc60a6a23c876991460b1016a0002800322aa45608ae91622090408001c916022b445988ad915722a6331c3d690b50e123b046c48e731cee00ec102019f008234308a08fa7⟩,
⟨482,0xd9165d84cc23108c84001e20e8073836019209803481940aa04101c00c0052008,53,0x568052c2110041847c1c0600ac1920530184221c00dd8e371ede43ac6cd11292254449c7d005f9001e3e1407508c2007645288aa915822ba4070809104820403fb88ab9153198e1eb42bc822a2078407c09b8005130e1ef85b80003054411b08a08fa7⟩,
⟨27,0x6f5b75423108c84001d00d805401a4082008,75,0x2df054d8f651e5e280018b03220648212039380830118185816d06210c00003c38a810a01cc1268371114c081c11ec2430490092623c825988ac03c426003df09890fe808d411982460bdc175c09b801b040839cc73b8709033e00ec0028003229445548ac115d22c4422c80e903c203e00e44f1916022b445988ad915722a6331c02087ad228234302360fa7⟩,
⟨415,0x1bd6da76c8823210007403601500980340104052008,50,0x4f78f680dce3168727056a1f9c280088f897712f6230475a816c075406e4075048a09081c8038c08ac0b7c16e434886a10474012812181370b9200ec002800322aa45608ae901d203c40f080f916022b4455c8a98cc70f5a45042360fa7⟩,
⟨441,0x4001f20f107403941b00d405c02c015a091,13,0xf0b18d831c48718d741cac44a06c28e201fa03ab088f8eb5⟩,
⟨441,0xdbe6b234da23108c84001e20e806c035c1700a803401580aa04101880a0032008,32,0x37e118c3fa01bb16e626547e281b904021ef0753803b001045688ab915322cc23c88a791421f18039800280030d4219cc39005a822aa45607d39141⟩,
⟨482,0x1b7cd90e7fb3a023108c84001d00e406c035c1780a805201a00aa04101880a0028008,21,0xbd305b444a04d40201001e3e802aa018b117e04ec7ce097b1f8a00ec0028003203e40848b306a1⟩,
⟨539,0xd646a6f34423108e03c41ca0bc05802b414809102a80f0040005,7,0x488252084817be2f845eb8e20⟩,
⟨441,0xdbe6b234da23108c84001e20e806c035c15006802b01540820310140080032008,42,0x6bd07f421d221200c307bc0310080410d844812ee261c0f106e31cee3b186c48ec1037219cc350803b20844070814901d22b4455c8a991660b524518390114f228416a08aa915801cc00140019141⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨60,0x674023207002a810407e0370180080028008,16,0x5520224259003c052c126c31604c9000a000c80e1029203a1c801511141⟩,
⟨328,0x6f5b75423108c84001e20e806c02a0082008,70,0x2d0032417ae021016d060b001e15500c58e2312d0160450004480c2c1cbc398855c09c000f03718e771b123b040a401b913a200ec80f90212084407083f901d2090408001c89e311a245808ad05a90a6a331845608f2229e450822500e6084045182d4019f003645988ad915722a6331c3d6915522b045748b10041000a000c8a08fa7⟩,
⟨441,0x33a01e008c84001fa0e106f03600c004101e80c0040008,23,0xbac0fd032b112e250c4978d3d052c129023706160956408c80e1012203e451847907201a180a882361141⟩,
⟨482,0xd2067f73a19760cf04641c20de06b810407e03801b80c0040008,17,0xc4015e22bf401e8621097e126c31604c9000a000c809101f209040803a31141⟩,
⟨27,0x37adbaa11884642000e806c02a0082008,56,0x16861b3c65b0aff0b1007883a304e00372449c7cc8d231f4005f85000f9e0f301e7c3d384d60d3627180a4044a0840331829a9142228c16a42d4019f003600ec002800322aa45608ae91622090408001c916022b445988ad915722a6331c02087ad217c43586861141⟩,
⟨27,0x1bd6dd508c423210006c02a0082008,61,0x112922181e186b288c5140021cc3fd832b0f3e1e9c12981e900c60e300c304d608c622b029a88f21da605f82d4011508940a4834d8407138c1fd07ee0f4b1348006c85a803b000a000c8aa915822ba40f0829901f20904080468916222c045688b3115b22ae454c66380410f5a45041510fa7⟩,
⟨277,0x1bd6da76c883f011908003601ae09804081c40b405602080e8032008,34,0xf4880608c61fd07a589a41ce63e807418f9e02fc1c4046287a70f301e803cf89d100760014001915822ba422080e1053203e45688ab9153198e1eb41511141⟩,
⟨60,0x37adbaa08c84001b00a802080c0050008,48,0x89013804c5803c1f381b8c7d00e881fb8271008a84d60076410880e104820404568468916622b644b000d85a90e40450829a8cc6115823c88ab9153198e1eb422500e6084045182d4115522b045748b10041000a000c8a08fa7⟩,
⟨60,0x1bd6dd504642000d80540104050008,60,0x1af03c2c7e70d371f8613e42520f9c1f3c1b8c7630d8900803e807440ea308c61ef07ee0ae8138819cc34d86a100783e304560420198c14d48a1072011e445182d485a800760014001915522b045748ad0fee22c445988ad915722a6331c02087ad21ca43b4891112c226e006c7d39141⟩,
⟨27,0xdeb6ea823210006c02a0082008,57,0x83037c0c90298061615d01800348847b090c1fd011608e40bae1b884630cc6033e3a202fb0fdc047604dc2e4803c2258006c8b308d11fdc456c8ab9153198e01043d6803b00100014001914a22aa45608ae91622012407081e1012203e4120810003922823e9c686046c⟩,
⟨57,0x3755a6d07c83640d2029,9,0x7f40bae3cec8ab915322b045748b10fa7⟩,
⟨57,0x375420506c81a4082029,18,0x2e889dc0fec455c4720cf519ec33c068088f2198e453401c87ad007645887d39141⟩,
⟨57,0x6ea82320d90540104052008,41,0x97702d801e48b308ad1e7634048ad915a22ae454c76704840e421c6047205b90d141a4402580390b921eb4002800322aa45608ae91622038407480f103c20a6407c4a8803b054445047d3846c⟩,
⟨60,0xda76b2023210007b03c81e20e805401a00c205802b012408804101880a0028008,39,0x2f5c7608d8517c23af810091291fa039287b18e3c12f621c0424097f04a601580df803b0010414c80f8ed3229e45688ab91530b5416800b90720000a000c80f11420b5045548ac1141⟩,
⟨64,0x1bd6dd504642000a80338104062008,56,0x1d3c08108948e4a1c7821c04240fd00ff81fe84bd825412fe3b4c8ad05a002e41c8080f114200783f700c01053203e06187cc0cc601d422b447208f20b50455400280030fe83cec8ac08d11a0245988ad8fee22ae454c2d5003912a200ec470001b22ba45887d39141⟩,
⟨60,0xdeb6ea82321000540104062008,54,0x25882c705a003941dc800f130204ec2c980400078401880e89e31fdc45988ad88d101d43e606630186115a239068083a002e41c800028003203c27447ee01800fe823804a89053203e3cec47905a822aa45608ae91620076455c8a985aa0072006c8a08fa7⟩,
⟨64,0x1baad4d84642000ff07e83c41d00c805802440d206603081600ac05502200a0010005,25,0x83c1eca393463888c311fc0b6807283b9001e3f544c0813b130e26242c9915d22c4407480f89e322ae230807509d1⟩,
⟨65,0x3591a9b08003fc1e20e806f031816009104381840a2049,8,0x10ce3dc454f111d10e020103fe0fa7⟩,
⟨27,0x6f5b75411908002a0082008,57,0x4004a801800208a0014101e643cd04d600783f702d0018002e406182250f961e481fd02100cc611a245988b008ad1e7634048ad915a11c8455c29711420e4023c88a311530b5016a801c895111c0006c01d8005000645548ac115d22c44078829901f209040808a08fa7⟩,
⟨57,0x8c02000ff07903c41d00e705802a4122041,7,0x37f47c98fd815ba00ec0018fa7⟩,
⟨60,0x8c82000fe06603081600a00490220080010006,13,0x1d310ee2330127851420984070829901f20ec40784b29141⟩,
⟨57,0x37adb7cd90eb2353611908003c81e20e807382c015209103301840b00490220104040008,19,0x3dbc4380e570ff8225c01e079a141000e488f90cb21902b8000400050006374401d9160⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨64,0x3591a9bce884642000f207883a01ce0b0054826012007f03301840b00490220104048008,39,0x18386c982d0001e432c21880e61c94107c43803241090453c3fe03890ff41c5401e047e0f34002000291472294407c82410201ba200ec59f80030a801eb48aa9158184245042360d0c⟩,
⟨121,0x6f5b53611907f83400e00660270104020008,25,0x111d1cae36681960b3f00363f9c7ec0fd31f942dc87b789c413123fb843811570076000c8aa915822ba45888b51141⟩,
⟨277,0xdd569b01a00a90500244110070,8,0xb3026ec2fa0ed3229a34307d39141⟩,
⟨121,0x1bd608c83fc0cc0610288124082008,25,0xa0c12c0006c08a8a8002e41c80194114d02fe454c03c87fc10000e2444b87ad000a000c413916a203c41208101141⟩,
⟨328,0x6ea823210107f82640c20580280124082008,43,0x2c4452e83281348168468207a912c0453454003a004b209284730d921fe806004da09c4138c27242468fe714181eb40018965104e45a4814901d20a6407c824102020ec4078675003b12ba3e9c8a0846c⟩,
⟨364,0x1a6cce804001d00a90500264122041,13,0xebd22582e805868c550b4233a801d85f41508000c7699141⟩,
⟨415,0x1baace805202000a904c82440c20580248104020008,25,0xa5814a616808ab818022a605b0194114211e43b4c413915522b045748b10cea007617d04dd895d1508000c7d39141⟩,
⟨415,0xdd505202000a904c82440c20580248104020008,14,0x75289b31a02455c8a9914d033e000c8b10cea007626ec4ae8fa7⟩,
⟨415,0x6ea829010005482640c20580248104020008,25,0xd0122ae3a948a98a5a229a45188a2832c064826d0610819f22aa45608ae916219d400ec4dd895d1508000c7d39141⟩,
⟨328,0x37ac11907f82640cc06102c0124082008,28,0x19ca341868089891fdc23908ab851007000d2c0cf89bb003605204ae803b12ca209c8b1116a20a6404880f9076203c01e47d39141⟩,
⟨415,0x2f807d03601840aa041,2,0x3c608bb⟩,
⟨328,0x1bd608c83fc0cc06102c0124082008,53,0xa0022c0067c45a0ff81f2236603e98b3f1ba2260012c001b1faa3f607e5005a12d03f707f389891fdc278c8ad018011c8455c288017f0a80331c0a407ad007600140018965104e45548ac115d22c445a880e108b203a414c80f9076203c01e47d39141⟩,
⟨441,0x1bd6d6384641fe0660308124082008,28,0x175023c059f8a841d4a006c7ee0fe71a1433a8207081413124568001896512cc00ec8aa915822ba45888b508e008ae05208a08fa7⟩,
⟨121,0xdeb04641fe0660308124082008,43,0x6c52e8fd918cc3f9c5d00c2b150027004548172102c239076703280e4023c8769895d19d445341c0017f22a6455c0dc880e101a23800a400792024407880f803b000a000c413916222d445046860fa7⟩,
⟨328,0xdd56a682000e805401980c20590248104030008,54,0x30802dc05d607340e388da08dc0d0c4b0002604544120811902f0f6e406081b903b2026404080780b902d608941920c2b017a1ff840708e0007600200bf88270a8823c88a291461d9c3b4c33d87ad0e4045342e481370b54454c002800308d845046860fa7⟩,
⟨441,0x34d80a804801980c20580248110082008,49,0x4a00262144427004ce039411b80e98026049e00204b288f207120c908a29146209c40dc8291023201e41c08081077202408a881d85c9026e2300467024502d6001400185aa0f322580824101309e819ec390114d0a881eb42361141⟩,
⟨189,0xdeb6b182000e806c02a00cc06102c0124082008,49,0xd12094412907b284ab10940a940c280e9011a06e47fc0a000f322580824113420263ad40b584f4064826d06148c2b017a45a82a20cea007625740bf80050006209c7699145228c19ec3d68720229a17242d5115322ae34308a08fa7⟩,
⟨233,0x6f5b58c10007f83a01500660308124082008,57,0x10af2258291475f0c9c1d201290739812718ee3fe051b0b1714000ca03cc8c6615000e804b00172208c09144e3116013b83e1c67a8cf6017a052008e007919d400ec4ae817f000a000c41391461d9c3b4c47208f222c445a82d5067b0f5a1c808a6915322ae45047d38d0c⟩,
⟨455,0x37adac610285202000ff06c833413209103e01c00d006602c0124082008,36,0x1ee2396c439112204a62e347b2818718e231985000968138c45804ee0f8719ea33d801d80051d9c3b4c47208f222c445a8540000306500e808a6915322ae34307d39141⟩,
⟨458,0xdeb04001fe0f9074836017409904881f00e0066,17,0xeb91fb03fe04c68a00139045a04e089cc1fb23ae08960c2b22d433a86860fa7⟩,
⟨233,0x37adac608003fc1500660308124082008,31,0x212802b01c711c007283cc896002e4411882a103b207a40e402589a401d219ec2d507ad007625740bf80050006209c7698720229a454c8ab9141⟩,
⟨455,0x1baad3604001f20d90548264110070,19,0x3af48950f7f219243185d989b21f0e277067a8cf619d42390479114d22c426ec7d39141⟩,
⟨233,0x1bd6d6304001fe0660308124082008,22,0x4da0c5517663a940e38a84137603a48b50cea007625740bf80050006209c769914d22a6455c8a08fa7⟩,
⟨329,0x6c834d80a80400184092041,10,0xa489600cf616a83d6800500061c808a69141⟩,
⟨233,0xdeb6b181fe0660308124082008,29,0xa58186626ec0a48ba10650341054003a011cc26d04e30fe7141803a44790ed312ba33a88a6817f22a6455c01d80050006209c8b51141⟩,
⟨458,0x37adac708083fc0ca0610248104030008,28,0x30023702ab040e198e26085000d0a104c27188020fe70f5a25944b3003b104e45608ae916222d445808ad013b030e00140019141⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨17,0x1baad6384600e20650308124082008,49,0x2c7074018681668011200c03d42a883bb01ca22fc075105320aa41440f501a6030019c846e01ad07fe10380c10cc7104220004ae89d10f5a259801d882722aa45608ae9162023845688b3115b0276061c002800308d80a888a08fa7⟩,
⟨482,0x6c8b58fa9b0a484001e20e406a032013007403081600ac0440208090030008,36,0x10763c3887990e421dc44d489a11321dba34cc1f90f65059a23f816d08481ff00ee400680e5077c41448a3915d22c0456807508a3081c259801d800500063e9c2361141⟩,
⟨513,0x6f5b58e10007883901a80cd064027411806102e81580aa04c,18,0x41d8f0e21e643908771135226844c876e8d331eca280046288bb11fc45808ad0fa7⟩,
⟨516,0x4001fa0f907883901a80cd064027411804c,14,0x41d8f0e21e643908771135226844c876e8d361a663d947fc0fa7⟩,
⟨513,0x37ac14807f835019a09d04601980c205802b0154098049020808003e008,39,0x9440e9898009821c883cc872f1400081083b108c20980ee81dc0201007600204b2882722c03f284c48187039404704e2001100f203a80028003117e25dc8b3115b22d445680749141⟩,
⟨513,0x1bd60a403fc19a09803301840b004c0248104038008,45,0x22071240441fc8324001c2f8016d020107e40fbc09d818712ee45988ad915a0304209c2a007ad083e451c1ff8f8c081645548ac115d01d4228c0d6916222d403a4207011c00f2259801d8005000611b06861141⟩,
⟨65,0xda76b2358fa9bce885202000ff07903c41d00e706b82600c205802a81240880410120074030008,23,0x16a00a58add008231801920d55004a106825884b7000a45548ac041f228e1074207096600762dcc0019141⟩,
⟨513,0x6f5b5360ff04c01980c20580260124082008,38,0x10088480082078845f8f8c1f94228c0d6840b081c25988aa91580304209c7ee003b138800440e50187027625dc8ad116622b626247f700e9023801e4002800322ba45888b51141⟩,
⟨65,0x1bd6d3683fc1300660308124082008,56,0x99c14440e9904d20ea093c07288550ff408041f7804103c422fc0750f8c1146102c46e01ad081c15000c107ad001025944b3082722aa45608ae8fee22c43f284c4813b030e072808e000500063f704e2001112ee45988ad915a00f245a801d80e922a611b06861141⟩,
⟨513,0x1baad63887433014807b03b81d00e706c02e013208804381840b004d0248110038008,20,0x948451864e05a8172c2cfc57f0d9a0fa6175c1278056000a45548ac115d1fdc45887e507fa⟩,
⟨539,0xce808c44180d804c8184092041,10,0x61581720e403b4c01d8005000634307d39141⟩,
⟨513,0x6eab58e23110e83d81dc0e8073826411006102c01340920440208070030008,33,0x2430bae17241fe85a804363394472051020ee40f8829105320aa08044b2915522b045748ad116622b633a8680854814a642bc001916200761fe88a08fa7⟩,
⟨513,0x1baad6388742000f607883b81ce09904401940c204d0248104030008,51,0x5cc6e109801c9a0af006b103b20b8404480801f801080db41d0049a062e23c423d8486091823c82470814101c08043fd003e12cc45548ac115d0276061c002911f1d6a3404675054814a642bc6830fee1fb8000c8b1003b228234302360fa7⟩,
⟨541,0x1baad63e7442500f1058816c092041,14,0x2eb81730b5023c02430005000645548ac115d22c445042360d0c⟩,
⟨378,0x1baad63e7444620e807382640ca06102d0158092041,15,0x175c0bd05a819ca20504720005000645548ac115d1a02458801d8fa7⟩,
⟨378,0x1baad63e7444620f105882841320660308124082008,39,0x8000e99013209808b82eb85c9207a40e42d40389043a23c018b848602f400204b3115522b045748b109890276061c4bb916622b6456800280031fb800ec2a406a111ac45042360d0c⟩,
⟨65,0xdeb69b41fe0660308124082008,59,0x32425208bb059a00381dd08bf01d42318451881411c8086c479114602f4235872688480402294c545111f2254449c8578eb51d4834186808cea0082454c8ae8fee22c43f6009d81870394047000280031fb800ec7ea89c4002225dc8b3115b22b401e44c480e922d411b07d39141⟩,
⟨65,0x6f581fe0660308124082008,33,0x1b9070420506158d061a0223c87698cc7229a01047ee09c4002207280c3897722cc3fb88ad915a01d2047003c87ad00760014001916222d434307d39141⟩,
⟨121,0x6df3645ac7ce804001e20e804c82000c20490220104048008,32,0x1c0208073849b01620e24339832404360e086158d061a021eb401d8005000625948aa915822ba45687f70ed30e4045148a3081411e445046860fa7⟩,
⟨121,0x6f5b58f9d008003c41d00660308124082008,36,0x65800e41c48172003600f080f017f030401e4004082722aa45608ae8fee13121e685041160008204ec0c3897722cc456c8ad000500061c80297081411e445888b51141⟩,
⟨201,0x1baad6383c00ca06102d0124082008,11,0x1680088800104c2718002800322b4278c40a1162⟩,
⟨233,0x6f5b7539d00b003f81f808003081600a0020,5,0x8f80a2814484b29141⟩,
⟨441,0x37adac7ce803f00cc0610280124082008,47,0x1cd442607ce099a27c4451849b0e58067c25686e7130013e0127805c0f104124829108b212241e483b107520e803a43d689e30f3428200208187000a000c297081411e445883978985140045804bb916622b645a88ad1141⟩,
⟨441,0x1bd6d63e7401f80660308124082008,39,0x294862f03280652340427f804609f21ba0373832410040e2444b81b914001eb401d800500063fb8504116000823b4c2971145228c20508b100c911e425dc8b3115b22b445a87d39141⟩,
⟨121,0xdeb6b1f3a00660308124082008,13,0xfe600f23f700dc80c911e400ec4bb916622b645a88ad1141⟩,
⟨201,0x1baad7a6b1f3a223109403a01ce0990248104070008,16,0x48601f02eb85a819ca340401d915522b045748b1115a22cc456c8a08fa7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨201,0x6eab58f9d111883f81f80e807381fc0fa074030816809204402080dc040008,20,0x11760ee807508a3035a032481d904609f013e43d6800500064568472081422c41ba07d39141⟩,
⟨201,0x1baad63e7441fc0fc078839c0fe07d03a01840b40510248110082008,31,0x294c29d85400a9003248550d9f1b342d087468b721ede39cc373887010041ff03d6800322aa45608ae8fee22c43f288a9914d1fb800ec7d39141⟩,
⟨441,0x3755ac7ce883c413206102c0124082021,25,0xc60146c204024d116b14a414ec25304c20a561520001896622aa45608ae915a22b63fb8680916200763e9c6861141⟩,
⟨458,0xfe07d03901840b4058028010406e020,12,0x113e233045d85140a2441e082404f80f5a25943cd1141⟩,
⟨441,0x1baad63e7441e206102c0124082021,8,0x37215003d6915522b045748b11141⟩,
⟨513,0x10007d03a01840b00550280110040005,7,0x41d828903ba117603a84b29141⟩,
⟨201,0x37adac707e03c40cc06102d0124082008,51,0x44b06728eaf19ea06b428f904920f2144c7c888cc1168228c1008e8d1cee1b880e5003c0372032440a08e40f5a00204b2915522b045748b109e313121e685040041030e001400180791fb800ec4c28a0022c025dc8b3115b22d445687d39141⟩,
⟨441,0x58010006102f0170092020,5,0x7fe0a2c14604b29141⟩,
⟨458,0x1bd6d6384041e20660308124082008,53,0x5d702e616a066b854803723404207011c043a41e080f103b211c42308a2049a091623c423d84860920124425980c9130a1cbc5000fe61fb800140018966007645548ac115d1fdc45884bb916622b645a83cd0a0822c0456802080791f4e45042360d0c⟩,
⟨17,0x3755ac7d3683c00fe0660308124082008,26,0x1e08dc0a8000444000d0a138c1eb4004096512cc00ec413915522b045748b1079a030e25dc8b3115b22b400140019141⟩,
⟨57,0x37adac708c82600cc0610248104040008,37,0x4000720cb01c4801b007800208aa8fee13121e6809d818712ee45988ad80050006454c7ee01ca002228208b0115a00822370413914d00f245608ae916222d4259801d9141⟩,
⟨60,0x35919d1cbb04001fa0f1074039c1ae0ba0308144092041,25,0xf9610ce44747288a9e1eae3dbc6300f6510e00c9042407fc07121fe844b915522b0454c8a68b7300063e7001d8fa7⟩,
⟨57,0x1bd6d6382600cc0610248104040008,58,0x7020e371b0436606b80dfd1b882cfc6e885a8029600f00f10f9c16e63fe045f88c208160324451841d083e10380d6811c007223708a38966104e45548ac115d1fdc45887e509890276061c4bb916622b6001400191531fb800ec0e50011229a01e4504116022b401048b51141⟩,
⟨60,0xdd56b1f3a2231074039c13206102d0140092041,15,0x51403e05a819ca20504720005000645548ac115d1a02458801d8fa7⟩,
⟨60,0x3755ac7ce888c43500f107382640fe0610280124082020,32,0x11e02c841a4851f06484124615907909341458478847b09201244259803c0f5a000c4b2896622aa45608ae879a1fb834048b1003b228234307d3846c⟩,
⟨57,0xdeb6b1c0cc0610248104040008,37,0x8ba062c03247230f5710e021203fe03890ff4225c01e111f1d6a3a946830d0119d400e44b3115d1fdc45884c491531fb800ec0e50011229a01e4504116022b401048b50fa7⟩,
⟨17,0x6f5b58e0660308124082008,30,0x24d0c2b1a0c340425304c20a56150001c81ca1fb800448a68079141045807f7115a0f5a259801d915522b045748b1116a008245046860fa7⟩,
⟨57,0x69b03500f107402a4132087,3,0x2ecc5421141⟩,
⟨60,0x1bd608003a01500660308124082008,35,0x1e682768a08208c45801228f8713b833d467b05c9017a16a833d8148007601040bf80050006209c23585440f5a1c8047208f2229a454c8ab801122c445a88a08fa7⟩,
⟨60,0x1bd608003c41d00660308124082008,17,0xea5038e00e4542003c22d4454c675003b12ba05fc8ab8011000a000c4138fa7⟩,
⟨64,0x1bd6d3603f81e20e90330184082008,22,0x276879a208c282081d9164009617244c685aa0cf63f4c6fa09a40076001400185440f5a1c808a69141⟩,
⟨121,0x37ada6c07f03f01500800308124082008,31,0x133439f849b11f0039c39503b213b427643978245211642445000a08208c41148221160026e17244b001490b5419ec3d6800500061c808a69141⟩,
⟨189,0x1bd6dd4e9b03341980b003f81f80f105c02a413209104382000c2020,13,0x8e001d22e7c44b8c30154e2594769914d150845047d38d0c⟩,
⟨201,0x34d81100480184092041,10,0x1b704f4064815103d68720228a45188a69141⟩,
⟨189,0x37ada6c0cd06602820fe07e03c41520990400184092041,19,0x45805d080bd1860032483c10122090411c2a207ad19d400ec769914d1508000c8a08fa7⟩,
⟨233,0x37519d00d483e4132088,9,0xc30174030a47fb0ed3216043187d39141⟩,
⟨60,0x6f581e20660308124082008,47,0x191c1b70586065034005d006d1167c2be837304f81400282007480bd2160434486590c614b000e46e38a840be801e47f30a0c0078010002085440f5a33a80bf80050006209c01d87201d9c3b4c8a6915322ae00447d39141⟩,
⟨17,0x37ac0660308124082008,31,0x31544dd81490f342e80504032822d02a001d00ff4139826d04e309c900783b4c4ae914d02fe454c8ab8011008245a48b5003b000a000c4139141⟩,
⟨60,0x6d435e9ac6d3603a01520660308124082008,49,0x8431ce606744548aa613021f343e982550a28093c0c388e012e63fb05cf889721642e808630a0c14b002fc5860c5502d800144b2905620f415107698cea00762a0000183280740453466387ad0b4217d00649015002234307d39141⟩,
⟨64,0x3e81740b0054828013209104381840a2049,8,0x160839cc55e8805112e34307d39141⟩,
⟨64,0xda86bd02900f305d02c01520a004c824410e0680330184092008,10,0x454880d0f9809541280040030e25cc7f60005⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨60,0xd3603c01520660308124082008,36,0x1b241ea44de8df8008037c86f809a4007826d82d085f40076000c4b2902e20ac3b4c4e583280740032480a8011228845148a308e4138e257466387ad11e445347d39141⟩,
⟨60,0x69b01e00660308124082008,48,0x13aa27244ee017719ec2e8452410af22ae341858d85d5134808c4506004b026e17244b005aa0cf600f047203281396271c54003a012ba33a839008f21da60324663914d0f5a00ec0028003104e405481f904a002245046860fa7⟩,
⟨64,0x358e14807802e814009904881840b00490220104052008,20,0x146c225c3508255015c17544ea89e2138e25745290a8019fc00ec0018d0812ca3e9c6861141⟩,
⟨65,0xdebec8b5379d00c802a014009104401a00b00490220104048008,16,0x2c0b6818a8b7b153c225c438025504a600ec002800320ac455c8ae83a0⟩,
⟨121,0x6f5f645a9bce806401500a004882200e806102c0144092041,17,0xb8309482a78096087010900c543fe07fa112e00ec002800322ae45741d01146⟩,
⟨64,0x37afa9b07802e81500a004c82440ca06102c0124082008,47,0x4b025208a3064a1f341bf8a010a28093c1ee8079141834184c089a4008214b847911460b5001005270c2b15000e8082b107a19d4342067f003b1a1445684b291570276061c002800322aa45608ae89c712ba3e9c8a08d0c⟩,
⟨65,0x358f9d00a004401e00a8050026412006102c0124082008,32,0x1a0c28304d204f119a6036c014838902d40c9033991450e4023c88a307ad000a000c6750d0812ca33f88aa915822ba271c4ae852b12cc00ec7d39141⟩,
⟨64,0x1bd7d4d83c01740a805002640ca06102c0124082008,19,0x2b82e305a8008201003d69015209427544f10d0812ca455c8aa915822ba271c4ae9141⟩,
⟨65,0xd6383c01320900308124082029,12,0x15c16f84ea89e21a1025948aa915822ba271c4ae9141⟩,
⟨65,0xdebeb1c1e00a805082641200650308124082008,24,0x5d615f024d8083004e07d40fd03890ce60ca039005a80082405409d8005000645548ac115d138e25742a41141⟩,
⟨65,0x6f5f58e0f005402841320650308124082008,18,0x2ea81730b500c4c19403a0008200140018966007640fc8aa915822ba271c4ae9141⟩,
⟨64,0x7802a01320660308124082008,25,0x28f0b4a1a2870c0e31008001048aa9158054225dc8ae89c3138e25743d68827207e00448ad115722a600f01511141⟩,
⟨65,0x1ac709403c01500980248104052018,11,0x45608aa915d080e271c2ea81540f5a00140019141⟩,
⟨64,0x3c01500660308124082008,24,0x22ba271c8ac01ec22aa16a00209146084010380200966007640fc08e102200220014001915722a600f01511141⟩,
⟨121,0x34de0f00308168092008,6,0x8ae89c722b007b08aa82a2⟩,
⟨189,0x69bb4800fd07b03c81d00d706683181740a904c0244082018,21,0x582198018dc6f50e072254312c86490c7218c2b6420b0a81000617d06e8914608403fe001d9141⟩,
⟨189,0x1b2207802600e00660308124082008,52,0x44221419203f9006802f4424018f076c22fc7ce0b7312ee262c4dc89c3202a4568020041f228e45182100715083a0ffc8ae8fee081601e40750186140206480d3115722a6060040890560078209c207011c20440044002800312cc00ec8a08fa7⟩,
⟨189,0xd9103c01300660308124082008,37,0x3ef08f412c4278850c0a2419c84000798017a20440d307ad12ca209c825107a22ae454c01e03f007fe45182100079081c04708110011000a000c4b3003b08d834308a08fa7⟩,
⟨233,0xdebec8f5360b705802a413009103881840b004902080d8060008,47,0x36d83e10e8c00341b3c50084e121a22bf009682cd06fc12ac86304bd07de2b646fc847a13be1450289024c12ca40b883d0dd1084010748b108000e8c13c41f8096600760470811000520941e603d68b3e000611b06861141⟩,
⟨325,0x37afbabd4d88741d00b705802a413008003081740820360180074030008,30,0x6db0e8c0f841b3c00d0afc1402138420d012d059a12d025584b7000a40b86e8874609e20fc04b3003b20941eb459f000321a245042360d0c⟩,
⟨328,0x3647a40cfe88742020f206c02c01520a6048810407e01f,13,0xfc0174e2b887fd062114121318266803b22c41d185408003⟩,
⟨189,0x3c01300660308124082008,72,0x18de3c847468e8516fa075436780f310902a6857e0145025612f41f7814821cc434475290c615b229706fc840a102a23800748b3e082c2a04371074601ea137827886720f30271c8b100bd0e2a01e48a6114607fe1074210040e07e01eb40040965228e25984139015205c412808e102200220014001915300783744020003b08d834307d39141⟩,
⟨233,0x69bb3a214007403601520990400104060020,7,0x1b0c3a304de09e21eb40019141⟩,
⟨325,0x69b81e40a904c8184082021,9,0x5390a5815203d68dd100762a100019141⟩,
⟨328,0x6eaf645ac7079039c1b00a904c82040c2041,34,0x24d0e0308f612cc71708e41b3436088938fd819ca2ca45d40ba513f628246830ea50f321e6850609661ba22a104dc895d00763f2859f8003228234302360fa7⟩,
⟨329,0x11806601ea0d805c0264110041,7,0x2bec5cb0f93195000ec0018fa7⟩,
⟨455,0x1bd7dd5e9bb3a20e807383601520990400184082020,35,0x15ac18584d50dde13f050483490dc41c207ec0e8c13d437a80a4912a219643248630ba814b01a2835080e90f5a410c82505f41ba200ec4ae8a841f942cfc0019141⟩,
⟨458,0x6b1f3a01600a403c01ce0b005482640ca06102c0124082008,38,0x3e688c604b014507ce03891bd40ca00a489b614b037445420003028a45548ac115d029034288ad0d0812ca3b4c8a21145228c44b067288e411e4271c4dc895d19fc00ec7d39141⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨60,0x1e00660308124082008,45,0x2907120c902788c330d42072846c914511e445180e38148028a45548ac0977131645744dc89c3138e342867f0d0812ba02f4020115a22ae454c01e07ad007600140018965104e4054825105620f400448a08fa7⟩,
⟨64,0xa003c41b00b105482640c2041,20,0x9b8283036f0eb5164c38007020b28184231446d98db20a861a840018cea1be800ec8a08fa7⟩,
⟨189,0x1bd7ce802000a00410180080022008,8,0x9e200a43d68005000640548251141⟩,
⟨453,0x37af9d010686601b00a904c82000cc04101f00dc05c020,25,0x1c515f40fb05cb00b20948126c25586a709fa1ba03d68008000a408882505f4228c0ca05cf8a84000633a801d9141⟩,
⟨455,0x69bb48019807403801b00a9050826412004101d00d805c02c,16,0x1836327068b10c0172c1b085930afa0bf81eb4675003b1508000c6861141⟩,
⟨453,0xd63e9bb3a00d805482641000660308124082008,41,0x116209f4239053180be19502e5857c84bf099207140e3836106c602f44b2902e228c23c88a1052e071205c81d00328173e29607698df4008000f08250011150833a801d800500061c807d39141⟩,
⟨453,0x6b1f4dd9d006c02a41320660308124082008,18,0x6c88b3814c63a9450601c51da633a86fa003b1508000c020003c209400447d39141⟩,
⟨455,0x4001d00d805802a4132041,12,0x172c328857f0b38175029907528cea00762a100018fa7⟩,
⟨458,0x358fa6ece886a02020f105802a4132041,15,0x18f07e1868a0dc42cfc52d0b5516422ea06750df400762a100019141⟩,
⟨482,0xd63e9bb3a210107d03dc142099033018409204101b80c4040008,37,0x7cd1154096028a08c2100a239046c8f851ce625dc18b8f9c1d1a45981ba898922b6458827e04fa0dd01eb44b289660076209c825105620f4004401e0a0c22b445348a08fa7⟩,
⟨233,0x358fa6e06c02a41320660308124082008,46,0x64e0c1b172c345857d06c30dc40788618068a01d22c4c0a28dea1bd234900a4912a218242b889690b02196432486510c6039407143d6896519d42a100018a0c1fce3f980e38040209400446fa003c007634307d39141⟩,
⟨453,0x1bd7d37e6e81f80a904c821c0c2049,15,0x28040cb116211dc457424b0d4d22b02ca08aa8005228234302360fa7⟩,
⟨64,0x6c02a41320660308124082008,25,0xb9f065029601d00ed3019245348a9915701d207147f301c70080259880a904a002233a86fa003c00762a100019141⟩,
⟨233,0x1ac60b004401e20e804c822010006102c0124082028,13,0x50610e421286398c71017e03242a2114d22a6455c3d69141⟩,
⟨453,0x375614008083c40c205802b8124082020,11,0x2008373850e09f425945008fe614123f9c01d9141⟩,
⟨233,0x8082a41320660308124082008,48,0xc428d824d1153161812982a204c20a5615200e288d6114c2394245898503501cbc500916212de34040748fe614181eb40028966202a412882b107a212000442fa0df400782a1000188e019ec33d4020003b1f4e34308a0846c⟩,
⟨453,0xd3704001e20a904c8184082021,10,0x8960ebd161a05142a18548000633a86fa003b⟩,
⟨458,0x46010007c83a01b2099,5,0xebd1a0044b06750fa7⟩,
⟨482,0xd91e9b846214008003a01ac0d405c02d81600a90440184082020,29,0xa090f34350827f1138220c34706a687082250449c7018e061d7a3fb059e8d8214bc2ea06b807ad0076000c4b290cb22c43e9c6861141⟩,
⟨541,0x1a6e11883c41620a9,5,0xc211b8831446e29141⟩,
⟨64,0x2a41320660308124082008,28,0x1a0207888ab821d22a62ecc5ad90cb03940714074915522b033d467b0d0200802a106fa07ad00064128008803c19d400ec7d39141⟩,
⟨233,0x6c8846214009404401e20d905802a01320610248104040008,31,0x49c06889dc148208a84720c300b7a04dc2e48a8011e43b4c4b005aa019245348a991571f0a1eb40028003215e42d44700cf619ea00ec8a08fa7⟩,
⟨209,0x37afb23d3608c41e20b005402641100610248104040008,33,0x2170956039c4ec0c7701a2174c5208a0909cc08a811a0c300f3416f409b85c91da625802d500c9229a1eb40028003202a40fc82510af216a45888a08fa7⟩,
⟨453,0x6f5f591a9bce808c41e20d606a02e8160099048822010e0650308160092008,18,0xce8981114c212012a806218e2225c5208c3020ac42d48ab8187000a450c8a08fa7⟩,
⟨453,0x1bd7ce808c42000f106c82e81600a804c82200ca0610248104040008,36,0x408280416d079903f002f4424038902d419041920673038a45143901146000a000c41388e019ec33d48aa91581a0400ec8b1115301a203a4825103f202a261c8a08fa7⟩,
⟨482,0xd646a6f3a21900a404a01e20b005402200ca0580248104030008,14,0x520087007fa16f8129804b0b9c16a08aa9158030e00140019141⟩,
⟨209,0x11884001b20b004c82200cc0610248104040008,25,0x1c51da607884b7915722a6034482b011c2044001400190a911c0340801d80e9008000f0825103f202a00448a08fa7⟩,
⟨233,0x35919d011204402000f107402c01500900308124082020,18,0x71e0870109002ec32083240ce645143901146000a000c8aa91581842454c0649141⟩,
⟨209,0x11884001d00d905802640cc0610248104040008,27,0x12c2df05ce0b5003a44b7915722a62c5c0648bc5150003440028003202a40fc008803c19d401008aa91581a0400ec8a08fa7⟩,
⟨209,0x8c42000e806c82c01320660308124082008,24,0x12de07888ab91530a76151029700d11a0423803d6803b207e415808e102200220014001803c008042a47d39141⟩,
⟨453,0x8c41b00990440184082021,12,0x934292025304c20a90000c4b30cea007645046860fa7⟩,
⟨482,0x10e86601e40d80500264110041,5,0xb1d14a000ec0018fa7⟩,
⟨535,0xdd5e9bb3a2231114889028012807e83c81e20e8058026412e04101800a4040008,28,0xe8c2ff071c84e01c06308430b061d18ee180072c822c14121b881118e7315f42a7c2bc822a026e0014001847c0f5a17248a0846c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨535,0x358fa6ece888c42000e805802641100660308124082008,58,0x41b00311ce625b02b88f680768138057c0616141218003cd022c09bc1b382fc8f7f193c328c1e50b96042e44a88938eb01ff02818273047c12e417382eb8579009608a803e01370b9216a03d68005000640fc8250011008042bc86b0eb5007833a801d81c501a245047d3846c⟩,
⟨547,0x37afa6fcdd08a43e010007f83f41e20e807202c014209903a01b00c204902200c0040005,20,0x76c22bc4098086062e0b0805d08591092393444b8fc81cb24054830115d1fe045608aa9141⟩,
⟨559,0x674443a1b60a0039c1c80a805082640fe06102080c0050020,13,0x6cf1d182d0857d05870dde13c4323879a0f5a00ec0019141⟩,
⟨547,0xdebe9bf3a222910e86d82000f107403601600a805082640cc0610248104060020,37,0x8af062e22fc05d0223109226a03cb88971c9a394072e0fc8141208bc0a60966104e405481f904a223e3ad4675003b130e061c4ba800500063fc04c5116222ba45608aa9141⟩,
⟨561,0x1a6f11208742000ff07883a01740b004801980c2041,23,0x2d046ff0d9a1c462a943cb8e4d1cb83f607e4003b0006259487c911f130e25d48ae8ff0131445608aa9141⟩,
⟨565,0x34de22410e84001fa0f107703a01ce0c805d02c012008704001fc0c2020,24,0x10d62a8c43b89041bfc11fc7118aa518483d344460e571cba39344b290ef21ec43e488f915822aa11b07d39141⟩,
⟨566,0x6b2410007f030813c092020,6,0x23f88770ff825942361141⟩,
⟨482,0x1bd7d37e7444621f908003c41d00d805802a01320880330184092041,32,0x46a1e5c7b78e3c10e208d83cd0a09046230ac345022303c444a88938003104e42bc86b0eb519d400ec0e28ff0131445888ae915822aa34307d39141⟩,
⟨482,0x1ac7ce888c42000e805802641100660308124082008,16,0x1f0c3e707c88fa019f007884c5115822aa085c01d8011007801000688fa7⟩,
⟨453,0x33a023108804001e20e806c02c01500990440184092041,23,0x2e5864e0afb09483e5405480e9065030ac5cf8ed3228645180028003215e3ad4675003b038a34307d39141⟩,
⟨453,0x8c42000e805802641100660308124082008,10,0x8ab915303c445340e29015002200f002000d1⟩,
⟨482,0x1ac9ce885002000f1074039c1b00d706302a014c0960308124082020,23,0x21c48aa82360a3e1e685048d501aa632b489411271f4032d47ce0f8c0f5a00ec4b28ff022c445747d39141⟩,
⟨482,0x6f5f5939d10db04001e20e806c03181600a8053026412c0660308124082020,28,0xb9c05cc2d402232254449c1b60d07062e121858d8f9111ca3e187ca81e212ec2628002800312cc00ec81f904a1f4e45042360d0c⟩,
⟨535,0x3591a9bce8889022010007883a01740b003080e80600290100044010005,8,0x1c78212043800b7040045548ac1141⟩,
⟨547,0x4001fe0f907a03c81e20e807383181700a6,4,0x1b303f547ec0fca⟩,
⟨565,0x3757a6e0cc05002000fd07903c41d00d806b032018c0b0053026412006102080e0060010,27,0x30907270f5c1f9c3ee872c822314121e681888b1d1efe1eb4001896521f2447c75a9127225044a87580ff819d400ec7d39141⟩,
⟨482,0x674446210007402c01320660308124082008,69,0xd371f74343461202231cb2354c57c0a090f3432d82fc8f8c09e008d41920217225444a08938eb01ff025c827305ce0bae11f011a007c026e17242d4115522b007883d6800512ca209c81f904a008042bc86b10b521f244d075a80d1007833a801d8a83150e2a2429d8c2122ae454c0648a80038a000c80a80111f4e34308a0846c⟩,
⟨209,0x46210007402c01320660308124082008,35,0x32b426a112709363e700ca012c117e25d84c50815115e3e5407488f22286078829d8a89150e2a0c54001c51d6a0344002800312ca4054008803c19d400ec0201141⟩,
⟨233,0x23008003e41d0099,5,0xebd1a0c44b06750fa7⟩,
⟨453,0xdd487e0280100074039c1b00a804c8184082030,32,0xa081c14336863b09cc45887c2915722aa454c8ac09601f0c1e747ce0fd81ff03e442a40fa019f039d458f07ad000633a885780e900763f287d39141⟩,
⟨482,0x33a023105881980ca06102c0124082008,23,0x74c12c104e01760e240b9032418be451429707201da6451800400050006405482b001100781a8446b1141⟩,
⟨482,0x7e02000e807382640cc0650308124082008,27,0x173811a05c90b5007888aa91581a0423800e288c4027626103d68005000640fc825001100801a8446b00d101d200ec7d39141⟩,
⟨453,0x3f0100074039c1320660308124082008,26,0x62f0ed3019245348a9915712de33fc0e2916412fa07887e510152094004401e00400d4203440748ebd19d400ec8a08fa7⟩,
⟨482,0x4401e40f107303641620990330184092041,16,0x18bc3b4c064914d22a6455c4b789871f7a3e0c67f8cf519ec00ec8a08fa7⟩,
⟨64,0x1f808003a01320660308124082008,36,0x9b816202d4079d0bf23e787c10fbc1d023fe07c885481d583e8067c0b1e03c445904c68d05038a3af400190152094004401e0cea008042bc35080d101d200ec8a08fa7⟩,
⟨64,0x33a010007403601320660308124082008,52,0x1eca34487fc0a0122c4212040a0815049e1e648ab81d3011a02f420a1153017607d41c4816a01921904192104e18be451410d852e11e43b4c8a30008202a415808e102200220014001803c19d442bc35088d601a203a401d9133225001006861141⟩,
⟨453,0x69bb3a211002800e80600270100044010005,5,0x60001060bd00fa81fa⟩,
⟨482,0x37afa6ece882a00a00410180080022008,15,0x71423e022a0b9216a03d6903f2094022c0fa9015000a000c2361141⟩,
⟨535,0x337423107882c40b6010,9,0xc5f06481268478847b09664504686046c⟩,
⟨539,0x44221d08003f41e20e807003601900ba0540274132041,24,0x166e3e707330f7f190e320c7dd0d801eca34f06898d121a2034446698c9c000633a807491331ff000ec7d38d0c⟩,
⟨565,0x8741ce0de06c035012c041,8,0x196c3e705b98f7f1fae00ec0018fa7⟩,
⟨64,0x3f210007383601aa0990448184092041,41,0x14c0a3e08bc3cd0a090d4205e811180d100801eb4002912721ac3e407c88fca19d4152058e10af22582a1c5448a85150840fc8250fd3007800ec8ab915301924054008899504e22a000019141⟩,
⟨378,0x358e12807e018409204101800a4040008,9,0x5d709cc08d03d685c9026e00140019141⟩,
⟨378,0xd63e74737414009403f01500a104c82000c20540248104052008,14,0x4579158062e45541b603fd02f411f42e487ad08d415208a0846c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨559,0x69bc2f80fc03301840a8041,10,0x3c88a010920124c45908af22b025d48aa846c⟩,
⟨566,0x37afa6ece802841320890400184092041,11,0x2f41c4867306501c802a4027115002a100019141⟩,
⟨64,0x1f907383601aa0990448184092041,33,0x5a802f408d81178fe6141801008ab915301924240825103f202a00f000888c2132a2c70857827115083ed463c8c211500000c64f0cea225800ec7d38d0c⟩,
⟨378,0xd606402a0090028,8,0x22b03e543fa11430b5416a03fa9141⟩,
⟨566,0x19d008083581420990448184090041,31,0x1b9c1ae839e13c6271081d916a208c41148250ece12c01fd08ac0f950650450c3d6803b18523084540095d22ae1fd80bd0a84150a000c5061141⟩,
⟨566,0x2020d505082641120660308120082030,22,0x7f304e6138e22c84bb115d22b01fd08a682360f5a00ec461054812ba17240bd0a84150a000c7c61141⟩,
⟨581,0x33a39ba0fd04001ce0d506403181740a805302841320610240104060008,37,0x3960dce078806309ee044645a818b848609263f684e388b2115e25d84f2115d22b01fd08a68005000623087c80f91132a33a801d854812ba1fd40bd0f8c22823e9c2360d0c⟩,
⟨582,0x3757a6c07f02a00c2041,7,0x25803cd104a141245a83d69141⟩,
⟨586,0x6f5f69db21d3667403f20fe07202e814c0a104b01c00ca06102080c0052011,22,0x31b8d400d8818043690e8c018003081aa07ad00760014001912721ac436c89605c90e403b386861141⟩,
⟨48,0x3f2100078839c1c00d506403181500a604c82581200610240104060008,60,0x1c7a212044b80b7006041e0809102920e04120823904512c01e68504024a11ac25dc1c208a30fee458812302231fa61eb40029120225423087c80f911f9426546750548185230a04ae91570fec05e847903280fe845607ca9143048a3ed46108b1c215e44b001d8003225a449c7c61141⟩,
⟨48,0xfc839c1b00d504c82580c2041,55,0xe5c37382250184405412304e622d427004df80300fe845607ca83282286091411b007c0b9205e88ab87f60fea01004ae87ad000a44b48938f8c1f2026542a40b1c04e22a1c5448a85150830a07da8c7918422a005cb10af00063278675112c007645047d38d0c⟩,
⟨64,0x118839c1b00d506402a01320900300120082008,65,0x63e17b039405f20d110ada17904d208970948183c300822a0468089401e80c0209440fc80a88d622d422608a2896e22c44538194072011e4451848509571d9c10448a6807c026e17248ab87f402f41fd83d6800511843e304ca846a0a902c7085780031f6a25588ac095818f2308464f0cea007634308a08fa7⟩,
⟨539,0xdd5e9b03f210007f03c41d00e006c03201500990480104040008,24,0xc7c086c3a104a409f600f48251015141245a83d680050006449c8940c210d3e1c802e485aa228a45188a69141⟩,
⟨539,0x1a6c0fc83c41ce0d806a826412c041,57,0x84a1c7a225c01508d60172404c45585d8207a23844ab89521288458810d82231fa61eb40029127224044a84610f901f2215205438a89185001005428271082211a87da8c79184200c02d5069f15002a105cb0c9e19d423c8194114d163842bc896003b000645047d38d0c⟩,
⟨566,0x3755a6c07803801500900248104040011,13,0xb9071417504e31162000a000c614114d0b541a7c8a08fa7⟩,
⟨539,0xd3607e41ce0d806a826412c041,39,0x17504e38234054040fc80a916a046c086c09b85c906501a7c2d5114d0f5a00142a40b1c185031e4610804000602a105428a80000609c45cb0c9e215e33a801d912c1f4e45041510d0c⟩,
⟨566,0xd6383801500a104c81c40c00540248110082008,20,0xf98094006a038a11300ca047905a8103a0550002800312ac242881f905622d445884ab9141⟩,
⟨581,0x3591a9bd37674039c110078839c1bc0c605402841320900470124082008,14,0x4360f551ede21c042400bb005419cc1940720000a000c2a41141⟩,
⟨586,0x3647a6ece882a01420720248104030008,10,0x2e9804b0b500ff40028003207e45a88b11141⟩,
⟨48,0x7e41ce0d806a826412c041,63,0x1e5471e0d4510e0212046b0d17017600a83398898048a0ca039008f2049426c04e38236202a061c8b5096e22c424284ab915722a6086c020095812ac00c063c8c2115082a145448a7f150009c45cb0005225243d4883112711843e307c8099508d433a864f0548163842bc896003b00063e9c8a08d0c⟩,
⟨539,0x37afac8ce807381e20e706f031816c0a8050826412008e024810403e008,13,0x1153048a02ac80a800500061520194067322aa45603901141⟩,
⟨539,0x19d00e703c41ce0e006f035419c0c605b02a014209e04c824011c04902080b0038008,32,0x4818041c4017722a621c88ab895712a44588008916a043619cc8aa91581f2a12fc194072022861eb400280031f183e404ca85481ce630a04139141⟩,
⟨581,0x6f5b58e0e00330124082008,4,0x12ae4588008916a⟩,
⟨588,0xd37674428012805b02a01420410160090030008,11,0x180023e022c0b500ff437107ad0a901c182361141⟩,
⟨209,0xfc83c41ce0e006a831818a0b605402781320900470124082008,53,0xfe601a208bc4ab024c2120412881f824522ae454c8a6821b1c903c3041390f521c623084ca846a1fa612dc2af061d1a8a39706c01128224044a86c20d7f1f94321c6880d0d216a2c7085780031cd4308464f0f9119d400ec8960f8c220c449c7d38d0c⟩,
⟨539,0xfe03f41f20f407883b014209d,3,0x34487f30d0c⟩,
⟨601,0x34de22107e03801b80d504c8198090041,5,0xced0f2e25583fa803b⟩,
⟨588,0x1ba9d3767441fc0fc07002d81500a103801980900410160090030008,30,0x396048a0e30422c500079d1302260030010452094255c2e5022c04984588025866c0c7616a01fe86e222ae454c8a687ad000a000c2361141⟩,
⟨189,0xce809981fc0fc07d03c41c00900308120082030010007c022008,12,0x22c40e148b500b1017a0e583ce87ad000a000c6149141⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨64,0x3f20f107383601aa0a804c8240082008,64,0x1ed03c607270bb9128a010005e8377097e0ca08a1024c04b23b3010d80d11cb8361030e8d801afe15786438c8c1a2034446868e6a18f2308461487ad216a44b48939133225043ac890112a1f223f284ca846a19d432782a40b1c215e44b054f8a8316002be47398afa0060000c4e88fd3007645047d38d0c⟩,
⟨189,0x7e41e80e405d82e0150094,8,0x190e35f468d0d1b1c3044b08940d0c⟩,
⟨209,0x4cc1c807d03c41d00d8064831818a088,5,0xf681e303cc45dc9141⟩,
⟨64,0xfc83c41ce0d806a82a0132041,58,0x3c4884c22c425607b4097622ba39208ac0f0c00e60344766021b1cb836106c00d7f190e32306880d11008034347350c79185602f400290b5225a449c8719133225043ac890112a1f223f284ca8cea193c2c70857912c15062c0057c8e7315f400c00018fd3007645047d38d0c⟩,
⟨64,0x7e41e20e706c0354132041,14,0x6108dc215ac2ea00200fd30076449c865912c15062bf80180003⟩,
⟨189,0x3f20f007203541760a604f0264110041,30,0x45108ee22ae23587da9153175037dc618914d017a308824b0ed30f5a449c86588c21f203e446750c9e163842bc896003b00064504686046c⟩,
⟨209,0x3643a6ece886d81fc0f007002f816c0b205482640ac05402080c005c020,20,0xc2c138030006ef20941218504916a114434288ab91530e101b048a687ad000611b06861141⟩,
⟨209,0x6c843f20f0074039c1c00c605d02d81520a6052827813208802a0104040016,43,0xf400e59042206a411027004c90dd01880373115322ae228825f88f201a23f604f50d9b1c5c18dc68c8dfe11ac1a846c10b28175017d03d6803b00100014001912721ac432c4ca8e6a225845046860fa7⟩,
⟨171,0x69b32ec0f005b02a012004101d00c0058024010007c038011,22,0x44802e009b0009081c89c60acc0bac13a916a04c8131030080ab0dcc16a800280031ce630a08a082a2⟩,
⟨218,0x1a9cd36872028011e08803c01d00e006c031811005a02b810406002f010007c02c011,20,0x1b41fd04708bb9110c225c27882dd011e0b7c26302eb0f5a0014001915922ae454c7d39141⟩,
⟨218,0x67403f20f007603a01c00dc06c035418c0bc05b02b815009e04c82401100410160090038016,52,0x9cc3b743c201e814180a2813204dc0dd015f030f80da209440fc8189015119c45a84510d0a22ae454c0558673228445548ac0f95228a12fc194072011e4450c8a307ad226644a0875912a11843e307c88548163842bc896003b000630a01511141⟩,
⟨588,0x69bb3a214009b02d815a0a80508104030016,16,0x79c1598353860009c011f03a206e207fa16a03d685480c3a1c182361141⟩,
⟨601,0xd3783c01c0099,6,0x4e3915d12ba45604ab1155⟩,
⟨588,0x6c873a20f007002d815a0a80508264082016,10,0x126104a208645a8685115722a645342350259⟩,
⟨171,0x7e41ce0d806a82a0132041,68,0x46c241448511570078454c3fa0073015645607a386731f2a451406d04bf06501c808a191460498384430e8d801afe001489508c21f183e404ca854807d82c006140c2b096e1f086460d11225015786438d101a1a42d458e10af1cd42be87c8825918f202f457c8afe150600c00018fca193c33a801d912c008045047d38d0c⟩,
⟨48,0x3f20e706c0354132041,35,0x3446fb80ab190e34406140d0d1cd431e461580bd00802be45800afa15fc2a0c1f600300a902c7064f0cea0006449c85790b5225823087c80f9100763f286860fa7⟩,
⟨64,0x8c41e00e807383801b00a904c02440a8041,35,0x13a8825079822d445544e3916222b00698457844f089423b820e8534092c353462686a1065a2b781d000050006432c8ab9153198e1eb47da803b22823e9c686046c⟩,
⟨171,0x69bb3a39bacbb83c013008002a0104060020,16,0x22d441288b10431034c107c47880050006455c8a98cc70f5a451c8a08fa7⟩,
⟨189,0x6b1f374141078038013008003081500a0005,11,0x109020701a622c441e08b51048209411b08a08fa7⟩,
⟨171,0x69bb3a21f907803a01c80e005882a413009003881840a8041,28,0xd6e3a303598746069213c426f00bd07260c900558798000a000c89390d6219644b08ab9153198e1eb42980fb500761a846861141⟩,
⟨171,0xd3767443f20f007383801b00d505882a40c2041,39,0x457404f8bb716e02a2008e832402761038478897722d406984e189c0138e02ac002800321d644a87e5099522b4455c8a98cc70f5a3ed40200df71f2000ec8938030118444b08a08fa7⟩,
⟨209,0x1c00d804c01800a8041,13,0x40e089e0688002800322ae454c66387ad1f6a00ec8a08fa7⟩,
⟨218,0xd6483c01c00900308150082020,13,0x393064811fc3cc08f10922271c457915d1f6a00ec2361141⟩,
⟨171,0x1f9078039c1c00d806a82c4152041,36,0x4401e608b509c722c4098c0d30420065a23c88a300ab0d420014001915722a6331c3d6915522b0036806885301f6a01006fb8f900076449c018112c118445041510fa7⟩,
⟨64,0xfc83c01ce0e006c0354152041,26,0x1e02710fe82ea059d00ab22b00368068853000803ed4865912c1184265466380300f5a37dc7c8003b224e2cfc0019141⟩,
⟨171,0x1bd703881b00b404902080e806002e010007002e011,9,0x2ef08da0240067838a000a000c80a846c⟩,
⟨171,0x6a733741f9078039c1b00d505802a40b4041,78,0x50486b60dc41e8013d031206560c9005584b7182a345c4a00f721e2c38344d40c8c1dba3e3c10304ef08f813a022503f82094408880a868222d4271c8b108ae21ac430888b11332250443889588c21f223f288ab915312ca01005ab027119440f205d406371bfc36086b80c210a602b786fb8f90224e45543fa0cc700601eb459d0b3f0006432c896003b054434308a0846c⟩,
⟨566,0xe4071033012408202d0100064022008,10,0x4b4061a201e01d00fb038a0106001400182a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨171,0x35399ba0fc83c01ce0d806a82c0152041,50,0x9018722d4259c4e0023601060c9030009d5081c23c424308f211d202ac3fa1155000a3f284ca915a22ae454c66387ad167409c42af03c817502cfc31b8dfe1b0435c0610853015bc000c6fb8f900076449c865912c006045042360d0c⟩,
⟨588,0x8a41fe0e807382bc112041,5,0xa8a1c703f6001d8003⟩,
⟨171,0x1a9c0fc83c01ce0d806a82c0152041,3,0x45280559155⟩,
⟨171,0xfc83c01ce0d806a82c0152041,38,0x4738ed70f4027b85048493138e4588457897622ba4560055824c1bfc30846c10ade16ac35c05d4112a219644b08969133225023084ca8df71f2000ec8938b3f000601007d3846c⟩,
⟨609,0x353a1f908003c01dc0e807383701b00d50560238112041,47,0x21c4435087a1e2c3c4c7068c8c09243ea465387a013d427b85048a8a04982a24001912a21ea44b488b0fca092642586ff11271a3a3e4401d8a010f2042408b508af1184271c4bb099522c445748ac1133225011b07d38d0c⟩,
⟨609,0xd4e87e41e00e706c0354152041,65,0xe7315ec21345800f681b303db87ec0f7210c227b878b0e0d19183b606c70ca21b1436205d28261182238b868c8dfe1c2c34747c78fb814021e40848116a0926271c8b108af12ec45748ac10cb225844b488b11332250443889588c21f223f284ca8dd11bee3e4001d9127167e000c02000ab22823e9c686046c⟩,
⟨612,0x9f84cc1f908003ec1b80cd06282e814a07a,10,0x4308d8e106827b48969127226644a08a08fa7⟩,
⟨612,0x3f20ff078039c1b00d505782a414a041,65,0x1990e20271c84488ae113a2264249848a13b409907860c8c1ce634e03fa0af61ed034345b80b001edc35586cc0ee81dd63f607dc8a0a216a44b089c10e3225023087c88fca132a455c8a98cc70f5a06ac00280301ba237dc7c8003b167e000c02002611b10328868c8d82224e38c471700ab08d83e9c6861141⟩,
⟨617,0x1a9c0fc83f81f60f007403901c20d505d02b014a098048010406002e,50,0x27087a00894185838800f50fe8271c14c1089201e41105ba08ae113a226c7068493091427686c70f8f140c27b8692018e007644b48939116226644a0875912a1184455c8a98cc70f5a06ac00280030a6045288aa82a208d83e9c6861141⟩,
⟨634,0xd91e9b83f20fe07e03c01d00b10548260110041,19,0x19b432286b32094273c31d8a0922d4271c8b107ad0076000c89390cb22581a848a08d0c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<67 then (if page<33 then (if page<16 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x8e011802280440086010801f803e007a00e801c0037006c00d401a0033006400c4017802e005a00b0015802a005207140140027004c0094012002300440084010001f003c007400e001a0032006000b8016002a005000980120020003c007000d0018002c00500090010001c0030005000800080008000 else 0x11402240440087010c0214042008301040204040007f00fc01f403d807a00f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004c009601280248048) else (if page<3 then 0x19e033806680cc0196032806400c7018c031406200c30184030406000be017802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05680ac015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b else 0x2240444088010f021c0434086010b021404240840107020c041408201030204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a007380e601ca039007180e201c2038006f80de01ba037006d80d901b0035c06b00d501a8034c06900d0)) else (if page<6 then (if page<5 then 0x2ac05540aa015302a405440a8014f029c05340a6014a028e05180a20143028405040a0013f027c04f409e013b027404e409c0137026c04d41008134026604c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a0113 else 0x33c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031a06300c5818a031206200c38186030a06100c18182030205fc0bf017d02f805ec0bc817802ee05d40b9817202e205c00b7816e02da05ac0b5016902ce05900b1816202c205800af815e02ba05700ad815a02b205600a58157) else (if page<7 then 0x3c8078c0f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607240e401c60388070c0e101c1038006fc0df01bd037806e80dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034402f40d081a0 else 0x44e0898112822404440884110021f043c087010d02190494086010b02150428084c10902110420083c107020d0418082c10502090410081c1030205040608080f1020003fe07f80fe81fc046c07ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e5))) else (if page<12 then (if page<10 then (if page<9 then 0x4da09b0135826a04d0099c133026504c60988130025f04bc01e412e818004b8096c12d025804ae095812a825404a609481288250049e006c122801100780938126824b049209201238244048609081208240047e08f811e823c047608e811c8238046e08d01198232046008b8116822c045608a81148228 else 0x5640ac415782ae055a0ab015582aa05520aa015382a605480a8c15102a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f209e013b827604ea09d0139827204e209c0137826e) else (if page<11 then 0x5ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05740ae415c02b7056c0ad415a02b3 else 0x6700cdc19b0335009a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a0632085c18c031606280c4c189031106200c3c187030d06180c2c185030906100c1c182830406060c0017f82fe05fa0bf017d82fa05f20be017b82f6)) else (if page<14 then (if page<13 then 0x70a0e041c0016806fa0df01bd837a06f20de01bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036806c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d481a88350069e0d381a6834c06960d281a48348068c0d141a2034106800cfc19f033d06780cec19d0339 else 0x7940f241e403c7078c0f101e183c207820f001df83be077a0ef01dd83ba07720edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1ce839b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40386) else (if page<15 then 0x818102c2048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f700820fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb else 0x89c1134226044b0894112422384460888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac0bb042a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207040d)))) else (if page<24 then (if page<20 then (if page<18 then (if page<17 then 0x9221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847508e811cc239047108e011b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a61148228844f else 0x9aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ac095612a425404a7094c129425204a30944128424f849e093a127024d849a0932126024b8496092a12502498492) else (if page<19 then 0xa30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a0e14180dc88120a06140806d05010a0013fc27f04fd09f813ec27d04f909f013dc27b04f409e613c827884f009de13b827604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426b84d6 else 0xab8156c2ad05590ab0155c2aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8415042a0053f0a7c14f429e053b0a7414e029b85350a6814cc29905310a6014bc297052d028a14ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d0519)) else (if page<22 then (if page<21 then 0xb3616682cc8598017e165c2cb05950b28164c2c9017a0b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d else 0xbb8176c2ed05d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617242e405c70b8c17142e205c30b8417042e005bf00f816f82de85bc0b7616e82dc85b80b6e02b82db05b50b6816cc2d905b10b6016b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c) else (if page<23 then 0xc3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd else 0xcc2198032f865e0cba197032d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c8e191432186420c82190031f863e0c7a18ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f0269))) else (if page<28 then (if page<26 then (if page<25 then 0xd501a9c35306a50d481a8c35086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486860d0a1a0c34106810d0019f833e867c0cf619e833c86780cee19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca19903318662 else 0xdda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86dd0db81b6c36d06d90db01b5436a06d30da41b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a9) else (if page<27 then 0xe621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0438006ff0dfc1bf437e06fb0df41be037b86f60dea1bd037986f20de21bc037786ee else 0xee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd03998732)) else (if page<30 then (if page<29 then 0x156099001801c70f5608d40b6024c029209e800187a70f4c1e943d207a30f421e803cf82460f3a1e6c0a4079a0f321e603cb82310f2c1e543ca07930f241e403c7878e0f1a067c117878b01a21e203c3878601921e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba0773 else 0xfda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f761ee83dc87b80f6e1ed83da87b40f661ec83d887af00761eb41308040) else (if page<31 then 0x106220c0417882e105a20b0415882a105220a04138826104a209041188211040207c40f081d1038206c40d08191030205c40b08151028204c4088810101e2038406880c101620244040807100c20144020802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee else (if page<32 then 0x10ee21d843a887410e621c8438887010de21b8436886c10d621a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442b885610aa2150429885210a22140427884e109a2130425884a109221204230845108621084208840107e20f841e88391070081041b8836106a20d04198832 else 0x117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a88941124223c447088d1118222c44508891110221c442888411062208440888010fe21f843e887c10f621e843c8878)))))) else (if page<50 then (if page<41 then (if page<37 then (if page<35 then (if page<34 then 0x11fc23f447e08fb11f423e447b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e511c8238c47108e10f60238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a230c46108c1118022fc45f08bd else 0x128c25144a209431282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125824a84948927124c2494492092312442484490091f123c247448e091b1234246448c0917122c2450489090f121c2434486090b121424244840907120c241448209031204240448008ff) else (if page<36 then 0x130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a8094f129c25344a6094b129425244a40947 else 0x139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136a26d008a89b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099e133a26704cd899a133226604cb8996132a26504c909911320263c4c7098c131626284c48988)) else (if page<39 then (if page<38 then 0x141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb else 0x149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c143628640b30a1802e8285c50b0a15142628485088a10141e28345060a0b) else (if page<40 then 0x151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a629485288a50149e29385268a4c else 0x15a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad05598ab215622ac0557816515582aac5550aa915502a9c5530aa415462a885508aa0153e2a7854e8a9c15362a6854c0a97152c2a545498a9215222a405478a8e))) else (if page<45 then (if page<43 then (if page<42 then 0x162c2c5458a0b1316242c405878b0e161a2c305858b0a16122c205838b0616082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c57301bb15ca2b905718ae115c02b7c56f0adc15b62b6856c8ad815ae2b5856a8ad4 else 0x16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cd859a0b3316642cc45980b2f165c2cb45960b2b070400e45950b2916502c9c5930b2516482c8c5910b21163e2c7858e8b1c16362c6858c0b17) else (if page<44 then 0x17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e145c20b8317042e045c00b7f16fc2df45bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a else 0x17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17502e9c5d30ba517482e8c5d10ba0173e2e785ce8b9c)) else (if page<47 then (if page<46 then 0x184630886108c20183e307860e0c1b1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617e82fcc5f88bf017dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf else 0x18cc31906318c6218c2317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6188c30185e30b86168c2c185630a86148c28184e30986128c24) else (if page<48 then 0x194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c67 else (if page<49 then 0x19d0339c6730ce519c8338c6710ce119c0337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7 else 0x1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c343468600e91a16342812c8d091a10341c6830d040394340c6810d011a0033fc67f0cfb19f233e067b8cf619ea33d06790cf119e033bc6770ced19d833ac6750ce9))))) else (if page<58 then (if page<54 then (if page<52 then (if page<51 then 0x1ad235a06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c0697821b1a5c34b46960d2b else 0x1b5436a46d40da71b4c36946d20da21b4236806cf0d9d1b38366c6cd0d99044636606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a) else (if page<53 then 0x1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc6043a37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab else 0x1c5838ac7150e291c50389c7130e251c48388c7108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be614d86f90df01bda37b06f58dea)) else (if page<56 then (if page<55 then 0x1cde39b87368e6c1cd639a87348e681ccc39947320e631cc439847300e5f1cbc397472d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c92391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d else 0x1d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e741ce639c87388e70) else (if page<57 then 0x1de83bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9c3b347660ecb1d943b247640ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb2 else 0x1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2a1e503c9c7930f251e483c8c7910f211e403c7c78e8f1c1e363c6878c8f181e2e3c5878a8f141e243c447880f0f1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b0ef5))) else (if page<62 then (if page<60 then (if page<59 then 0x1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b else 0x1f783eec7dd0fb91f7006387db8fb61f6a3ed07d98fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c) else (if page<61 then 0x1ffa3ff07fd8ffa1ff23fe07fb8ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd else 0x207e40f881e903c207640e881c9038206e40d881a9034206640c8818902f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440007ff8ffe)) else (if page<64 then (if page<63 then 0x2102420083f907e20fa41ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040 else 0x2186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4234845908a211242208439086210a42108419082) else (if page<65 then 0x22064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c4 else (if page<66 then 0x228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e44188829104 else 0x8b5116922d0459c8b3116522c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 38, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4262) : wantedMask i=outRhs i := by
  by_cases hh33 : i<2112
  · by_cases hh16 : i<1024
    · by_cases hh8 : i<512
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
            · have h := outPg448 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases hh12 : i<768
        · by_cases hh10 : i<640
          · by_cases hh9 : i<576
            · have h := outPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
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
        · by_cases hh14 : i<896
          · by_cases hh13 : i<832
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := outPg832 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
          · by_cases hh15 : i<960
            · have h := outPg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := outPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases hh24 : i<1536
      · by_cases hh20 : i<1280
        · by_cases hh18 : i<1152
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
            · have h := outPg1216 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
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
            · have h := outPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases hh28 : i<1792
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
            · have h := outPg1728 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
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
  · by_cases hh50 : i<3200
    · by_cases hh41 : i<2624
      · by_cases hh37 : i<2368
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
            · have h := outPg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
        · by_cases hh39 : i<2496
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
            · have h := outPg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
      · by_cases hh45 : i<2880
        · by_cases hh43 : i<2752
          · by_cases hh42 : i<2688
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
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
    · by_cases hh58 : i<3712
      · by_cases hh54 : i<3456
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
            · have h := outPg3392 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
        · by_cases hh56 : i<3584
          · by_cases hh55 : i<3520
            · have h := outPg3456 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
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
      · by_cases hh62 : i<3968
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4459, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699) j)) : ∀ i<4262, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
