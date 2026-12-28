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
    let pair : Nat × Nat := if page<67 then (if page<33 then (if page<16 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then (0x1b55b02d031df37090b0d200903318a018040200404318a0180411f1805032d02a530e62f1008396008042eea1b02bb166a4020070430e601802f141d10180702378a042503041404081d0705032eab028b3001804f09081003150a0231a2018008381728060301c02018030402e9019d32917f0a07070907090302b301c0201906050336e31c031127020211080202e9019d32b908103c03291009022f32ff55018b100807320f090203c4041c19040303c8041c09100c060203c008241804033782010603c00829130403019d5b30b6260a0180360a0f0702180c0401c1021d030501c30419030531c001c0110f100504019d31c101c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b080304872f8503e51620090707080903019d31c178082f112018070903048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c0303060902432eac02b301c02f100c05080203ad04030c3d050337930b2d030336ee04350305040321140321060336f22d0803041d060337820c2518040303b00451030401d50a0c1a04042d33cf01a20d2505053793010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d0801018301015c010132c601c0300807210602427e010707130e0408010402040300,579) else (0x30010310100202329601c03f03046e32e8102f100c060208010231c604172107018806033c01031c01030c01032f8502b301e11e080408070103db2fb103a310542018070233815001901c0311060230a40482020601b433fb01b629120e150808021b02bb1601b119100f0703039b3a080715030507080133d973450107071f0702019d5b30e601801f280f0a1001150b0233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133d420180187040233c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c0102380103180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a0704018633a9020f150b3a2f080533a35b19030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301d60a0e02080106070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c07022d02a45b2e9002d6780816310807320c02048732b8084f09010728080236d7032404282506023484671040392f0603049d2ebc03ee100f210719080401c027110721050201c0300f031e050201b55b33e748082f0908030d1c0b0336ef03211304091c03050900,516)) else (if page<3 then (0x36eb2b11031c050233fa482a1d310837070334e807112004035a33de200188040434a601b730030401c0271803035b019d329b7c040431f12a562611050301b5019d32df38030e060301c12611030402e8019e3291060476060a080401c03008030401892d01b534b5040501c1300707040336f22d0b041805022d02a531860183043420210803019d31c1019f21010608071a09032f8502bb01c106040501c00304190404019c2f8503a340180f1110080301c0011f010f050302bb01af14030602bb01c0031d0405028f02a531951008394f1108054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c0011f030501c1061910010e0602019f1c44030334e82024030334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030c050201c116020403ad07050c0728060332c202e901bd0226050332d658280838201f0703028f2d33c60c0401a10604378a09200b040333b101b70719040501c30c0821040401c020020501c11f1807040301e1180608040231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c0901019f210f21040401c020100f0309060101e01008073c0502380102202002021808050300,522) else (0x33fb4202733018060301c001200e04035b33f93801c004042d35ae45030401c038020401b72819030435b235040807050301c039020401f1070106040301c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a20030401b718020533b101be11030501c00f1217040302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080204872f8503ea0c38050336f60c14240403028e34e80722180304070237820c2c020214060102a5328804082f2029070232de78081f2808111808022c0102d032b9082f0c0c20110a0231884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a060201c00f020501c30c111f040301c02f1003110501328804018303024001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a0231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020533d70180080707020f070301e0100b04040333ac10107512050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c3006022f8502b30180402027060236e605300f1c0c050700,574))) else (if page<6 then (if page<5 then (0x1f0140283005032f8502b301804017050301b7010535ab7d102808180602029059019d31e170030c21070f110b0234970807110f050201c11e020401ef1a0807120e060201da071f030401d6030710080719070332c7600187030432fd28580827050401c01f02052d34e942020c306b0c08110a0330fc019008292f050435823801a708090504048631d97b0c370208070302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc019008580807032108014001022d33d901f0080724060232a96e0c0904020801020420020136da28020636fa081904060e1f07010309130903050c2408024330df7a0640210603028f4331df4f121706022eea02d6166a4719060331e643040c0d1006025b028d432eac02b30180370b2d0903318a018040200f090602019d319101800189070b051b080132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c0318060131a4032005033d381f25170a0133d160100309062f16080101e0130c032d050202e9339541081f30060332fd28580f20050301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06025901019d31d7090f21186710180b02019d31a93f20019917060201b532f4087e4905032d33fb01b730181014050800,571) else (0x36e6090310040336e3130903084806012d34aa0401830128060236da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060302e8338e1040200910070436da1c09030436e31804030c4406011b02834902018c09100f080301e010080703410601101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060102d231b85030570502029134a90c041c30060233d2303720040234a2200840381f0602318a0180083817050201f92f8502b301804f05032f8502b30180400f083c0701432d32900a1e37213b08015b30e1029e585827091f0e360a012d018732f26008186e07022d01b532c468185f0f0702019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114020330b0131b87a060859050201f92f8503b3372a3206012e32d650121e37200b31090136f2101904062d06012f853f02fc03053192740c2f180503030c0c150719060231f3206711040231f32070082b050101805b150c030917070236e6240c14040236da301d032805015b01f72f8502b33e423738080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b35d2337092f070231b8018037030401b52eef03da101805032f8502a20191430c050334e8070a0304018732ff01ee0208072007025b02e72eef02a3383523501f24050b00,566)) else (if page<7 then (0xe0220030101c0032c09071206011e0210030101c0201807050d060108080201301002030101892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b0706021009020423050602eb010702e7010702e3010702df010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e0141050102b2150901070a06060311060f09015130100102bd2e6f31d302061f11062f09014f082a0f0101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c0201807040201b7291b04040201c0380601110501338c048a020f07050407050e0a01019d020849040301c020100f040201e0100e010905012c040802051d04070101b1020e020d053c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e019306012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c131c050235a9083851040302e9019d32910a0e100820080335d540450c0f5c060101b732f3612601115b070132d4701037095306015b33af0180030302b343020402db1b3d4104022602b31842040402f63d380952050136da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb06423806064f0801028d30f9511048181f0d044b0a0136da15020436e30309031848050700,564) else (0x318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602192603020c070504180901019d5a30df58683f060232d301a70a0e0a0730070204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c0301f72eac02b301c02018060332f004aa0d070907060201c017240411050101b5019d32a9072f2908291009012f854702ec40140c14100802318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101b532a50180610607163308021b02bb186027084018080230a102bb01c00f21050302e9019d32a9580f110604019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e0702019d5a30e7754b160a10050a0a02010b1d08140d07080909010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101b532f10c284c1b0750080233fe100711040333fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201c0211707040301c01722060f02080700,618)))) else (if page<12 then (if page<10 then (if page<9 then (0x40020e03014002060301328c01051008473f0402201f0202300103100f0202380103080701090400442eac038b18370960070101f81731fa181012250950090132dc78081f28050230a403cb0f1018050232ff018f0711040261480c0305073507420f0a0302bd32a558286707020f080203ab30df5828420d060201e332ff4f021101851008080233bf01f90e02080741070101e30d0807033e06015a33cf06020198050533fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c06012c35911958670502028f33e77a1d040336f00105018a05180839050101f92f8503b33729050231b80180370c1d30060136d70f0a0f08071928080101e1170106051b060202d231b850303707041e0f090201b5019d31e17e38030e0702019d31a9724e2e0a06032d31d6020730a402a301c03008050334a807010801b2050401c031070721050101c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b035b33ae270201af050433ae2901882718050331bc03f02e110f050301c001300e040336a14f29070509060301c030020501c12f0205019f0e2c030503018027110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f104118080800,519) else (0x39d300c030918060130e601804007191014070133fd60130903320f0701048931e1020604872d31b6045c4106032d30db1f1c04019c210c080235ea045c0305019f1c41030401c01b21030433ad01bb25030501c0201c03090502048731e304253741080408090102e9019d3291430c370a0c0411030b0101c020100f03020c07000b010032dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a260a0103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050201c11e020f0f0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f1207071f06013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e33807100502338f180191030401b7181217040332f004b7020536ef380709040301c03305070402028e34e8020635af019b091724040f070101c12e0907040301e0010e090106050a080133fe3a020401b70930010e18060201f107010605050301f00807030213060201b70c1e1e08070a070001ca31fc100801870501018001011030020220200202380810090400,496)) else (if page<11 then (0x220020108180201201010030140010320010302040c030104040803012f8502cc0231330201860702201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e01090602018060100f050438070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060101c502191e040335ad4737120d23071701110a0101c0201e010908060130b801c020100906030e080001800101700103101002020c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c7324090140010210010204200201318a6120105e0913070140010320010304020e0301202002023010040301240c0f0312050301c020100c030501400103019d3382152904032002020d0400027e6010020d0603018060100c04045b32fb01804f0c1b06030909022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0234b875018b030536da0106038f0c41030436da113c030436eb2b11030436eb300c0309180c0700,431) else (0x33af01034001032008020230e36e01986a040a106850090332ee01a719210403019d5a2eac02bb019f21160704019d31c1019f1012151a070302e902019c2f8503f51f0e0907080a0102e9019d32911810082f0841070a0101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea2020019105015b01f731d7292017060232af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b90180030131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022eea1b01bb0196193128017709012eef03aa081376050102ea20203004022eac03ad022b040202ea202011040303ad020c1f6105012f8902c0405604022eef02ea40464b05015b01f61731c9405d44070101e01f0302043806012eef03aa085e2b050132ae01a808100f300928080132ae01801f0819480820080101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030201c03f03020418060101c0102f0304020a0608100a0131c320200185040231ad0c74030231f920018303032eef03aa087b020c06012eef02ea4003032eef038a200189040231db40026f040201c0201f05040301c03f02051a0619030204081008000180010104a05002016020400301018001032008020201f00f0438040140010210200f0300,533))) else (if page<14 then (if page<13 then (0x34b1612f081137060132c51b02ce7c1020100702338a48780f30050102bf019c2fd2020282040203317f0a260c0133c477020233cd010333ae4f02033398010418370203019d32b3022b40050230100202019d31d80801b7040333ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235a30e010325191f070140010310021e030140010310041c0301049d31c2200121018d0602049d31e201211d70060233fe1020180402019c2fc701e101b60228070a080302e9019d32ec2b030e060231b7018f0203400103100103019d3397020432910186020431d8724d0908050232e9018801211d1356070302eb019c2f850395460f31070802049d31c90a0f0121097e06180a0136d830020636f018110e01091507012f8503ea020332a2374003022f850104432eac048a0303202002021010100301019d319101800a3660060201b5328d0180184b1c03043a09022d01f72f8501eb01e01f09092f090233e9601f03112d060230a1028b01c03f07021807026e2f8502bb685820060302a5328604480f090810080233fe210f18040302e9019d32e009181611090f090120020e030130df03d10408070c060220040c030101e00718032d05022f8502bb019f241d1708110800,508) else (0x180010131d21603071007080a0802041c02720401600101084002012801012401011e01013c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c010603990106039518040311050235af01a4020536e3130903080930070136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c01060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0136e3390314040303953804021209070701028e34cc1c07162b060231a769772010050201c0200117010605070101c020180703021407000180010103db328f045c040209100f2019092650080102eb2fda1b02cd0202523709084f0b012d01883087039e7705021b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d03031b03cc021c040310100202018730b5039a76020340070120010310023e030120010310043c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d129030320010310080202020638030134b159082f1937110700,448)) else (if page<15 then (0x3ad02043d4305015b5930a302b3423e3e42080101f80703023c050101b533ae18102629060232c6681810301f31070101f8071130040133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a7383128040131df01032eef03b35d230401019d2f86028b01a808103f09200901019d2f8603a307700502019d329118106705022eac03a3102740050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d01339f3848104f081807021731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a31708611006013288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f06002010801020240020104a82802014331d906610402380820030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f09081009080140010320010302040403013808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1180601113006014331c70180403806060702018040380601051c070101804038071105020180403e0305018078020601c0380601050c10070101bd12110f0f0109070134e80722180703160700,493) else (0x2ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a0602021e020102bd2f6f2f8502ca081801b117090110010231b801b70c1d0f050230a402db01c0030302905932f0020c0f2118280f11300c0335bc03072a0710060132ef400202083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f0908100a022f8602a3101c018b1d2b070334a807092001990709070801028b01ff03020c110602028b01ff050c0110060232ae019867070a0b060702081801c0030340010320020603010180403f1113050240010320040403010180601f060b350219080002d22eff0297091f11019007012f850104432eac038a2001890501328a01022d31df020231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c0201803166f070133d601030233e609181810126e080101b231b908514805025a34a023264805012eef03b302030390233d43180500,526))))) else (if page<24 then (if page<20 then (if page<18 then (if page<17 then (0x401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f21060140010201fe01090833050201fe01111023050201fc0309182105024020020204200201081802010180403f06030815070103f031bf3c18286006020180601f030501806f10060338060233e960220e30050230fa01802503183f061b08020180403f060318060201807f06030810050701403c020220200202601c02023e01031e02040301403e0202601e02023c01031c0402027c020203014331dc7d030301c0201c0303200c020e02011b07001a010033ac01a702010180010132ed08514847050134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140050108023e030108043c03015b30fc02f1423e01053b080132c4018037280402348101042f33d4019a03030810020232d667081107390603018832ec2a021c100838100f0a02020e020203ab30df582842050334c2018007030d0502040c3003010851271f28190600,408) else (0xa760a3709152009011106200c000180010135d81e384704031e02400301200103020838030120010302103003013e0220030134e8437e0a080d23070201fe01090522111f0701400103020818030132ee10317f050c1107011b01cd01ff0c271d060202100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f03e0201200103040838030120010304103003014001020420020133cd7c010b08301f0701018040013e0a0713070110100201202004030104ac021d0300328601022d31db018003012ef102d92018077d060101e01c03030e050201fc0303060830060101f731b7018024040103980105038d3c03111005012f8504ad02022eef0390019d030230a3039f1b02710502019d172ffa01c03f0908106022021c0c001c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe01090813401b0700,436)) else (if page<19 then (0x180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f030204050301807f06030805020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f090133e9600f100905030180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101e01f03021305025b02d0309701e01f090907030180601f0a080629070130e302ec018910031d060233d910502f0d132107010180400b34031e0601019d319101801828441c0701318a018708022f20060232ae01853b3f0905020180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070101b501b431c111070918050430460b160d0130a102bb01802f18050330e601804304190502019d31910180404205030180403f030e050201f72eac028b01804048060335aa01072d34e93f081801a0060435af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050435af3c5f20040402a532860408400f09070335b03b450a300505359815019b030601c31c20030605030180403f05040401807f020602a601cf30030204080702019d319101804049050335ad0201bb03042f85028b01c03f0a071007010180403f0504090f0701019d319101804044040c0c080101f830e601802f140c1807020180403f140409060130a3028b0198283f09080808200a00,612) else (0x1801011401010e010108040321019b05023c0425030036da0c09030436e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e0601039931ae01c0300f09010a0c41020a0c0101b70a260a0e050231c2027701051c1d11080301b70a300707050234c90f053408010605080101c030080703022407000180010132b801037131b1086f0401270414180a66060133ac5f020232b80103432eac03b3030333ae2802032eef0390233704022f8503bb02032eef03b3020428082f03021028020240031518030726070225400201040c3003012f8503b302032eef0390230303329c0204570402712dfe03bb030332860c02032eef03b302040204084f04022f850104432eac03ea030332fc49103804032eef03bb2f0303202020030102b126190908700602019d31d1180e2a072101471f0a014004020202021c030140100202020e0202040c02020808100301133810700721060002e9019d3291181018600701019d319101801828015f070102860180600f10063b0701018732bb6f110f084907035a2d32bb01800f083811080302e933ae1810081028070231ad01f0030c090830301f03060b025f3070050438200700,457))) else (if page<22 then (if page<21 then (0x30bc018801b147040431c401c3350a1e050231c401f1070c1c050233840e0a161a050a0703019c31e8183708096007013488010434aa073119215f060133c6225e030101f80105020703023c05015a33a026182f102907010e206003020903021c20050132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0133977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff10018303037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002010207051c2105012020020101fe01180920170601780810030140010308040c03014001021001023008020202080201300e0202380103020836044405050280080a0f01070307190f082d04360e0308060227040036e1050a180623060136e10106038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c6019030300807032608000180010150250200,446) else (0x34a90186010840050108023e030108043c03012d35b8020301e334de02033486010333d7018702030101b5019c2f8502db10064a27090335b1010403970104039309020308200202021e0202041c020234a9018609051b050201b432ee1010018711060236d30c20030108100201020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050201f81731fa28082f0828080230bd02d93f58040330a303bb4f030333eb40020330100202019d32e0020432914f37030303cb010433de4f0709080501029033cd07021048111628190a0201b733d75738180811070801100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a1038a10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69280800,415)) else (if page<23 then (0x18001010c0440030110010304083803011001030420200301400102041002010e010132c901800903013c0102301002020c040201022d020032d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f0918200501019d32900401830e0501019d3390020432fa02080b040131fb430c3a070406013490010201cb2ed803ad70040232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b018003032e2ff503957c0408022c080032f5010402010320010231d8010502160a03023801f80708190101ae07010180010131d7010502203f6f040120172f680401203e120302200e31070a5e06012e2d34b103032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010840290500,366) else (0x34a77c010d0109060301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f04022f85028b01a818013e060201ff030607110f060202bc32ee0818214f28070330e601802f14040811070101f730e1019f0838110f092e09022d01b3019d30e101f00f091801150a0b0135ad023c7f030606020180403f03020408070135ad023c030435aa0818217f0503018041023c04030e0901090e0f0a07300900018001010e0240030102083803011001030220020208182003013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070135ad023c7f0908012f08003390010232d301024332d102024332cf0180030134ab040f0301338a01044532c7087808050131a301fb030b0804030c1b0e070d084f11022e1100,511)))) else (if page<28 then (if page<26 then (if page<25 then (0x4001010a010103d6010303d3010303cb040333040001804f2009060105320800018001012fa002ba3505050e096f080133c4185f03012ee902e73f1809071256080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303a3020418181f030233c6221540040110043c03011008020202060202040438030133ae010431b7184d030230a303bb1f162a050102d231da350505174827080110200202021e20030103907317030103907a020203d931e1486704024a01033392023b0303019d2f8603ad022b050333de0104019d2f8603bb1f04031030020230a303a34d1a1005014004020202020c030133ac0104019d3291020431fb186e03023291183737040235b20816324e200602329367020333c6184f0303019d32e0020432ca300709040140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c040302bd019d31d00818210a01860801018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c091820300900,440) else (0x1fe01110d0a19060201fe0118090f050301fe011117081107070135a4020b013604060130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b020232850102338705018003017132c3040878050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a071063070101c335060121050201c0380601051c0602019d309b01b706381b0603318801c03818040301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e310707031007026b01f50a0e03010f60080102cb3f0a070703060307090308102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d040302b803152a1705043c0707090712060201f72fab02a50711270a0f10110a0201b718260a040401b718290601210f0702019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101ff111020040102f33b010701090601090f2714160d01010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b000180010142330200,562)) else (if page<27 then (0x3801012d2fb002b0241d07185008023c0402014002023d040035af7c06030401fc0303060830060101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc031113041906012eef028b018523183f053c0800348301012f850102432eac049003010180010130a303ad026104012eef02ea401056050102bb2eef02eb01802505016a021405040135a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030101807c03030301807e020401fc02012120050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e670804010439020032c401800f10021f30070131b8018008391f38060003af010238080180030140010308047c030140100202040c70030108200202041c600301081030030108200202101020030101fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d07370b00,458) else (0x5d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f090201fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133cb01032f6f32af08040202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f9262002180f070207110e0217071f0a51090133ae181008500501221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0201b40101f62ecf02df290711480901019d31d1180e200a07091801470b011f071909082a060240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b07010565021440050001800101040c300301019d329b096c040230a103a202660402023e023f040001fe01050408050201fe010c0530050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff090510040301fe01090f061211070134c901021f02011a033e0900018001015a32910410403d0600,562))) else (if page<30 then (if page<29 then (0x289090f03250768070101fa0f090f0326060464090102920f033c040218102807105806016057020102b60906043e550601019c31d0183f09070850080102aa17013826480601019801a31d201f11060201b530f501fb020c0837081110470b01450101028f33c90e6f4005015b34b60864023e060102023c030102bd019e32a810081f060235ab027b030335b2050c101d031d0713100a02020e0202040c30030102bf32ee5647040235ab027b030332ad18039a4b040301895b33d50b0f2f1018200902021e0202041c02021010020232f33066030330cb07029d010e092e0a202a05200c0101b630a102db180f30060332ed0206510f391f070101fc03030618050201fc0309081005020389030b06060a1b070101ff0c0c0a1a0501318a01800838170501318a0180082f040334cc0319030301ff110b0c14050131f30180019605040303880c11030d05020840380c13050101ff180414040201ff0903150f0c06012d32ab335301ff0513095710250b0c0132dc01802f1804022f8502b30180400f08060134b21001800303018830cf02db183f39180741090033ac0102338301022f32ff0202019d3291020231fb0180020131b7057b030133ac067a030101c03f020601df20030204087007013302d8272304023c0e020232fd400869040101c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e09081060400a00,522) else (0x2f34b0084061050131c601b31b270960060132f91b3203021b10225e04013393010432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e070231dc01e107031e40060101b530bd02d8082722060231a701e00e0a371206025a31a501d02008190e21013f0a0140370228040101f80105020703021c050103ac318559082f19060101b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020110100202100c020218080202080404030101e01008040345060044019c100f03061c100f090a01018060100c030306070101e0100807030244070001b70101038a0180020131a40289090f04040289090708032c68410800,436)) else (if page<31 then (0x1f00c03091805011802ec019a1404012d33ba100183040233fa010433cd027e03022c33a327384b024c07000180010101f00c03030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020332f5010431d90801870302019d31d9503f04022d35b0020333fe010333cf010432f50187020335b101040393010434a9060180010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010434da3037070110060101e301f6328029040301e301f6329019500f060108020e03010804020233e9630c19030c06012f03d731b5313f05021b02cc02018c04031b02d1018903031b03cc020c04031b03d1092004021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b05031010020210010308080803012001031002060301200103100404490400018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b2103021b10116f040135c1010301b530bd02c7030332f4104061480500,413) else (if page<32 then (0x1e02100301020808030110100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070131f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501f00e01050438060202a6100e060407050428100a0202af10040b093503400801018633a320080711080722090201e0100e014602394e0800039a01021c01030c040180030120010310087803011040020208384003010c0420030110010304081803011010020234e801031c0410030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae04012d30b502ec09200185060133fa010233d101022d33cf0180030132ad1802e50838050232ad1802e5103075060130e002ec2940040201e7090c0309171c45080130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607053c080201f00c03030638060201f1030c15080403050c300a020304080d1007052b11400a013201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e4c0d00,489) else (0x33cb0c573804031c040803010601011c01020404020102550200349e01022d33f502022d33f301800301070c0312040101e134e411030103940104038d071110040134ef01025b33e64903035b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a0235c601035b34ed020333d710473f040331c202c419212d050303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e70180060402540600018001015b339f0204770501028009480302318c0280090f39050201f010093f093f060102021c030110080202040418030133a3046703021b02d10189030331d501e0100f41170603100103038666091010050104a00e02012004020202020c0301046810010e160a070120080202020608030101d7181003020351070001f00f0302041806010180601f0302040850080003af010210100180030120404003010e022003011001030208184f0400,378))))))) else (if page<50 then (if page<41 then (if page<37 then (if page<35 then (if page<34 then (0x1800101181b02d1018d0402020e10030131a101fc0318295b060234cc0103041c0403012002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f0030130a302da40084e05012eef02ea20204605012eef03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c09011801012eac03a3102716050135af7c0f0c0a5b0600349d01022d349b02022d349901800301349501042f3493067a0605015b02d031f81e0202035a08000180010138185003015b01f732b8030302d030ff60030301862f01b331f2040430a403833037080501200206030101b533a567070159060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f101103106025b349f0203180731030302f62d104104011c0101180741370a05011e020803010401011e0102060257030001e333cf01a20301349c01022d33f101800301028f33d2792604015a2d33cf6b040756070001800101082002011e0101101002012eea0286443c501001021c0c0a011808550300,426) else (0x5832f6110e021719070232ed0830090403018901b532c44818081848080101e01f03020438060201e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b2d013f090131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d08010196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d01019d31d008510f050201e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a012708092f040201e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a011f0302043807030e28090133e71f020307020f19073a060238182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c18071209025b319702c80e113806035b33d6280f29050301a001901f090f19100f080302d131e017110f1f0a0703011e0a0737080a070201b430bf02bf170a074107031f05020307160a10050a0901270d0134b1130617210f0b26080118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0134c2010333e76d020234f0066713040132eb0e32510402319902be1811380a17070201ff03020c040233de096e02106006000180010104041803012d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e0800,614)) else (if page<36 then (0x180010101e333de40440401081002010e01010801020c040803010c01020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b01030397010303930c02025d34b10c740a0264070031c20198020102ea0180020102bd019d31d33e18103707013019182f0401060209100f31080926090132ba20020132ac018018281f050102021c030102e9019d329118370502280102020e0202040c1061040034c001023497010233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd1201800401339501020279010101e01f020603011107030204087009011802e702316c050102e7021c100869060134a30711070302040819570a0138010321171849040132ed08381948600600,366) else (0x5b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018934af0203018833d502018004015b34ba79030134af020a0274050131c21f0169040135c1010335b1010433ce1002035d31f102be094005025c31d701f00e061c200739090131bb1b02ca0927103021080135ba6020030102be339c27090f0918070101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e0301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b208480302019d31d93003032e01e033ac0304018733cf0803040328203f0401329f01b008280e2928070131d908483609050132fa2b57030231d602d30828071040080801100404690400018001010c01010801020e020803010e0102060267030001e333d4018d03012d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a00,416))) else (if page<39 then (if page<38 then (0x1807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d261140060133af01fc0d124421060135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a0003840102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a204605017c02027b04001b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34bb027104012e35a2670301349e01032f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b1094037720500018001012e01b42eef02bb170719490a150a0135ad027b10040131a802a50302050e640f080102020c710400358a010234e10180700300,428) else (0x703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b516a018f10303008032f851a02e10f111f0603018d01c003130a07021608032f851a02e1200405019f22020601af121f03052f8501bb01c0031d0505018d0401cb040d0505019d30c101c0030c070a07056a01e13f090406019d2f8602cb260a0f070208100f0b030401dc010f0405019d30c10401d20a040c040b090301c8070a160a15060402ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca2117190404029f3807050418080509090212200601060b060302b61e1221040402b6102e03052d34b9220f070713080609020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b010103970101028d31ba071110050333c707110e0220060233c7070819011f3207012eef039d0226040107212f03022eef02da4008040202ee071a2804033386270406070723070102cb26190908101a07011c110807090f0b070101c020100f09050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072102018609000180010106083a0e2801810600,513)) else (if page<40 then (0x1102908070906041c140c0309040f07030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e010060501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0020731ff01d010100803060401e01009020441060231a701e010030602be0a0e020b04033e080201990711100f1130070201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072128040407050c0e021e0a0704019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e020630a901b7280f0208072108022f8501b301c0172805030199070729111f06035b32af019f1f3a050402ac07180238050401b70a020501c00137030401cf0108019f1802201805045b32af01b707231707070301c0380106110101870700,446) else (0x1c1010610090603052f8501bb01c304191006036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e7040311040404060e030407090f1904050a072003040a07090f0902019f1e2a030501c0200717040401a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d100404018d01d603070907030c080201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b707110711050431df091008073006033290010438010428010331cf030e1008021e011e090301af121f17040302ac2237030402d90820030509100f1108100604572c02019e090b1005090e110b0508160a0709070603100f39030412200703040b1d100106050302d90804200c040307030819010e0f1f060432fb11060a16110e070401830201be140c030e090502080a0c0138010220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0208030101bd031d0a18050301c02007170111060201af1819100404330c0a0e090f0603200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af1819100f050501870800,482)))) else (if page<45 then (if page<43 then (if page<42 then (0xa0e0208071106041c0c110c180503019f301217040301b007183104041001b0100305019801a618022f050401c0210e030402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d03050a0e111108050502ee010602e507070907050202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e270108182106020711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f01090602060204111f050302d3061a1e0106030f080107070a1f121e06030185019f07183a050401c02018030401e10e0907040301d007021e021d02050d09012d2f2d31ff01d70910070402be0117020f050301e010090604030401ec0405030338070201d709100f0335060201e01906053305020705030a0f020d191f090202aa0e3a081e0502081c0c2004035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060238019f09100f19100f0a01870a00,468) else (0x1a80705020a020e2808031f0208071905035b01b3019d31d10f102011080301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020501b0070109100f060534b11804020b050534b118020807050531f302b30b0a0e020b0411090402d231df180208070f0208090301c107073b04040a0e0208071206047501a9172a07070707022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba050901182906022d32f901df030501af3002050a0e0208071907031f090101c0300807051d060102ba15090111271807010c10030503042c160801040d110e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c0708043006022d32af01c00f020f1f0702029e1e0a0e12050330c302c4111c041e06025b02d12f9f02c048050331c401b7093f04032f8502d901090738060302c910111e040333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050432a101df19030401c031070710050201c03807050c0d06026001980711103806030185019f071804360603019f24020407111335040330b8019f1917290503019708043d040402a507113018071201870800,486)) else (if page<44 then (0x2c9102f090711060102c9102f030d050334ff0d1241040401c03807030e05012e309902b13311070510080201c0201f030401e0180703020c060101d70910030501e007090f0335060202801116111805022fd81b2702a303050817201a0a03019101ac142803050f070201c3041910030c0602018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a09020283111e0f0109050908010801d80808080a050336080a01019f1031030501c020020501c31d100f040301c1021d13040401c1022d030530f92d031d030d030c08030401dc040c040b06030401af2d040c050a0306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c03090303020401880a001002a705090106090108480a0101eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e820020234b11a17030201895a33d70f19073a07010711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102af050901211728070101b70a040c040b06030008319902d602080720060208070d0b04110603018801b629020f050331d8070109100f0f020f09024f01b0220e12050302b1070831040402b8081021090e2201870800,536) else (0x2bf0409131112050504090101c0300c030401400103200103100202018d040001e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c070008043c0301380820030108041c03012010020238081003010838020220010308180202300103100808030102b30806011f2018070201c02010080705012004040189040001cf14100c04030198071a030501e0100807033e060101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060101d90801060509130701432ecf02b611091e021f08022f8501a201b0075205032f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117071101880800,457))) else (if page<47 then (if page<46 then (0x303102010501022b010101c0300f03021c060101c0300f09040201f00f03020418060102ea32f91b3711050101c0201f03020c060101f1181817090709070101c0201f09040231965101e00707010a06090810060207090808110201c03f020501e01f030204080190070010043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c030120200202201e0202319601f0080718050230010310100202300e02030101c020100e01018f060001b001e0100f040401b001e01e030501b001f0020601e0100e01050438070102b510290e012106014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602af30020502b80a290e010918070101c02002050183019f0d1e1605051f03020408121e0704019f1e2a17010908070101c0031d030d0f03018e080010104003012001031008020202063803014001021001020420020108180201201010030101c020100f040140010320010302b13c060510050304020e03010206080301043c0202201c0202300103100c04018d0400,399) else (0x32cd4002022020020230a1010401f72eac038a03033010020202c0010402b337020333ab0104019d3290020430a31a02f0070920060101f0030c091b1d1f070140021e030140041c030101ff090310251b0601319802c92718040231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d329702043281010402f7090803020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a030320200202201010030101d009100305029107090f19100f070140010320020e030102c03c03090705024001032004020201c708111c030c060101b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090133cf27043404021018020232fa0a0806020f2007032f8502f3270810050240010301c0201908040202d9211707040202060202019f303003030404020202b81f021e1f0208070101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f0302043801900700,399)) else (if page<48 then (0x44002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e3308020404020102c841020302dd010402d9010402d4010402d1010402cd380403019505000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad180403113006010402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602ad3804060e10060102a1030c190309042b080201bb14200d0309060107052b29040302cd1721030301ab110722040402d9010502d5010501e9010501c5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c03011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c09081609025b31e746019a031c09040b0f2901910c00,394) else (if page<49 then (0x1f807051d2005020201023801f807111f11011e08012d319602c9010f2f060210010232ef07090f072908070202c9100f190710060101c03f0302040f060102af281904060e0b070131ef4002022f85038a2008040102bc1d38030202cd1b1d030207031e031d180602018b01c02602171110070202b4100f19040430d60a0e021e0a0709070901400206030134a604184404024004020202d9010501e920180304050131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e018020401e5130711040202bf020407030e060201f80703020c30060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041408050201c0201f03020401980700200102080102024002012001030204040301201e02023808020197040002ba010602b7010602b2010602af010602a71806011105020703040a0a0402040e300a0102a41b0601110f2107014201b607031e1a07070302aa35020502c3040216060111070201c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0102b7031807112d060201b70c020501c0031d1807050202cb2817032104030196080060010101fc03031e4701950600,484) else (0x1e01f020501fc0303060830060102a83c03030915060102a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101e10102041107093d08015b33ea04033b050133ec07112a040131cd0401fb04111f0826080101e01e01110f24060140010201fc030918210502040102022002010818020102de0e05110401202002023e01031e02040301202002022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402030101fc030908300502019f5d020301c0201c0201019b0600019a010002b007114f040101f80703021348060101895a33d7030332ff010333cf08020333d4031047040131d101f807050c050302b007070a0e41060133f920020202b007110f04021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030333e607020333d710060140050101f807050c10050201ff030e030d3f060120023e030120043c030102a4180d0308340601338e18020231f302b00707181106022010020202cb09070c040202af010602a81d07080430060102ad180403112b060120280201400102082001990300,417)))))) else (if page<58 then (if page<54 then (if page<52 then (if page<51 then (0x40c3003012f850104432eac02ea030320202001a104006b46019a01021c090816090202ab0830071a0501018b01c31c2003060602018b01c03f060318060102d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f05040503018b01ff0603040302b1211e070208060201c11e2005050710070121171803024e01fd3f05130502018b01c31c2011070901a008001e02400301200103020838030102a20d130b35050120010302100202080830030101e0050217012806013e0220030103901c02014001030208180301018b01c03f050408110701401002020808100301019d329002130d0501202002019f040001e01e01050438060101e01e01050c050201e01f050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202080830030140010204200201100102030c0918031d0310080102a4301d030907060101ff040503054b0602202004030160019c0328280d03070103ac02019d030001e01c03030e30019c0700,459) else (0x1c0300f03020401a80700024002013808100301400102100102020802013808020202e30e0302040101b709300e040201c03008060101a7060002b6010602b3010602af010602a708060121050202a7040406041e06020a0505040118020720090101060502010901210803070302020406041e0e120a0102a3030e1028050302c91f19030302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f804032004011801011401010e010102b82b0c090401400102380102040802013c01020404020102bf010302b445020202cd010402c8010402bd380403040140010308020201a5040002ad030c1804030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a8080403212006011302a4020308040e1112130a0102b8050307170a130d080102b81138030301c0012f01070705070101c0300807030201a4070035b752020120023e030102023c030120103001a10400,386)) else (if page<53 then (0x1ff060b10040201fd07130e040231d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020331e8010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102bc080403211b06010830020218200202211718030130be02c0280f11050133b301024001020810020102b007070a0707022008020804030d0b04110f080102b007071a21050202c9031c0303080403180412060202b1060502310a060202b1070831090502020e020132cd01036f31e0020330bd01042f851a02c0400402019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040307240c03032e32cc1804020b06032d31fc02cd030502bd10080719050201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a07070801010e09181908060240020603014004020201c001300703040601072d01f00f0504012d0e0301a90b005b5b32f5232c050101f008020401f5030721040201f80703021c20060101c030050a0901a80600,439) else (0x1f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040801ae07006f32d202010c04400301100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c010201ff0418052b05020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a0334100601019d3290020402e002080b04011a02b1112e050408040801339001026f32a302022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010434a906010840050110023e030110043c03012d32ab01f8010621060202b001050191071011040201ff03020c102f01a90700,384))) else (if page<56 then (if page<55 then (0x1f80711102001b606004201014001012501f8070315072707010a010102f7010302f2010302ee010302e3040301b3040010023e030102023c03011008380301041c20030140020e030102020c03010201fd020403053302010a0a0101c03e0105040501b1070001f00f03020438060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f906050517050201f00f0309150502070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d01090714080202b0010732b301f00e010919060301f007080c16050301e331d701f00f091801021d090101f00f0a18061906012801c80f090304090f03160a01030c0903090c0c14080101090503060a0e120e0901030c0903090c140c080101a90e01090714060301c107070121050413029d0e01091806042d01f00f09011703070302a40f09190213060232862d01f00e01091b040f0a0a0102b31020090801b006000e0240030110010302083803011001030220020208182003013001023e021003010c010140010302080803013e01020e0201af0300,456) else (0x31d101f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c050201e80810090402042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060101f807031e031d0601319702b026030502b0071f0202021c070101f807062a040201f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a0701021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e270a0601083802023e0208030101fe0105011b05030501050c07032007080132a701fd02060635010408014001020802020102b707111808090101b7080003b1010101f503070e33050101f806011130050101ff08102901b60500,484)) else (if page<57 then (0x2f001020404380301040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe01090810200601010501030e0a061a01be090004023e0301380101021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1101bc0700338301012f85010201f70103432eac0390030101fc01021107290101bb08002d2ff40391030101f903031e23050101fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c050233b2010532ab010531cf01f80d1b040202a5070204319902b10608040332a601fd0c031905022d2f2d31cf01f80711102001b80a00,460) else (0x2b7010502ac010502a407180110050120020e030120040c03011b02cc020c2005021b02d119030310100202100808030120010310020603012001031004020202020401c9040001f0080703021c060101e0100f03020401c807001001020220020120010208010202100201100e0202080602030101e01002043201c607210208060101c7090002fe0703040a0709010701090b0101d709030d0b040301c608000801020420020108010204100201181b02d1290c0501100802021c0408030101e00711030201e01008070401100c0202180103080103040404030101db1d020301e018020301f0080403040108020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff040d030301fc030908101b060101fb04031e040201fb04111004025b31cf01f906110e021701c1090001ff0302040830060101ff03020c102001c0070002043c01bf0400,379)))) else (if page<62 then (if page<60 then (if page<59 then (0x2021c03010206020204041803011b02d1091010050103a0010220020e03012004020202020c01d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e02100301200103020808030110100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f06012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101e01c0303060801cc0700101004030101f00c03030101f00e0101cb040001895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b34b00203015a33d6030331e0010308010302be010820040110021e030110041c030101ff030510180501101002021808020233d001045b33ce1f011001c90600,371) else (0x2b7010302b3010302ab0c0201e40400020602020404020201f90602180401020e020208081001e1040031c219020101ff030204081001e0070002041c030104041803010390100201021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e0301020e10030120020201dd040001fc03030e1005010102030408020e0201dc090001db010030f201fd07030e070701da080008021e0301081010030133d001045b33ce18030302a40711070101d9060001f807030e10050101e1030301110c0401d8080006022003011c0101021010030101f8071101060a06011801021e020803011e010218080202060201d703002d33f3020101f806011110050102b7041b0401d60500080102042002011e01011c04080301040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e030110041c01d10400,377)) else (if page<61 then (0x5b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f504003589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c030104040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b707010801e9050006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010233cf12020234b10103018934af020302be010302ba0c0201e40400,314) else (0x35ae010101f0010101eb010101e8010101e4010101df010101db02a9020001ea010101e6010101e1010101de02a7020001f4010101ef010101e302a1020035b8010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d020002020401f9040035b00101358701012f3583020134ab0101018934a901f80300,286))) else (if page<64 then (if page<63 then (0x1970101019302f10200019c0101019702ed020001af010101a402e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001ca010101c6010101c1010101be02c7020001d002c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020035a0010101ce02b7020001d7010101d302b10200,290) else (0x7603a7020001900101018c0101018301017b03a1020001920101018e010101890101018501017e039f02000194010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c01010187010101830399020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019701010194038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b010101930101018c02fd02000195010101910101018a02fb0200019102f7020034e6010101a7010101a3010101a00101019b02f10200,284)) else (if page<65 then (0x4701014401013f03dd02005701015401014c01014703d902005f01015c01015801015303d102006101015e01015501014e03cf02006301015c01015701015403cd02006501015901015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a01017e03a70200,227) else (if page<66 then (0x2a701022d712f8504cb040004ca01002f01012701012301011b048102003101012d01012901012501011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb02003701013301012f01012c01012701012303f902003901013501012e01012603f702003f01013b01013801013301012f01012b03f102004101013d01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b03dd0200,225) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02002d36cd0200018701012b36a30200018701012b36a102002b35f702005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c90200,174)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4262 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4262, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨4262,0x66e81fc0fc04c02400e407103301800a804101800b4032011,21,0x971f0c00d8245049403ae1cc0002073521384258849908f183e1d0826b83fb046e16e0138907d⟩,
⟨1472,0x1f9078039c1b00d505782a4110041,58,0x5f85bd12ec429446f8935214c0ba82d1094a078221cc21a087412ae061c39b0e230b801cf85d38d840bb400108379064108a3c3448590962126423c60f873d0e8423743a006390e7e4218848874119c033605840d27154c1cd46a58ed30e86418c803906820fa10706308eea⟩,
⟨1472,0xfc83c01ce0d806a82a4110041,43,0x124449e109e10620fec7118870079e136c63984441946355c2e00cd819c02c20803906820de41904229093211e307c39e87421a4e352c769874320c62a9839a87400c721cfc84310910e8241f4630841c⟩,
⟨1846,0x1b23d3703f01e00980480124082030,13,0xe207f63d5824890a5127842783a100040e6a135c843107d⟩,
⟨175,0x1bd7d916bd74dd9d1cbb08a41f80e8073831813009003d01c40d004902080e805e008,23,0x3ad056607f81b861cc0057804803b63d58002073521384258849908f183e1d0826b908621320d0c175107d⟩,
⟨175,0x35eba6ece8e5d84520fc07803a01ce0c8063026012007a038812408203a01c00c005e008,24,0x2a01cb44ba80af11de428448c10970686124400207351216427084b1093211e307c3a104d7210c1cd8175107d⟩,
⟨175,0xd3708a41f80f0074039c1aa0c8063026012004902080c0058008,40,0x73812240f080480d7a3e287b18f5612ec429449a80af01a80fec2d103c110e610d02208874030e1cd84228ed3212c21200c600040e6a3b40849908f183e1d0826b908620fa10706308eea⟩,
⟨1854,0xd3707e41e00e807383841aa0c806302c415a0980480124082008,11,0x389476900af1ad635a42df874320cc41bc8320639⟩,
⟨4263,0x3f210007f03f41e80e106a82f01740b805902900cc05602480b8010005,31,0x107803f02681ecc002c0b481281042207c40e847e088210e04a78c6212c62fe81bf8e2417c03fc4834106920c641bc8320845083809c47750c61⟩,
⟨4264,0x7b02b015008802d00f0050010005,11,0x107803f0f660016208440f8441129e16dc092841c⟩,
⟨2246,0x7e41fa0fa07c83a01c20dc06c033418a09f,13,0xc6c1174231872f0eec20de4190825106711ba3bec630907d⟩,
⟨2084,0x66903f20fe07e83a01ce0e106c03541900ba05c02c8148056024810405c008,37,0x26b104842a02208438129e258c463047e1cac1d5406c0c6217ca32245ff10a71da43bec00207351fe241a08349063203e41904228ed40e863c34485873d04e210707750c61⟩,
⟨175,0x7e41e00e706c0354152041,58,0x853093b05d4182c1e0887310e8255c0c380af0e6c20906dd0ddb13f81ce06c085da16f81cf83c30b7d165027e859189fb04861700841908621221d0431c873f11ba1d006a58d270e86418c833100c20d021147698f0d12164258849908f183e1d080c600040e6a1cf483e8eea⟩,
⟨1472,0x1a9cd36e7442500f006402a008203a,9,0x1590af215303c3109100081cd4849908f⟩,
⟨1854,0x35920fe07e03c00cc05b,6,0x4348944127842784771099⟩,
⟨1855,0x34da0fe07e03c01ce0c8054016c08203a,24,0x2f625d409a08f61ef43dfc2bc86160a9817003c3109121281cf843a074200081cd4485909c212c424c847907d⟩,
⟨1856,0x1fc0fc07803841900a804c01680a8041,23,0x15302f3013d0c663e287bf8786212225104bf10a5212824f084f08321062001039a9093211e307c3a1107d⟩,
⟨1856,0x1fc0fc078039c1c20c805402600a8041,8,0xe7e10d03a00c1f0e841070630907d⟩,
⟨1012,0xd63e9b81fc0fc078038415007203881980b804d02080c0052019,16,0x1ef41c7c07e87e6212e25d485283f40e601d0800207352138425846e907d⟩,
⟨1012,0x3f81f80f207803841980a804c01980b6041,30,0x2d1014b0b9025d8852893507e815b81e0854c0c52421884887d221281cf821a043e10e821ac0020735212c424c8478c1f0e8441f420e0c61⟩,
⟨1012,0x7e41fc0fc078039c1c20d505d02a0130041,43,0x22682760dc61cf2131c33a06790bcc177045f06331f1442444a2097e12ec429484a093c213c20c841883f415b43a183a00e190e861cd48349063204e41984228ed31216424c8478c1f0e84237483e8eea⟩,
⟨1856,0xf004001fc0f007083701b00a804c01680a8041,30,0x5e20786117404f426b84ec0a98131c2f30633210c1cb87c50f7f212225f8852909412784278419083100081cd4849908f183e1d0846e907d⟩,
⟨1012,0x1f907f03c01ce0e106c0354174041,38,0x6360eb6117439786b08be518c435b86000eec1920388c4b184410e803b4877d83f411ba3fc4834106920c6414883790642094419c4228ed40e863c3439e80af18c241f4775041c⟩,
⟨103,0x67443f210007e83e81e00e707003701b00d505d0104074019,50,0xf4853410241e48033826603043e187c28f84091418503930109024c2fa82ed0d611aa424746b706c118003bb0715106320ce414883790641da03b507869093211e307c3a100af1dee1d0c1fd80d400081cd41f687170e7a211483e8271⟩,
⟨1856,0x7201ce0d80680324188041,4,0x15a63a183a18735⟩,
⟨1857,0x1a6d06b0320150098038816c090005,8,0x213242500a487860a681e1c43a107d⟩,
⟨2084,0x1e00660308124082019,3,0x8e810f8271⟩,
⟨2246,0x1e00d606402a013006102d8120082019,7,0x1d0408480040e6a307c3a1107d⟩,
⟨3050,0x3f20fd078039c1c00dd06c03540b6041,49,0x701ea4153003c803a21221f4884a04a9065627d0174024316323974751901f20c8409c8330f0d211e307c3a1086b10e810d043983fb01a800101f68e8615ac2318412090b07823bdc3a18717108a02bc39e8ed00e6a41f4630841c⟩,
⟨3678,0x1f907f03f41f40f007383801b00d506202000b6041,53,0x5d304cc25f403584991f663ee448e818207ac0cac714081b05d02ff83a00b1917ca00108379064204e419876a109c212c424c8478c1f0e8421d021a087307da3a1856b08c61048242c1e08ef70e861c5c42280af0e7a3b4039a8bea04e2107083e8c61⟩,
⟨4262,0x35379d1cbb03c01c00cc06482a011207203081500820380180080028008,13,0x701ea4153003c803a21221f4884a04a913e80ba00020735⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨4263,0x3f81e00e0054026010006102d81500a0041,24,0x98c25f48488fb9212806081eb042d00081cd484e10962126423c60f874210e810fc1f683c11dee1d0c20e107d⟩,
⟨3678,0x3f20fe07e83c01ce0d806a82e80b6041,48,0x214c090c19582e81636206c8538e591cbc26040338bea15ac3a18463082407da03501fd8963078221cc21a044110e821ac002073520d2418c81390661da0242c8478c1f0e8402bc77b87430e2e0fd039e88451dd441f420e0c61⟩,
⟨4265,0x7f03c015009803081680a8041,21,0x5e61f142370319872612fc4294848893c213c42500c3883200081cd4849908f183e1d0883e8eea⟩,
⟨1012,0xfc83f81e00e706c0354174041,46,0x85302431cb218a458d87402122206c84a10a715ac3a1839f072b07da03501fd873f1cbc0f04439843410e821ac85487171dee0fd03a180040e6a409c83308451216427084b1093211e307c39e8742015e41f420e0c61⟩,
⟨1854,0x6c873a20fc07802a010005402080c0040019,14,0x2a6109107c2425024810991276427824a04950e8442701fd907d⟩,
⟨1855,0xd3704001e40f0054026010006102d8158082030,35,0x121c0d30f861eae3dec7bc81e1041408882c30239024842942a604c7000e424c8478c1f0e8421ac43a042907f60350002073507da0f0446f074304e241f420e0c61⟩,
⟨3678,0xd4e87201e00e806c032410006102f0150082020,11,0x20444fa093c085a12a484c90940e6a237420e107d⟩,
⟨1854,0x1c807f83c01d00d806a832415009804001840b6041,24,0x1e8a1cf839f8629212239784228ed3212c424c8478c1f0e840630002073510e810fc1f683c111bc1d0c83e841c⟩,
⟨103,0x1f9078039c1b00d505d01840b6041,69,0xe3d0ca2371867886740740147001a01e1040408e42a6062900ce42445f50f7f1ec642500940976214a426446f893512781c9839389810e7c2b5874308c610480fb406a03fb0782237846e80040e6a418c8091068204e41987680f0d12164258849908f183e1cf43a100af1e360fd03a18874086825284358ed304e241f4630841c⟩,
⟨1617,0x358e0f006a82040fc07c03801800ac04802080a4040019,14,0x3b58fad01da3f54107888712782114769812400081cd411c8271⟩,
⟨1405,0x1a6e078035413007103301800b604802080c0052020,26,0x2be80fb11c63df07d6076b01da083c0a488451da6424c8478c1f0e84063043588740248001039a82390782421883e8271⟩,
⟨1617,0x34dc0f006a826010207e03301800b604802080c0052020,24,0x912068c7c506bd214a194449a857d000e3b4c84b1093211e307c3a1018c0adc049006a03c1210c001039a907d⟩,
⟨1270,0x8243f80fd07c83841b8068032811007a024,5,0x91d1c4a13d836086bf⟩,
⟨526,0x6a703f20f007383601aa0ba040816c082020,77,0xbc917821f48024008101d216a824484f60018069876901691f0c3d507ab909903c2124047b0f7b1efa3de87bc8149041c170009a05790f6a19440038ff120d041bc832104a20ce242c84e1096109006307681093211e307c4bf8441086810a477e071700ce21143a183f40c521d08439856e024808e42a60874015e03501e0908621221cf4002073520fa09c420e0c61⟩,
⟨1617,0x1a9c078039c1980a804c016c092041,30,0x3a287e40f1a1f480b48f9c213223d87bd01490b8004d02bc87b500081cd4849908f183e10f821d04340c521d082a6109110e841f4630841c⟩,
⟨526,0x35381f9078039c1b00d505d02040b6041,28,0x15ee27d056b0e860f0c194445084d709d8083884310910e6a409c833104a20ce307c3a100af1df81c5c033873d108a1d0c1fa107d⟩,
⟨1854,0xd4ee5d83900e707083601aa0c90388170094041,20,0x5d01f7003c874505161f900b607d315b43a183a180040e6a3e7c852883511dc42504858845⟩,
⟨1855,0xd4e8530198071032816c092044,7,0x1d143f2078d0fa610f821d041c⟩,
⟨2012,0x1f908003fc1fa0e106c0334174091,7,0x2f245e08ff120d04128833907d⟩,
⟨471,0x1f9078039c1b00d505d02040b6041,59,0x38946b90d6f0a46075c17504d70fb81cfc11d03c1027a05a40a787410e7c3b484bb0f9f1efe1cb430a086a214a24f041a88ee2132425010700040e6a41bc832102720cc3b404858c1f0e8402bc4358874087c10e884606a508683bf038b80670e7a21143a183f420fa09c4630841c⟩,
⟨526,0x6a743f20ff07803841b00ba054026010006602d8150092041,34,0xf01db05d4135c3ee023a01a81cfc09e83c11f3e3dfc34f886a10d242943d40169127820d4477109921281d08002073510e810d077e074320fa09c4630841c⟩,
⟨526,0x1f9078039c1b00d505d016c092041,50,0x26b848a0fb813d84ba81691f0c05ec09a0579024815b847b0f7b1ef43dfc751054c0c5242182e00651212208383da80040e6a41bc832090b21384258849908f183e1d08057887408683bf038b80670e7a21143a183f403ae41f4630841c⟩,
⟨1270,0xe403a01c20d80648318122087,2,0x57b89f4⟩,
⟨1405,0x1a9c0e403c01ce0d806a82a0130080030016c090041,26,0x8528935098e15f426b84f615ac3a182a60629210c1e1884887430e6a3b4c48590962126423c60f874210e81c5c422907d⟩,
⟨103,0xfc83c01ce0d806a82e80b6041,25,0x73e0e8221a849e1099212815f410701d70e2e019c21d043e00081cd48139066108a3b4060f873d0e8402bc83e841c⟩,
⟨471,0xdd5eb203f20ff07383841b00d506482a00e2041,48,0x12e23ab433c8eb4040833c42d1051c08540808092056e0e5a1530263814c04881cc426b87d209ec2b680021063204e41987698f0d211e307c39e897f1e3618cc3a10f7f1f144294841908621224250743074315ac1cd483e841c⟩,
⟨526,0x6f5f4dc0a804c01c40c2041,9,0x3d207c6420827288d60e4c18cc3a1107d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨103,0x7e41e00e706c0354174041,54,0x6310cac17f422f05f28ed21cac124445083fb172a0f4839884dc2104153009e878603ae3bf00c1820e1efe18cc85290911278427884a01871064019c1fa00040e6a3fc4834101f20c8412883388451da81d0c7869093211e307c39e8742015e3ba8630907d⟩,
⟨471,0xd3707f01e00d505d82a0130041,32,0x306388c1070491214a24f084f01870adc21c026d8549210c1d0c0020735108a424c8478c1f0e8436106b60c7019461110639862220fa3ba8630841c⟩,
⟨103,0x3f20f007383601aa041,21,0x3ff10e00f0049e08322132425084881d70888328c3568067015e41bc83208450e7a41f4630841c⟩,
⟨175,0xe403c41ce0d805d82a00b6041,16,0x15ac29400a784480c442df83a100040e6a3c583a1845d085241f420e0c61⟩,
⟨471,0x1a9dd37e6ec3f20e706c0354150041,66,0x77989641ae609402d782cb010201e4145846811f031b027602111d6c22e81218c760eaa1f4c58d874015b439e056b01350adc3be030a854a11bc3bdc3a1105c2094419c7680f160e8604a00020735088210f821d04291efe3e7c852883511dc242c84606a5015e019c8139066086820c884a084520fa09c4630841c⟩,
⟨529,0x6a743900f107383841b00d50648104032011,17,0x930eaa1f4c3a00ada1cf03c583a1812800081cd4852883511dc42504858845⟩,
⟨529,0xd4ee9bf3741c8078839c1b00d50648260082030,34,0x3a00e591ce81f4c01d07170422090c17504d70f6c294056b00040e6a3b4c4a30f160e86256421f043a1eac429441a88ee121621cc1e088322128211483e841c⟩,
⟨1012,0x1ac9cdd07e42000f1074039c1c20d506682e8150049014005001a005,31,0x3a6c3e58d710a4601e004482de1b203a8874f906820c6419c82e1066025021d0852883511dc242c84606a5086820c842282a51dd4318420e107d⟩,
⟨529,0x1a9dd3787e41ce0d806a82a0082030,55,0x28f029182dd05bc0ba804080c50fa60fd077c00100e2e08e80b48108026a1e1c1088fe520d0417078b0743025021d021f043a1ec63dfc7cf90a5106a23b8485908c0d4a02bc033902720cc10d043980d40782075c39e883221282114002073520fa09c4630841c⟩,
⟨1012,0x1bd7cdd06401e20d805802600ca05b02a0124082010,18,0x50182a505ba004038b823a02d204200940f6301a80f04002073505d421cc83e8271⟩,
⟨471,0xd4ee9bc3f20e706c0354150041,31,0x294056b078707e80ba81958639042221cc0eb87351fca41a081390660e7a3c58033874310e810d041910a5106a23b884a090b108a41f4630841c⟩,
⟨529,0x6f5f647a6ece882a013007202b015008203a0180078032011,23,0x3d707d701a6101007842638090016e077417e8742000e3d8c2b7023901f615307bf80d400081cd4138907d⟩,
⟨471,0x6a743f20e706c0354150041,61,0x717172a23705010da212c00b781750211054a00401af075101a8080807d80fc047215b81e088730a9818a484301d7015e1d083a18fe51fe241a081390660e7a019c84c885a0250001039a8874088210d02148832214425284ac8ed31efe429441a88ee2128242c4228c611dd441f4138841c⟩,
⟨471,0x353a1f907383601aa041,46,0x4b287171b521ca04c086cc1c7e257c369897e13f82d644f887381b142c2c6a90d1716fa29086750aa61a4e075c7e910a5087e110441a883211dc425039a9063200e41a082e1066108a242c39e8f1600ce1d0c83e841c⟩,
⟨529,0x6f5f5eba9c13306a01e40b0054826012005b0248104028008,21,0x108b06ec42883520048129421cc21a044110e821ac3a180040e6a42188488b7d1eac41f420e0c61⟩,
⟨1405,0x37562660fc85001fc0f107703a01bc0d8064031816009804802380f407602a010406e020,20,0xffe1a143f987171d242e004b28d9f1b5212843a1902a2062418c81b105c20cc25f8775107d⟩,
⟨1405,0x1babd4e09983f214008c03f81e20ee07403781b00c806302d81600a004c024011c07a03b01680a8041,20,0x1176259477c018302a815f43a180040e6a41288339093211e307c3a104d7210c424483e8eea⟩,
⟨529,0x6f5c3f20e706c0354152041,68,0x215009a00b48821103a10e04a7857d213c209c108819a031a3e287b18004108a3b40769890b2126423c3c30aa1183e1cf412189fb06fa33182ed095f1c7e11f86358c6d192e376c4fe0d8a1e1a405c39c074216b027c45858d5216fa29088318cea1a4e3c583a19007154c1cd468d90682122075c033906604e2107083e8c61⟩,
⟨529,0x3f20e706c0354152041,56,0x882259441388bb10aa3be084f0220044242941088c6d18d6325c71f8ddb13f81ce06c50b581aa427c4121878616fa2c2c5508a421a3633a85530d270e6a418c8331017200e41a08251067108a3c344859093211e307c39e87421e2c019c3a1909103ae107083e8c61⟩,
⟨72,0x1b4ed916bd73a3976133026012007a032812408203a01c00c0052008,13,0xf7b1ea4085c024057200081cd484b1093211e307c3a1107d⟩,
⟨269,0x6f5b4dd9fece8899c3f80f106c035413009002e01280820300148070032011,41,0x340018a1f480868ea31c5235d82d809750b701af43608981091212687ce8f8601d207a476a074321384258849908f183e1d088419099213c42941fd80d40248001039a823909ae421883e8271⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨72,0x6f583f20e706c0354120041,67,0x3d4804b80a9006c0d2c3e9022215b422f838b876d0f0c012008682ea09ae001039a906f20c83c583a1884810a2426422e8441087c10e8314887311de428484b909612160fec11c854c183c3b401e0908621161a9021a00af106042788529093211e307c3a108450e7a0844033902720cc42440eb907d1dd4318420e0271⟩,
⟨169,0x1a6e0fc83c41ce0d806802a0130091030016c0a8041,23,0x36286a90da914780b7420c87170e6a418c7f2906820b83c583a183c1210c0d5c5dc9065015e409c833107d⟩,
⟨175,0xe403c41d00e706c0324122087,2,0x5280ad6⟩,
⟨72,0x37ac1f907383601aa041,35,0x2a45e6822004421e180578048047215301e08c1e106042788528735204e41984228ed01216424c8478c1f0e7a1d0878b00670e86421884881d7042209c483e8eea⟩,
⟨169,0x1a6e0fc84601e20e706c02a013009102d8150092041,9,0xbcd01521c5c08403c100081cd4843107d⟩,
⟨269,0x13307e41f20f107383841b00d506802c015807a,23,0x3ad864c8ea2194625906ab8ead1b143acc6d10da920d04108831905c20cc41288338ed01e2c3be083e8eea⟩,
⟨843,0xdebec8f4dd9d111883c41d00e106c02c413009102080a4032008,13,0x49d0ce400d026d8bba0c721d083a180040e6a4238843107d⟩,
⟨269,0x9983f20f9078839c1c20d806a834016007a,12,0x1ae225900868da81d5a3acc6d48ef820b8419878b107d⟩,
⟨1181,0xd91e9bb3a212805401ec092041,8,0x2b215dc21c094f00081cd42a6041c⟩,
⟨269,0x19d10fc839c1b00d50488180082019,56,0x1da425d84618732110a1b383640681041a370c33c810d093a25f84908da21b520d2c092054c20d041707bf8fd2213c209c4288ef8179a060c00200a91ec601201089091108a424c84783fb04741e180578f160e86019c81390660e6a307c39e874203ae09c483e8eea⟩,
⟨525,0x67403f210007883a01ce0e106c024410e060,21,0xb48169222e851d8a031b202ee45d20e1f20c641947f28fdb20d04170833104a20ce2f34630907d⟩,
⟨269,0x7e41ce0d806a82440c0041,51,0x2d201d308ba140604485dc82cd07780f3c092056e021a15301068bcd1df0060c00210651fca41a08251067210642181ab882701521e180578f160e86409c83307351ec6012084881d700ce424c8478c1f0e842144108873d108a318483e8eea⟩,
⟨169,0x3f20e706c0354122041,61,0xbdc06fe0e981af09601b3e0448101048f1b443c60795023b024815b846e054c129e253430b0bb921040ef01d983cf07a40420272810d213c209c0548786015e001039a906420ca409c82e1066108a424c8478c1f0e843c5803387432106421884881d710a2084439e8f631efe012083e8271⟩,
⟨175,0x1bd7d3767443f20f107203541600a804c02400a0041,63,0x31a466f05b012ec114033205b80d7a115c6ed8dc609120e8033a01a3213c078401a00d4104e0f44439908b05d41a9028e01dd085408084c08562024815b8263854c000e001039a906320cc4048834106f20c8211476a07432126423c60f874210a23d8c7bf8f8a16fa091084184d7210c318483e841c⟩,
⟨269,0x1a6ece804602200a804c02400a0041,22,0x15c844903aa01dc0f080d407f6074c175061107a44204357908200081cd4122108309ae421820e107d⟩,
⟨175,0x6f5f4dc1f907883901aa0d10540260120041,57,0xc84190425d82280c6e0d7a115c1cc0ddb091219d00d181e10068035084f03d105b80ba80ee8db3130204a42b101240adc02bc263854c021a206c00380040e6a418c8090ff520d041bc83208451da81d0c849908f183e1d087ab0f631efe3e28122108309ae4218630907d⟩,
⟨525,0xce887e41ce0d806a82c4082019,74,0x38b88dc16ea425c32d10a1072e23bc78c050b1ae616886370d800b700e606ed8dc6091219d00d181e1006803500039063202441a082e10662094419c4228ed312164258849908f183e3c583a18f6316fa02bc0338f0d041404901220981098e10a83a10f8a09ae1470094873d00081cd4054856e0a98084431c9083210c42440eb8f7f0090318483e841c⟩,
⟨843,0x37579fece887e42000f106a827408203d,13,0xc84190435d82d809760b701af47fa906820de419076a0743⟩,
⟨525,0x67443f20e706c0354162041,49,0x780b44072423802bb09120d2c1d303a3213c00dc17503be07a20f04106908b0d4810a84c0856e098e153000207351da0424c8478c1f0e84019c7ab0f631f1401205be82440422420c26b80a9210c42440eb873d0c721070630907d⟩,
⟨525,0x3f20e706c0354162041,73,0xe291d5425d800d86bd012831942448be511742fe815c839007ba323822884490306260401b880a07c6078406a03fb05d4427876c016007a442040868c1e0d5e21d083f9082041a18e4002073520de41908251067108a3b4076a07432126423c60f87421eac3d8c7c502442106135c84300af01520120108909103ae019c39e8f0d18c2107083e8eea⟩,
⟨843,0x33a01f907383601aa041,58,0x64c8eb3115211f86d484510892060c4c0803710140f8c1fd861102c00f48840810d0d5e21d084100040e6a4108831905c20cc412883388451da0424c8478c1f0e843c587ab0f631f14091084184d7210c36881068743015e02a402402112122075c033873d1e1a3ba8630907d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨72,0x1f907383601aa041,53,0xe970cf238641020d760b8835487568d8a1d661a906c80da81b5210a84c08562024815b8263854c21100d2c6d1020d015e135c1220b7d01523e287bf80480422420c843109103ae3c58033873d1e1a1d083a180040e6a41a4831905c20cc41f4775041c⟩,
⟨103,0x1a6ece8810407a02e,3,0x16882dc06a7⟩,
⟨169,0x19d010204600880370120064022005,6,0x58076046e035083e8271⟩,
⟨175,0x3645a6dce808341600a904c02440e8055024011006e014,22,0x22d844906e00d6443003f2119e29203c310941e6242647af9093211e2660840108107f20f48841107d⟩,
⟨471,0x1bd7ce804600c205501b8080032005,7,0x11241ac80e7081803501fc907d⟩,
⟨525,0x6b1f4dda3f070021c0c0019,4,0xe1a100044e88c8⟩,
⟨529,0x6eaf4dda6dd1fe74028011807c82c0152091044015409003c01b8080032005,25,0x97e093c3bf04c08e0913a63ccc84a07860e1a291c44d820d1190075c849908f133042008409082214a349c3c00eea⟩,
⟨529,0x1a6ed36e8ff3a020d0a002c015209804882200aa04802200dc066005,18,0x386889b07e0139c1088f41213c02bc7af80d407a426608401081210418f8320107d⟩,
⟨843,0x69bb47f9d007c82a4130021,10,0x386889b07e0139c1e9099821004204841107d⟩,
⟨919,0x34dda6dd1fe74041a0b0054826012207202a012006e005,23,0x291c0c188c801e40d2c3c007861e8242500c7083210423d7c849908f10e80f484cc10802102420883e8eea⟩,
⟨529,0xd3769b747f9d010685001600a904c0244110065024011006e005,34,0x4eb0efb1e7425d81b2870d041a226c46401d706961e008528f41213c08440578842072e0fe447e01281ebe424c8478e1f01a80f484cc108021024208775107d⟩,
⟨995,0xd36e7404cc19007082e01600a904882200e4048,26,0x704896a13a835347a0909e213242503c310a2149025284b20f2f1d5a0b904d982e705e22660840108121040d5c775107d⟩,
⟨1243,0xd484001f20f607403801700b7053026010e036,15,0x3b50610065c1c18378c6f99003200e4034801103b200c41988028eea⟩,
⟨1405,0x1babd64e74043a10107c83d816e0a904882200cc06102200d8032005,28,0x192c282c23f0f451c9e19944cf844912ec29a8073835b1db020c8481107f1c3e21d006a0aa5133042008409082214a4034809907d⟩,
⟨1405,0x1b23d36e7402300b705802a413009104401940c204802200d8040005,39,0xd601d003fb10c4297c3828dfd1bc83b585610786212815f426d90661bb64034803900520042c2c3c00f41213c23fc47b80d407a40f8c3ba0aa51330420084090821a3c19e447e0eea⟩,
⟨1472,0xd9169bb4dba3fce808343200b005482601220650308120088005,33,0xabe1cf81d0c3868ba114582f08423037010841e180cd082121282180433818e213223f07af9093211e387c43a00d407a42660840108121043ba883e8c61⟩,
⟨1577,0x34dd9d004c02440ca03a01700b0012005,34,0x2be83f20b8008341f187741a3c2a942cf06790422169028f823a047201a012188fc0b4e3d7c1340f8404cc424c84785a307a426608401081210441f883e8271⟩,
⟨995,0xd91e9bb4dba3fce8083416e0b0054826012206502400d8010005,34,0x38283fb1d8607ac0c68859104205b42be820d20040f8c58587740f0023f07af9093211e21d006a03d213e6349c1a58f410cf22a944cc108021024208775107d⟩,
⟨1405,0xd91e9bb47e14808c02a40e4061024806401a005,9,0x830f241eb049e0d2c0e1a101c0840f41⟩,
⟨350,0xd91e9bb47f9d010688101520980328124010005,23,0x208420083e702bc1c3444d857d001605a447e01281ebe3e4843a00d407a42660840108121040d2c7a0907d⟩,
⟨843,0xd91e9bb3a00a904c02440ca03a01b00b8058005,12,0x7c616782d185a420fc0578314826604d0169c83e8271⟩,
⟨529,0x6c8f4dd9d0054826012206501d00b8058005,21,0x16d04220e5c1a5815e13e6169047e05a30b4e09a07c2026613304200840908220fc18a483e8271⟩,
⟨254,0x1a6ed36e8ff3a020d07c82c0150098048819409004501b80a4010005,37,0xe101bd226d4174070d08322f083c3086207e0139c27607d2212803f80f5818d10b220c8410816d02d823f07af9093211e21d006a0998210042041ab83f707a44208775107d⟩,
⟨843,0x34dda6dd1fe74041a0f905802a012207202c815009003800c805001a008,30,0x6598e1019102e4c228870d0f0c1064106829707e013b084a040d03d620c84108f5f2126423c70f887413304200840908220fa3184775041c⟩,
⟨919,0x6c8f58fa6ed1fe7402000d806a02a0122040,12,0xdd837a47700e1015581c344cc1080210242087a08eea⟩,
⟨254,0x1b23d3769b747f9d010688101600a804c02440ca04801b80a4010005,50,0x7970ee31d9016608328fe51fc4280c48c8103008408081c9836008ae11240f081f009b81d081cb82f1083208342060842108a0d2c43102a503e4002c07f08fc02503dec7af9093211e03504cc108021020d5c7a083f707a44208775107d⟩,
⟨259,0x33a020d10202600ca04901c00dc010005,13,0x401104207c8082816911f804a07af887401a80f48841107d⟩,
⟨254,0xd91e9bb4db9d01068810150098048819406e02e01600a4010005,13,0x1c30b4a18e407f010311f8169c83f03f707a44208138907d⟩,
⟨254,0x3647a6ece8026012206501d00b8058005,62,0x45d0bcd1bf0324c5cc0419041a25d8228840c0d7a0a601a5886206c007c800582d711f21d442b305870c7237180210202042616780d4863d01fc0fdc28f82111e82427800388fc11ee04a02d382691ef63ddc1340f8004cc424c84785a301a80f484cc1080210242081ab907e0c52107083e8271⟩,
⟨259,0x1b22d63e7402180f007083601ae0c905802440ca05501600a401a005,30,0x230829318c43fb00bf90a5153c3f802c789371e8026d450002f4212c387c152859b05e20ba01ab8bc415aa2660840108121043ba8630907d⟩,
⟨259,0x34dd9d0054026012206501d00b8058005,53,0x10671dc640a020c84f60b1e246407d86390206225856a8786080207c810688c80b360fdc0a5051f0b4e3dec7a30e1f13304200840909421320668433800b02da20840c700fe1ebe424c84785a311f809a043a012804cc03501e910820c5241f47750271⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨175,0x34dd9d004c02440ca04801d00b8058005,35,0x1700586020d0b3c292005787860b4e03501e90f31212842640b688421042063807f0f5f2126423c2d188fc04d021d02d2107e13e6040c4cc10802102420883e8271⟩,
⟨86,0x1a6ece8026012206501d00b8058005,51,0x27fc02b020d05440a903ef829317420a6434c870d06e00a7c0b204010f6a02bc2d20103054a002c421016d10423cc40c700fe0c5241f847e01280b4e3d7c1340f4604cc4258849908f0b4621d006a03d213304200840908206ae41f420e0271⟩,
⟨175,0xd37883435210c07903a017007402d012408802c0120064020005,21,0xe08119c1f801b6829306e0039000a0401047403504190f41214a427884c909421223ba820e0271⟩,
⟨175,0x1a6f10684301ae0b0054824410e06502d00b0032005,26,0x4f58abe0f0e1e280579028203e40188018a4902500d5c78d016d108420c84f98d451e0a23fc6938f41213242508488eea⟩,
⟨175,0x1a6f06b82e815209104381940b403a01700b0032005,8,0x4ca2e945d380af04d03d181330271⟩,
⟨254,0x1f907403901b00d70648318110087,6,0x58d89eb204e407c8331064⟩,
⟨259,0xd37e7401c80b105702a013009101d00b8058005,50,0x24285c11302374477180fe1d1c0ba079d07870f1412440af83fb09b81a742e2054d12780fd45d982651ebe09a07c2026607a41a9470f8357213c2b6476f8ed820fe2ab078d0f051330420084090821e82426484a10910c7241f47750271⟩,
⟨259,0x69bf3a00e405882a013009101d00b8058005,43,0x2c6c4f59024203c33c474702e80f0e1e280af869d211614901fa8d8115502ed06b281030c723d7c1340e1f07a40d5c56c8edf1db041fc5560f1a1e0a2660840108121043d0484c909421223ba883e8271⟩,
⟨529,0x34dfa42ce804601c80b00540260122074024011005c005,48,0x14162b882e089e91ba22f0879d0b410a9a1f4c4bb045101da05f81ba80e7081805541f908ce01fc0bd074702e80f0e1e2806a03d206ae3c6841908741e822b6476c107f1e0a266084010812104429484f109921284244775107d⟩,
⟨86,0xce8026012206501d00b8058005,43,0x35942e205240a9a422c1fb869d03e4057c200823a0422040c55600af108405b47a08ed81064426478d10941e0a424402b08ff025009987af826820fe21d03528e1f01a80f484cc10802102420883e8271⟩,
⟨145,0x34df9d013304c023011007c83d81e40c604c02400e404901700b003e005,39,0x399846708c812d60d081a2081b0ff21fec0ea80a0023c0ae428e8925127807880a400ca0802024406a04eb046e0ba884083d2210420c843a0ed820fe427884c9094212241f420e0271⟩,
⟨175,0x3f20f607703a01ce0e406c035c192087,4,0x13f803f88330ad9⟩,
⟨259,0x1a4005400b8058028,5,0xd650b8814902a6908b⟩,
⟨498,0x33a00f9074039c1c80d806b83501920c004c02400b003a01700b0050005,25,0xce71bfa2c2007f0ac813f42a9808186990d3a030438e8f5f04d0387c1750f1a15b22660840108121043b7c83e8271⟩,
⟨529,0x1a6fce809981f20e4070836019a0c9048022007402e01600a0040019,44,0xc722ad469381fe020631e434e90691df83bec17d90241dc60bf04ef80fe1f7009ac7aa026a1c3e21d011b82ea15b23b7c76c107f15a22660840108121043a3878d0f05213242508488e731dd441f46308271⟩,
⟨498,0x1a6fce803901b00cd064826012004a02300e806c02e01600a003e005,57,0x2b10ff2248475800af057206946070ee301b80bec1fd869d020627e84fa8211119c10300f900071eb23e901358e1f07a413ac422883210e82b6476f8ed820fe19e4568899821003a3878d0f052132033484a10911ebe09a0849908f0b460ba8840908208383ba883e8271⟩,
⟨145,0xd37e74013006501d00b8058005,78,0x82e0d8e20cc418c77c02fc0c7223382c385830404103002103f7029007c874701ae0f0e1e28048844900ee06a433c87d30f6e002c0548edf15b200ac0b68ed81064033442d10991e3442507829091000e23f047f88f702503dec7af8f8e1eee09a07dc0f9b04d63d501350f8004cc424c84785a320fe387c43a00d413304200275823705d4015884083d221043ba883e8271⟩,
⟨498,0x358fa6ed1fe74042020d102026012006501d00b8052005,49,0xcb71e62163c2c38c8316fe0ccc31c89190d821144101004206c001dc0d4863d041a002c054840c108405b4410824b07ee05202cb800711f823dc0940f7b1ebe3ddc70f887401a8266084004eb046e0ba884083d221043ba883e8271⟩,
⟨529,0x67401f20f2070832413006501d00b8058005,48,0x1bfa418c673864a16102c2c6e80aa50b3c02a4564016d108a025c0b0070d1a563a0846e88ff02503d7c1e902ea20fc1ed44fd0998210042048410d371a4e147c0f900562126423c2d1826904cc09a02d3809118c23ba883e8271⟩,
⟨676,0xd37690334411807c83c81c80c905b82a4130090030815406c02e01600a0040014,22,0x73f86611a5414841d0070d03c4374038e040c108a169c11b82ea07a434dc5528998210042047750271⟩,
⟨397,0x358e11807903241700a904c021c0ae005,7,0x2ad80c6818e10b02164775107d⟩,
⟨397,0x33a00f9079032413006501d00b8058005,34,0x2cf02a4048a20840c6820d0422349c47e08ff1ebe21d006a03d21330420027582ea2102420883f051f03e40158849908f0b4609a413302680b4e024483e8271⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨205,0x19d0079032413006501d00b8058005,72,0x190a25d86af01890cc019942288edb18302320431100d00ee16784f690032004002c05487d2157205b4422802c1a4c14840cd08211a662a9885290a10e1a219c0c700cd1e083d0079f873b1e82063447e08ff02503d7c84b087401a808dc17503d220fc27e828f81f200ac424c84785a304d2099813405a7012226608401081210441f47750271⟩,
⟨397,0x19d006482600ca05501d00b8058005,44,0x162c232056a071c1d5a1c143eb059e0cf202a4015816d025009a87af823705d40f4883f09fa1330420084090821e5e34dc6938f041e34033447f851f03e40158849908f0b4609a413302680b4e024483e8271⟩,
⟨205,0xce8032413006501d00b8058005,29,0x59e0e0a0fe404c06931042063406688fc1ebe21d01e902ea2102420883f051f03e40158849908f0b4609a413302680b4e024483e8271⟩,
⟨397,0x1a6ed36e8ff3a020d10203cc1900a904c0194010005,7,0x1e180af10941e623ccc849908f⟩,
⟨529,0x36a1b23d2003d81d00c105b82a40ca05501700b0050005,10,0x4bb01891b98342846108610a423d04852909e⟩,
⟨350,0xd91e74013006501d00b8058005,71,0x19b86c08661202e40486770c0e1a4a3bec79d0976041a23201b283fb0e381c341088a6a0b3c18f40548edf15b205b44228ed81064425055307861a4e251c781815e1e82427847f81281ebe41fc70f887401a82660840107e214425280c680cd0a3e07c8849908f04d2024411b82ea00ac42041e9108204cc09a02d385a311f83ba883e8271⟩,
⟨397,0x329014809804400ca058028012408002e01600a0040017008803801a005,4,0xa3a1ea01530083⟩,
⟨86,0x674013006501d00b8058005,56,0x1182232079f83420f36063415c81a603c4002c054840102da1e183868821212805900c7109902bc033428f81f2012208dc17504eb00ac035084003d2210221d0841000711f804a02d382691ebe3e487ac82681ea809a87c0026621364258849908f0b461070138907d⟩,
⟨145,0xd37e6901820a904c01940aa005,33,0xd511762393c11e897602fa08c83c501891278230869508611a58428884910a5213c251c78d08fc107a3b7c76508451e82426484a10911e0a23fc1388eea⟩,
⟨169,0x1a6f0b0052028c07103301840b0049020808003e005,12,0x35e11ac0b707260f5e1e48003885a2128424446e907d⟩,
⟨169,0x4c02440ca06102a812408203a01700b0012005,43,0x1f18794893c01522d041d3041d0fa625d808c036d074805d03d1023a0f6a23fc47b90830b423e387c902681f7009ac7a090a5213c426484a10910b44015842280d702da2108434083d083831841388eea⟩,
⟨205,0xd3783a01c80d4054822010e048,19,0x339c6fe8b0801fc2b203c3878a1e34349c76f8f4121322a9856c8f051d9442508488eea⟩,
⟨169,0x260122065030815409204101d00b8058005,22,0x149800b02300db405487a202503d1813310a5213c426484a10910b44015841e80d702da21081ab8271⟩,
⟨350,0x34de0f207082a413009103a01600aa049022010407402e016005001a008,28,0x127828ac0e302cd079e1f8015101c00526107414c83700b423d7c1340f4604cc426484a1091107a1cd41ab8c611dd409c483e841c⟩,
⟨397,0xce883c81e20e105d02e01520a0048823010e028,2,0x4ff8542⟩,
⟨350,0x130091032815407402e01600a0010005,59,0x2bc05d40fe51792418c83407d31bfa05fc3d7817d1278063416683cf08020578152800b025009988511092214a427869380d702da210876f8eca1e820d5c46408ce015203344f98735108a251c84c909421223c6878288fc11fe1680048851e210616842d100561dd4318483e8271⟩,
⟨448,0x1a6f07083601740a905002441100710328154092005,30,0x5780ba81fca2f2483190680fa637f40bf87af02fa428884910a5213c251c78d08fc1a4e3b7c76508451e82426484a10911e0a23fc7750c61⟩,
⟨350,0x9804881940aa03a01700b0050005,37,0xa2a1df0150849e01c0059a0f3c11d015e119c232005480cd13e60d5c7a08947213242508488f1a1e0a23fc47e08450e6a1680048851e0b44420c2d080561dd4318483e8271⟩,
⟨205,0x69bc1d00e406a02a410e048,3,0x27e80668787⟩,
⟨448,0x8c01540920410100064010005,3,0xd420083fb⟩,
⟨206,0x1a6f10a884041a15c0a003c41800a904e81940c005802a813008203a01c0080038005,29,0x49f12fc18f445403651d3e033846708c8025042784a38f1a11f8349c06b88421dbe3b284228f412132425078288ff0fa642447750c61⟩,
⟨206,0xd37885442020d0ae05001800a904e82300ca05802a81040740380100070022005,29,0x7c61e5225d80bc00ce127803287a08868107a1ed43e9808901ae04a00668735108a251c78d0f0511f823fc852909e213242508488eea⟩,
⟨498,0xd37e74429014608803000e2066024811007402000f8044010005,10,0xd7822401400d0c3d78330000e216884a1091⟩,
⟨529,0x34de0f107403901ae0cd05d02a410e04e,26,0x76c87f419da284c6840d5419d440cc8038cf319ea33c45518eb31d341fe478d0d271dbe3d0484c909421222a9856c8f05⟩,
⟨206,0x34de21510808342c015c0a003641800a904e82300ca055027810407402000f8070022005,22,0x307046b019c3b6846488621e823b2805000cd0e6a21144a390992128424478d0f0511f823fc7aa0eea⟩,
⟨206,0x4c01940aa03a01700b0050005,79,0x11e44bf02b31e303acc4908cf119da033831c80a0056c0d04108893c03e40e9820e87d30f6e009004482ea07a20a940e0000b047a033426b8b7d02bc2b6455307350b40024476f8eca02da035c41e884511ee04a013490830b423d7c7c70f9204d03ec47dc0fa41f3609ac7aa026a1f0809987a090a5213c251c28f10992128424478d0f050b44015847f88fc083809c483e8eea⟩,
⟨350,0x353a0f1074039c1c20d806682e815205c0250124022005,14,0x6c80d1720b6418c6f80d3b1df0031c78d0d271e82426484a0eea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨350,0xd37e7473759760a4051823011005d02a4130090032817009404902080e8032005,51,0x25f8767872e0e740ca0024106420c60b0c0d78d3b010a08902f203430f5e0cc049e015e0fa60e8004481e105d4135c00388f7025021687a090a5213c251c84c909421223c6878288ff11f803500b4823a0e840fec46408ce02103ba883e8271⟩,
⟨350,0x98032812408203a01700b0050005,65,0x88d1df62bd84bb0bc90fda05e839f893c031a0a4c43689f306ae057846708c802103d7c7c70f921f3c09ac7aa026a1e8c3c6878288ff213c349c28f0f412132110421f043a089010a422e8998210021cc152800b047404a013300d40782208406708fc04d0216884a10910b4401582d0816920fa09c420e0c61⟩,
⟨350,0x4c019409203a01700b0050005,26,0x3c9022a127823084308d2c0b40057811d01691e82426428f03c11042033847e026810b4425084885a200ac1684138907d⟩,
⟨206,0x2600ca03a01700b0050005,57,0x6870b3e25f86ee095f1e8a26044bb0dfd1a7a1c78024093c0b403b505618d2a019a1e1c3c5015e13301a94840044810e610a421f844108ba20840670d27128e147847e05a104d03f2c7e8826b1e343c1447f885a213c3d0484c90942122168802b0eea20fa318420e0271⟩,
⟨256,0x1a6fcdd050025012607802600ca04802080b8052005,53,0x4990d020e904bf08ce1e8a260477d8ee312ec03f82cd84fa1db006a4034086809da082816583c115ac158005d01000adc1cd43a1000711ee04a084190a22124429484f078a1d1c1e1c78d0f0511fe3d042c388fc1278426484a109118c21070775107d⟩,
⟨350,0x358fa6fcdd04601d00d80608260052005,21,0x3508180fdc11c883207a221cc84004de133022fc55710831e82426484a10910b2e09c483e8eea⟩,
⟨397,0x23411803081680aa03a01c0064010005,3,0xd420603ec⟩,
⟨498,0x98032816809003a01700b0032005,81,0x5e0034618e47128c8b1b1c321c6b88c621cb8099426b8b7d1810394c78c0d8a13e827d482e1027203e3fc405780fe20cc419083190681dd23a1073c0ef8119c063411c800702503da013510a5213c15b80800f8404cc3ddc7bd8ad60e6a16800af0e8e1e341e287a090992126423c2d18f5f04d016843c38f0511fe211406b88320b363b6043410942122168802b00ce20fa3ba86308271⟩,
⟨43,0x69bc1ec0f106b82e810e065030015409003a01700b0030005,50,0x6b887cb054a3970132802b0016394c6c502cb04862b74813901f10fe02bc07f106720cc419083183701d0839e01dd08ce025009a813310830b423eac134078a1d1c3c687a090992128424456b07871e0a23fc42280d702da21087750271⟩,
⟨227,0x6b273481f907b03c41ce0e406c035c1920980308104030005,16,0x1902038c60309f413f227d407f10631d1c3c687a0909915ac1cd446e907d⟩,
⟨43,0x4c01940b404801d00b8058005,53,0x36512ec18f479484a11dc6038c1d2002b079e07c82cd80d71db020c8434012804d2420c84f07350adc04002d0015e1d1c1e1c78d0f0511fe1e287a0909921284244849908f0b463d7c06705a200ac3e101330f771ef609a02d08c61083841f47750271⟩,
⟨498,0x1bab07c83dc1ce07a0308178082037,3,0x1a1478d895f⟩,
⟨498,0x69bf2ec17c0a7046022c0f106c03240f406503081780a804a023010407001e00c8050010006,32,0xeac0d243fc8eb312420ba005780fe1d8601208318ee303e4069879481e10e320fb447b885a213c3a3878d0f41213242508488ad60e6a3c1447f8eea⟩,
⟨43,0x2600ca04801d00b8058005,69,0xaef204827a45dd086d14a0294c4fa00361cf01dac46701f20472035022403c110e610a421d043f0882117441e802b15ac04002b707350b40057874701ae0f0e1e2800388f70b423dec7af8f8e1eee3d647d582681f963e901358f8404cc424c84785a31e343c1447f885a1e82426484a10910b4401580670c611dd409c483e841c⟩,
⟨256,0x1a6fcdd08102300f107402c0130068032816c0920410160040010005,36,0x1b8622346eb904912ec3f947f18181179a0b7477c03f405262338464000b0210035017503c110e6110422e883d02503d187a090a5213c426484a109102d241f4775041c⟩,
⟨498,0xd37e74737414807b03c41d80e806002600c00550248110062029,15,0xea812a0bcd1036368c77c08ce11903d0484c9094212215e831c8271⟩,
⟨169,0x2600ca04101d00b8058005,46,0x1d50108015207c848e84f90b36210876c083210d0040049e09250c7202e809e81350e8423f009405a104cc3dec7af8f9204d03c6878288ff214a427884c909421221ed40b4857a0b44015811d802b019c3ba883e8271⟩,
⟨43,0x13006501d00b8058005,31,0x1d5c0d78254021620c81e888732100266055705a0015215e80b4802b0b2e033842d10942122168802b0f921f1c420c13405a1000e23dc138907d⟩,
⟨26,0x69bf3a39bacbb835c1a00c0032815408003a01780a4032005,56,0xc7208086c7050a181039704fa8e5301fc4170813901f132e4198832106320d03a1077c08ce1ab6103034e801a0e14176878d08451dbe3d8c1fb89190b0e23f00080239025005b406b878a0af43d04735058b01f03dfc852909e213242508488f0511fe41f47750271⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨169,0x34df9d1cbb03c41c80e106b830008003a01780a4032005,37,0x64e01ee02d464b031a16fa302078c02e813e827d480b9012015e03f88340e841df0176876f89190f1415e87a08e6a0b1603e07bf90a5213c426484a10911e0a26608400eea⟩,
⟨206,0x37af9ba04c01d00c205a02a811007402c014806401a005,15,0x3d2014983121ece00c81b680ed031a103006b8f6304720fdc20e0271⟩,
⟨26,0xd37e747374098032816808003a01600a4032005,36,0x3402a473c08ce019c057847f909321203b6043408421ec624642c5858711f8004011c812802da035c419078a0af403e07bf90a5213c00ac7a09099212842447750271⟩,
⟨26,0x69bf3a2098032816808003a01600a4032005,20,0x117e1c2c46f001a0f1415e848c80f80056424c8480f411efe429484f1099212842442cb8eea⟩,
⟨169,0x69bf3760e706b82a0080005,22,0x703819b20ce3a184c78996117e38405570eda1c921c2c46f0ef72126424076f8f41213242508488eea⟩,
⟨206,0x1a6fce883d81d20c005681d00ca06002200e8052005,39,0x41bc8320e251c0e1a646b78ea51df61f4c105023b123a25d80c0055e02fa1e1c27c819712663a1848c88fc11ee04a078288ff214442487a08f7f214a427884c9094212223204670271⟩,
⟨256,0x1a40cfe87e41f20e707083601ae0c005d02b810e036,10,0x3370c0d14d42aa433a8ad920c6404880b9068⟩,
⟨397,0x25006502480dc05e029,5,0x2130a1215b411d8271⟩,
⟨498,0x34dfa40cfe83a01c20d805d021c0ca05a02480bc052005,26,0x49e017d0ae0374476f01000cea063447e05da1e0a23fc85110921db021a07a08f7f214a427884c8aae212842442cb8eea⟩,
⟨529,0x6c8c3f00e807383841ae0c90328110052024,12,0x12ec13e877d893c0b0e3b7874208fc1dbe3d04852909e⟩,
⟨206,0x1a6fd20674737409803281800b403a01780a4030005,42,0x1d50247059627d008000fe04221e1c0f900ce119c2320094016d108420c876f8f411efe429484f109921100f3c557059715b2266084003d121063c1447f8ed8212842444340d5b0bb409c4775107d⟩,
⟨498,0x69bf3a21f906b8324130065022010007402f0148060028005,50,0x64b0e3908fc19381d18247016a01dc1d50c0f00200b2c4fa09f5048602bc07f0e8e1d0204a02ed0f1a1dbe3d047bf90a5213c42641e78aae2128424456c899821000f4484180a90b2e3c1447f90632024405c834041c18c209c4775107d⟩,
⟨498,0xd37e7443f2098032816808003a01780a4030005,53,0xb391e522ee8152887f12ec2494175001402e0206c1190178028802f411d885d04c61e1c0f9106811f804a078d0f4101ae05b44210832214a427884c83cf1ab6176806703b9155c266084003d1210602a42cb8ed8212842444340f0511fe41f41388eea⟩,
⟨397,0x1a6fd2067f73741f806402600ca06102d00bc052005,31,0x3ca47060dc612ec249433a8176046405e00a2018d047621743c388fc1e343b7c76c08681e823c1447f8f7f214a427884c9094212241f41388eea⟩,
⟨529,0x1a40cfe87e01f20f1074039c1b00d7056823010e036,18,0x5998f241b6c33d080690100cc6339c7188dbe1ba229a85548dc60cea2b647718edf⟩,
⟨531,0x34dfa40ce8e6eb2ec1f8078835c19209803281840aa03a01780a4010005,50,0x6030a0a1424283c8120ae213d22f1452802e80ac80c6831c82020a1215b4108818912ec3ca47bf9088155c165c56c89982100356c2ed08dd1dc63a3878d0edf1e0a23fc7408f41054a004009410a5213c426484a109102da035c775107d⟩,
⟨531,0x1a6fd2067473759760fc035c19209803281840aa03a01780a4010005,31,0x37f479d069912ec082827d055e1278161c10988fc025005b476f8f7f214a427855709982100165c7408e8e1e343c1447f8f41213242508488eea⟩,
⟨619,0x6c8f3a39ba0fc03d81d00d806b8300130071032818408803a01780a4048018,20,0xa1213b41d4869912fc37446fe8f451e7425d827d055e0b0023f07bf8f8a214a42787718f41⟩,
⟨26,0x34df9d104c01940b404001d00b0052005,69,0xc061424283c5710b4508fc0e981d1827809d826a881310241fca25d85d98bc514a0294c794893c04d6019802e024304263b8c7470e81031a07c846e80ce1ab60ee456c8aae133042001e883cf210602a400d0597025017680158f1a01ae05b44190edf1db021a07a08f0511fe3dbc852909e21324250848908818c21070775107d⟩,
⟨206,0x34df9d107203501920c004c0100050018,15,0x42001e889982106033438585310f6a3a3878d0f051e82426484a1091⟩,
⟨206,0x69bf3a20e406b835019209802000a0030005,16,0x7a24200841899801522b4469500ce1e343c147408f41213242508488eea⟩,
⟨397,0x34de1f807b03a01b00c102d0110032014,14,0x4bb035b1c8a22fc695109321203d04852909e213242508488eea⟩,
⟨498,0x33499490e403a01c20d80648318032009,5,0x2e915ee08dc1218271⟩,
⟨531,0x6f5f3a39bacbb83e818008003881b80d803a00c804401a005,12,0xcf20d480470603083e0cc003b8f631f8841f420e0c61⟩,
⟨206,0xd37e7443f00c904c01940b404001d00bc050005,54,0x57b8b2405d2084c00801f20bb223e84bf093c1df43bf074208ce06b625d8812106c21003ce84c909961330420c6a000cd0e1614c40c680ce13023b8c7350e8e1d021ed40940f1a108a035c0b688321dbe3b604340f411e0a23fc852909e213242508488eea⟩,
⟨397,0x34df9d10fc03d81d00d8039016809204402000a0032005,21,0xef8119c24f00bb017d1a8014c40c68ee310d04288849109e1e82426406b8401106442508488eea⟩,
⟨397,0x69bf3a21f806c01940b404902000a0032005,27,0x240029884f91266351448c818d11f823dc09410a2212405b442108321dbe3b604340f411e0a23fc852909e213242508488eea⟩,
⟨531,0x19d107c82e4080028,3,0x14c47080d27⟩,
⟨619,0x35eda6f0fc04001ec0e805c02a4092005,11,0x5d846488621c1834ec84f0f41213242508488eea⟩,
⟨674,0x69bc2020f50390168092005,15,0x233877c0177127825d80be8f3a214442487a090a5213c426484a1091⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨676,0x1a6fce887e01d00c806002b813006502d0100050005,53,0xcc60f92336048e8b401ab60edc27c83a6077208f43d78256046424f079487d312ec117c43f836d031205c046488621a800a8813590830e1614c447e0128108a035c0b6884210643b7c76c08681e0a23fc852909e04263d0484c909421221e1c7750271⟩,
⟨145,0x69bc1820a904c01940aa005,8,0x11bc420c46100911e82426484a1091⟩,
⟨397,0xd37e7443f00e806402b813006502d0100050005,30,0x491825602ea23240c6840107a242004cc1083155c02a404882a411f83c6878288ff10643b60434109d04263d0484c909421221e1c1388eea⟩,
⟨169,0x69bf3a21f804c01940b404001d00bc050005,37,0x3d104ac420046489981200420c5570531015213e44998d45123206343c380ce11ee04a02ed0f0511fe42888490ed810d03d040b688421064429484f1099212842441388eea⟩,
⟨206,0x35939d1054021c080028,2,0x5570531⟩,
⟨397,0xd37e6e846222107402e015209803881840b4049,12,0x1750273011e8243079e071c12b0997200e420c138907d⟩,
⟨397,0xd37e6e846222411083a01ce0b805702a41300740308168092005,28,0x1aa831c86748f291278063443f897602e005d80bc085d10d020c87a090a5213c426484a1091200e41bc55309970f6a318483e8eea⟩,
⟨676,0x2240d403c41d00e705c02b8152087,5,0xb7d1aa829086748aa6⟩,
⟨26,0x1a6fce882600ca05a02000e8058005,52,0x1ade355c7148c721d4a3bec3e9891d12ec060027c817a0f5e05f449e02a4119c06343858091019a251c067106f200e265c832906420d002a4109801a11f804a02ed002b2144424878d0f0511fe3d04422816d108420c8852909e213242508488c61⟩,
⟨145,0x69bf3a023107402b81520a602d0160092005,14,0x6502f3127833186750cd81ab4401c6938f4121324250848907d⟩,
⟨145,0x1a6fce803a015c0a90328168032005,34,0x7948976046405e04648d40054409ac8340091080208e855300cd1a4e23f084f084510643b7c76c08681e82426484a10911e0a23fc4cc1080210242087750271⟩,
⟨169,0xd7b69bf4819d00fc03c41d00e705c02a013005502480b0048005,32,0x1e5225d80ba817811920844292054d07f20fdc152829f0028100411d0ed81e823d8c852909e2132425084883d213304200840908221163ba883e8271⟩,
⟨169,0x69bf4819d00fc03c41d00e705c02a013005a02200b0048005,23,0xd6c4bb08ce1e743a106fe87870f1402a406b88321dbe3b604340f41214a427884c909421220f488410eea⟩,
⟨397,0x34df9d011803d81d00c605c02a013007102d0120088005,42,0xff0679046e055831782ea09d63be854f04f6119c0d6c4bb0f3a1dc637f43c3878a1db021a07a080d710643d587b190a5213c42641e90aae212842444cc108021024208814906820da41f41388eea⟩,
⟨169,0xd37e9033a023007402e01500980328168058005,31,0x23206fe825602fa063449e00a911f804a0851109202da20c876f8f4121320f4856c8998210042048410f0511fe3b6084a109110d041a01388eea⟩,
⟨381,0xdebe74013005502480e0048005,9,0x29f0028100411d0f6307a4420883e8271⟩,
⟨397,0xd37e7404cc1fa0e404041d00d806483181500980388154070008,21,0x1fe0c5e13ac77d04f6119c08747a08f561ec6429484f1099155c4250848899821004204841107d⟩,
⟨529,0x4600f907903a01c80d806b8324110087,5,0x9eb13d440848148eea⟩,
⟨169,0x69bf4819d011803a01500980328168058005,40,0x5f813ac0c682e813e8090c1088ee30f0e1e280be8dc31b8c1a64054906d20d040a40940f1a10643b7c7a08fb9214a427884c83d215b22660840108121043c1447f8ed8212842444340eea⟩,
⟨397,0x6c8f4819ba07383601ae0b605682a00e40360178064022005,8,0xb0e0c5807c054d0cea3dfc852909e⟩,
⟨175,0x6c8f4819d00df06d81d00e706c035c1920c005682a0112065017806401a005,34,0x71c8c0f015e418c6fe8c961b7c19943318dc6031a11f8224807700ec0ba04fc89f511f823fc2ed0edf1e823d8c852909e2108387c56c899821004204841107d⟩,
⟨397,0x34df9760e403a018c08803a01540900440120064010005,21,0x40c06da23385e202ea00581f4c4f289df01ae429484f099821001e287a09099212842443c38eea⟩,
⟨674,0x1a6f068832412207402a8110032014,11,0x10301b688ce0fa62f105e110a5213c426484a1091⟩,
⟨689,0xd64e7403f00f6074036013006102d0110028008,14,0x79d0dfd12ec1a641ad821d10643d047b190a5213c42641e91082⟩,
⟨707,0x1a6fce808743200fe07b03c01d00e4070832418c0ae04602200e80550220064028010,15,0x33c46bf0a1213382b8417882a205d43c687828998210042048411055⟩,
⟨175,0x69bf4819d00df06d83200e805682600ca05a02400bc010005,57,0x67906a401d83018327058623e82ec8976127825f877d0efb1d083bf046702b120d240900c689811dc603f805782a5002004a006b816d108420c876f8f631f88429484f0ad91e0a23fc76c0868155c02441e905da1330420084090820f143d0484c909421221e1c83e8eea⟩,
⟨397,0xd37e74043a1f80c804041d00e4070835c1920ae05682200e80550220064028010,17,0xb4c05860bd07420efc1dbe3d0484c909421222b644cc108021024208782907d⟩,
⟨175,0x69bf4819d00df06d83200e805682600ca05a024010005e005,48,0x1e7437444bb015d06b623380c6902413ca0a8877182ea00ea03f811b805c048602bc3c3878a0250035c0b6884210643b7c7a090a5213c426456c8f0511fe3b604340aae01220f482ed109421222660840108121043ba883e8271⟩,
⟨349,0x1a6f07f83d01d00e706302e014c06102d0124010005,13,0xf2919de25d8119017810d03c6884f0f41213242508488eea⟩,
⟨145,0x1a6f07402600ca05a02000e8058005,57,0x1001bfa2338464015d192c36f8332866314d42aa433a854d08fc0fe41fb8699089205f4072023a015e356880b90121fca02a434e8aae012204a02ed002b10643b7c7a090a5213c426470f83d215b2266084010812104006878288ff1db04250848886820fa10701388eea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨26,0xd3782600ca05a02000e8058005,40,0x1f1e3ec00d7844e0f1e042c072017004ac09b83c38180082a065c4998e86123202441e9108200343e5885288421e824278419085a2132428884a0f052124424400388ff11ee1070138907d⟩,
⟨145,0x19d007883841820b80580274118040,13,0xfe32036280c37e0e4816fe32f8644099821004204841107d⟩,
⟨169,0x6c8b58e11804c01680a8005,2,0xc70827⟩,
⟨175,0x3647ac8d1f67402c00f907883a01c80b805802b813006102c010006c028,35,0x12b83eb07f81d5a38647948f2a1302423c551906d09b61c3c6630ce91a5837707818cd80e0a2a942a686771ab8422846e8e1f09ce26608401081210419e483e8eea⟩,
⟨349,0xdbe0304120070,3,0x24e85bf8b84⟩,
⟨381,0x37ae06803081680a80490100064022005,32,0x1d5a1f08162094f034220807a68f581eb4069815c82bf0394074033c8083009a0c040f1025101ea3e587b18f56000e035011b8407068441f420e0271⟩,
⟨397,0x2200f807802400c205a02c8080032008,7,0x423c1001093126e103c5c2107d⟩,
⟨689,0x1bd7d3769b015005601b8080032011,4,0x5f01538844907d⟩,
⟨689,0x6f5f2ec0c104c02400c205a02a00dc032005,28,0x15a220b00549093211e0ac4430818d16fe21a07ab00f21330420011b886201200ba81fc8f6309c442188489094106441f41388eea⟩,
⟨71,0xdebe9bb3a00c0054026012003801b8044010005,6,0x19980470d5e2df4372107d⟩,
⟨71,0x37afa6ecd20300150098048018407003700b8044010005,10,0x948562072c15300c90047041c1b907bf907d⟩,
⟨707,0x37afa6fcd2026012007002400e806e0300148064022005,12,0x16200ac28b82470252094c0920f7f07f22554138907d⟩,
⟨708,0xdeb83000c205902080e006002d0100044010005,7,0x20280e8048a00f016e07ab0f8a⟩,
⟨727,0xdebe9bc1800a804c02400c204101b8064022005,59,0x380c82d8dc61d6e370c75a87c10ff21fec055897e10141ca024c85cf0a3c0b1073a0eaa0fa60b0c247803a128c0cac25084a911ba3d587c503f901e221880aa909e1d1c3ccc42e81c109c208dc2208434083e11744190245011c3d8c84188de1e82426484a109118c2107083e8271⟩,
⟨585,0x6f5f4de0c0054026012006101b8064022005,27,0xb0c124831a019c0b5c4cc10802106107c46f043408ba3d040aa883221324250848824501e213840470f6304e21070630907d⟩,
⟨71,0x37ae0c0054026012006101b8064022005,11,0x420c0239086049207841fc80d41ec6138411b8271⟩,
⟨585,0x6f5f4dd9d106002a01300900308164022008,8,0x3ba1588405054c098e1384372107d⟩,
⟨585,0x37afa6e06002a01300900308064022005,15,0x7e44050333021a1abc12480360dc842185be8f561ec608dc83e8271⟩,
⟨707,0x37afa6fce802600c20300100064022005,52,0x159e3ca447a0976127824943c5078700340d6c1a60342103601e004101d503923d584aa90a221243ccc84f0f4121321abc04906991330420084090820fa605f834b821e05721124073883203c4104443a10942122035011b8f631dd409c483e841c⟩,
⟨727,0x1bd7d3789981ec0d7066821c0e006102a81440620240100064022005,21,0x102720cc1d3c17e00100f140a581a100d41f7208dc7a089251e66255449e1099212842447750271⟩,
⟨707,0x37af9d006002a01300900308064022005,64,0x20de41907148dec19123aa879d0976130221fc25d042d09700b5c49e09250c5e0b0c6ea01e50cea1f4c22884491330153434e817e01ce42001fb86990d2e13f8049083208223b60840821e0d5e21d083f908211ba2df406a0f631f72138411b8679008e2554799909e1e82426484a10910492107083e8271⟩,
⟨727,0xd64e7441800a804380e8062011,3,0x33818d032b⟩,
⟨71,0x1bd706002a01300900308064022005,41,0x26700f002ac0e783490ff61f0801d02d713303d6084001a610e610a421a04410822078404803fe058623787a0885a2132425084882490cf2011c11b800701a83d587b184e104e241f4630841c⟩,
⟨585,0x37afac906002a013009003080c0032005,63,0x2b6c3e980fe127837d40bf0dec0e4c260435f8ad51d1c371879d049907be1e283c38676091e42441ac83900478090c2a580ce0a98107c01a80ed1db026601c000e51064104443406a505d221cc357108311bc3d0484f0f3321322df406a0f631f1413841ff108221020ba80238eea20fa10701388c61⟩,
⟨402,0x1bd706002a013009003080c0032005,73,0xe3d1c5a3adc3328d761e74377873d107020b640482d8048f11b816e03608df01be20e808458dc611b4427824488620a3824640f0840e0d48064849e011c034600d012580ea01da080812782390248260439a874310e61ab846b054c09301b908431091212809245be800701a83d8c7bf8f8a09c2424c8478c1f07fc420884082ea008e41f47750271⟩,
⟨585,0x1a6ecbb8300150031,6,0x3570616210c4208840907d⟩,
⟨71,0xdeb83001500980480184032005,62,0x25c081b10f8279407f0df51c0237b06e30f2919123ce82950ad512ec0d641c884500f141e1c1ad841f210608f0034024305a8237801a80ed126624f07a0909e1db00e000728411213242508491091049221a0314062f03240ff8841108105d4011c46e80d41ec63ee42708eea08383184138907d⟩,
⟨402,0xd4ee9bc1ae0b005482601200870308160040009,27,0x12c43e989811278277856a8df3156e401c3c5078713a208f412188dd128e3ccc4ac8d27210623787a0909921283ba8138907d⟩,
⟨585,0xd64e9bc3900d706682a410e048,11,0x277c4fd0ad50f141e1c7a0894721323ccc4ac8eea⟩,
⟨402,0x1bd7d4ee9bf3fb97706002c01300900438184032005,45,0xf2912ec09ac1190178049241a081486611ba82a943e9867502fc0e8034e869703c4070401b003503242df406a0f6309c242784a38f3312b2349c02386ae082220c876c086810e623787a09099212809c4775107d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨402,0xdebea774df9d1cbb830013009003080c4032005,43,0x3a044c202fc161c375033c8675048a0cc034e8fd6200c419c1748735132e26484cb099803243b60419086810e61ab85be8f631f7213848440639128e011c7998959210623787a0909921283ba8138907d⟩,
⟨619,0xdebea774de230054821c0c205a0100064010005,26,0x794897602ea08c80bc02490fa605f834b80351ec642784a38f3312b2349c7a09099082220c876c0868212840a48340eea⟩,
⟨585,0xdebea774de23006002601200870308168032005,29,0x7dd09801f4c6f88ac604921e283c3823d04d640a47dc84e1128e3ccc4ac8d27008e420c46f0f41213210444190ed810d042507750271⟩,
⟨619,0x353ba6f11882e815209804381840b00550240080028005,44,0x1c5234f84c0836e096205a85fc87d317e62b145f00d6b1ad2355c5520dba161024f06910cd91e263c3455d09fa1a5203343c5078711ba42784a38d271e824264851094a12b23ccc84a0845200e3184775107d⟩,
⟨585,0x6f5f53ba6f06002601200870308168032005,40,0x198c3390755106f1a2e21fc3e9906420c60dcc0bf01750d2e3ca44bb0035046405e011d016804d609245be80d41ec6138484f09471e6625646938f412132011c4340411106442501388eea⟩,
⟨402,0x37afa9dd3783001300900308168032005,53,0x2fc0f140d301a101d50572375020f8675013a064884406790d2a078834e9082048a024011b86ae2102419c17490800e6a26584cc02491db020c8208886816fa03507ab0f631f7213844a380471e66256484188de1e82426484a0eea08383184138907d⟩,
⟨585,0xdebea774de0c005482400c205b0240080032005,44,0xff202ac4f005a01bea1f4c03c0981007407401eb0330069812a449e0ac313f41e283c388dd16fa3d587dc89471e662564693883d10e810d04cc1080046e0ba843988de1e82426484a0eea083809c483e8c61⟩,
⟨402,0x1bd7d4ee9bc1800980480184032005,16,0x96e0d08203824905d421cc0c908dd1f72138402388de1e82426484a107d⟩,
⟨585,0x1bd7d4e8300130090030816c032005,42,0x6f80d8f1e521f4c3fc848f0074077043108720658025411b84a907f60ba83860873086821d041e88dd16fa3d587b184e1213c251c799895911bc349c7a090992128011c0c90eea20fa09c420e0c61⟩,
⟨619,0x7e01fa0f907b03c41d00b8,3,0x38307948f3a⟩,
⟨707,0x6f5f593a6e066830016e0a905302580c205a0188064022005,33,0xd0c1d503c4c47a075503120d6c4bb026b20d024f033083390c72035084f09471a4e42884a509591e66104412288321ec6375076c08681e8242647750271⟩,
⟨707,0xdebea774dd97606002a412006102d0080032005,50,0x7948c861a0e25d849e05b106b60d3040d8078010407540e482c3154a0ae4228867721141124073908207401f4c386870c03c400b01228092046e2660175108001a83d5884f0f41128e426479989591064093820890941ec6107083e8271⟩,
⟨760,0x6d43647a6e07e83d81e20e807002dc152098044021c06c010,8,0x9b6275079482f21a4e3d04552907d⟩,
⟨402,0xdebea741800980480184032005,47,0x1c9816c893c05f0375033a097606b20d6c20f80680486093404903fb0e6a07ec386108221020b0c76c041110d009240c910a211bc25284a38f41213c256479990992128237406a0f631f141384023841c18c209c4775107d⟩,
⟨585,0x1a6e0a003001300900388184032010,7,0x1c9816c83fb0e18420884082ea⟩,
⟨146,0xdebe7441d00c005b82601200710308168032005,37,0x7f8036c27e81d002f90fa41e180f08aa5021410a8049010807f61cd4386000701a83d8c8478c1f008e01e40e80237058e02101a603391eac1384124909103243e2820e0271⟩,
⟨266,0x37afa6e06001c40c202000f8064022005,17,0x70d07f6169c0f080a3057203507b1808400f007401a6023706723d5820e0271⟩,
⟨146,0x1bd707403001300900388184032005,23,0x24818683d60e4c1c30224810a00ee07401a60339046e092446e8f561f143ee427090910324107083e8271⟩,
⟨152,0x37af9d107403001300900308064022005,58,0x5840aa51626370c7390ad40f8233603fc07fb0b601f480ee02c4211600e819606a410e610d0220841810ce24f0254882e06aa27e820608620f0c349c01b010807f6026039a87430e1823745be8f561ec61384849908f183e011c84310910324024811b907d083831847750271⟩,
⟨266,0x3539a6dce804601d00a904c02400e00610208064022005,17,0x93c06aa21804310786006c0420849908f210c424411b8998210042048410271⟩,
⟨581,0x6f5c1d00d806483001300900308064022005,50,0x66f0b080cc6401c80909de0fa4375055283a0005819dc56a81e2049c09140cd0d271e6221800c38867213224dc49e035513f42e1006a04e12126423c11b88741330420084090820e1a042804c0092008e307c7b1909103243ba8138907d⟩,
⟨585,0x6f5f643ac7cfe67401e00e805c02dc15209803801840b00490100064022005,44,0xc72341804204db0b62240c15c898100f008a02248dd4097600500b400e70334037c0c38867126e24e049e08dd1eac3e587dc887404a20d0812701e201a808dc7b18aa5133042008409082083841f47750271⟩,
⟨589,0x6f5f645a9bcfe67401e20c805802a413007403801840b00490120064022005,36,0x16701f246438d7119b023fc2d8853610fe01e0152822804a811440b8001402d0039c42287d212ae02a484c8f631f2c424c2cb8237210421d01a1008901a83ba8138907d⟩,
⟨707,0xdebec8f3f99d0078836017007403081600aa0490120064022005,21,0xe291c0235d87948c891e7416c443f897600f011440b801710028039c11b9082213c3d0483e8271⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨175,0x1b23d63e8fb3a016007883a01b00cd05c02c015209803081600a805002000d8058020,36,0x105412d46e88e5f1e5237748340d0c1e2637cc8010cc6015e35c46750cd80bb416c42d388dd0b2e41fc8450aa51330420084090820e0a19dc84f0f41106421d0775107d⟩,
⟨175,0x37ae0e806c03001300900308064022005,58,0x6918ac11e52065423084490572072803c00af0fa420c81618f41213c093429902490e0a1a6434b80890cee078804a824e068409442070786048a2e1006a0f561f721384849908f0b2e08dc43a099821004204841108a0e1a042804c0092008e307c7b19091032441f420e0271⟩,
⟨581,0x6f5f6479d007903c41d00cd06002e016e0b005482400c2050012008002e0140088030010005,23,0x37706a88f031582342c7948f3a032a118422482b90eaa07280080f56133042008409082213c3d0483e841c⟩,
⟨581,0x6f5f6479fcce803c81e20e806683001700b705802a4120061028009004001700a0044010005,17,0x1004166a35c46750cd8190e16c4228807800ee0a941228aa5133042008409082⟩,
⟨581,0x37ae0e806002601200610248064022005,53,0x106804d619844bb0dd402e83b603e902451e8242781268532049202241a107b51708424c847859720fe422812706970d3202541d001e201a82a944cc10802102420838286770382218805784e1046e1c34848810a013002480c90047183e3d8c138907d⟩,
⟨589,0x34dd97607903c41d00d906482a414c0980480184090040,7,0x39fc7a08cec0eda14c82cb8eea⟩,
⟨152,0x1bd707403001300900308064022005,32,0x1d0024dc49e024d0f0c09143828aa50cee070443100af0e1a04284cc10802102420804c023717083d8c2709093211e307c0239091032402487750271⟩,
⟨146,0x1bd707803a01800980480184032005,53,0xd2201fc37906a00f3a1ba825d833a037506b201a020f8ad503f603980cd0e801e6210400c38867125424f006a04e12126423c049087307f6349c3a189fa0f0c0420386108221020ba87b18c1f13300ba404c1083210c42440c900471dd41070630907d⟩,
⟨175,0x6c8b4da2300b003e41e20c9054821c10006102d0120040019,9,0x4c40ee63a0020808dd2126423c775107d⟩,
⟨146,0xdeb83a01800980480184032005,53,0x41f04f011dc14d84a409061af44bf0976213c02bc24c0f2a1e5226046f19007200640084e502f2012427e83c30d2702100fec3a1870c21042660439908105d20ba804c0b7d01a83d8c7b78f8a1f72307c27080472106421884881920838318483e8eea⟩,
⟨152,0xd6383a41920a9,4,0x1e0834c86998d37⟩,
⟨71,0x6f5c1800980480184032005,27,0x5a0114817d06840ba8840887421041c30084040704741e1804c0919012442440c900472126423c2708c1f1ec63e5883e8271⟩,
⟨146,0xdeb81a00c205a0248064022005,9,0x168045205f41a104071f2c08dc17f0271⟩,
⟨175,0x1a6d0748320152048,5,0x10991e8242503c00786⟩,
⟨266,0x3643ac707803a4152070,2,0x49b892e⟩,
⟨402,0x37ae0e906402a41200710308064022005,14,0x2170092080e02bc10002fe046e23747ab0fb91232107083e8271⟩,
⟨512,0x6f5f58e0e905482600e20610248080032005,21,0xd4d1e8220b0054886801ea10b846e8f631f7205a011484070f24246411d0f961dd41070138907d⟩,
⟨402,0x37afac707483201520980480184032005,18,0x11988d9210c1388100023a015e4224841108105d406480850b8416fe011c83e8271⟩,
⟨402,0x1bd707483201520980480184032005,12,0x5d402488408874210442243c4108f2126064848c907d⟩,
⟨402,0xdeb83a41520980480184032005,14,0x84783eb2126139c49b80981a7034dc0c90b841eac2dfc023907d⟩,
⟨581,0x6f5f4dd9d005401c40d00610100064022005,18,0x15a851f089201e003b80fb03a007541a6032f1eac3dfc3578237211641f883e8271⟩,
⟨589,0x3643ac707803a4192070,3,0x3a4049b8938⟩,
⟨707,0x1bd7ce803a41300900388184032005,13,0x109421222ab8122899805d4420084084e72104011c48c8192⟩,
⟨708,0x6b241d20c9,4,0x1d1c3d047999099⟩,
⟨760,0x1bd7d6383a41920980480184032005,13,0x1020c60424484a02c4058609345c20f7f16fe011c0c9107d⟩,
⟨769,0x1bd7d4e69b41d20980480184032005,19,0xba8049108110e842082a600ed09c4101c843078621223d8c48c819205f0424c847907d⟩,
⟨707,0xdebe9b41d20980480184032005,33,0x78703b00d300490237065c0ba4357086a2106420016188de09bc266049e0f41155c426484a030105f0424c8478f5616fe011c48c819208383184138907d⟩,
⟨402,0x6f5c1d20980480184032005,9,0x24f09ce18dc2a710890586064848c8271⟩,
⟨707,0x6f5f4d80a804801a0040019,4,0x49e18dc2a70271⟩,
⟨760,0xdebeeaf58f9fece803e41d00cd06082dc15009803081600aa04c01b00c00500140088038010005,27,0x41c07230f3a0ca635c84bb087f0fa214901ba83730ff601e00410349039207547ab04e71330420084090820cf21a5c10e8f63⟩,
⟨769,0xdeb89981f20e806c032418c0c105d01840a20390188044010005,9,0xe520eaa385400c034f052c206c775107d⟩,
⟨581,0x1bd7ce802a01300900340184032005,76,0x1c5235c883805240ca63ce803c098112ec072825d84ba0602319831302f80fa40ae46ea00df0058114422486750cf20788127054d15aa039c10e80f31d0021800a50c1e030e424c3c3108f0586065849509371278091404908dd170803507ab0f631f722dfc0c9087409ce08dc175108b0d48424484a0aae133042008409082008e2df43578c61083841f41388eea⟩,
⟨707,0x1babd63e7fb3a016008803e41d00dc06683041780b705402600c205e02c014006c0280088038010005,19,0x38a46b910700a48194c79d0078130225d80e504bb09742374273899821004204841107d⟩,
⟨330,0x1bd7ce802a013009003080c4032005,65,0x3011d002b503c3053506840b0c63307d2057218986ea00df0058114422486750cf20788127054d01ce08740798860029430780c39093032c423c495093712780cec19c08dd170803507ab0f631f722dfc0c9087409ce08dc175108b0d48424484a0aae133042008409082008e2df43578eea18c2107083e8271⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨707,0x37af9d0054026012007003080a0032005,46,0x15c82f8089219d40f100e701e621800c3892a126e24f046e8b8401a83d8c5bf819210e8422c352109121282df4357854d21261f48847854e155c26608400047007405287ab023705d4420484104e7083841f47750271⟩,
⟨707,0x1bd7ce802a013009003080a0032005,26,0x15a851f089201e023081d00108095c1a602c31eac1abc273823705d4424484a0aae133042008409082008e052883e8271⟩,
⟨32,0xdebe7401500980480184032005,76,0xd9425f832481ab0ca43f147bc10121264208041103171be22b3c4a7908f0fa21f043ea109312541fec20c021a030e20281a608090692206c2c40e100740079001002b1031a218806e024b01d4080809883f6028e0fdc09202c300740528122823713300ba884010812106139c43a1082210823745c2000701a83d587b18f7f1fa42dfc023819220fa3ba820e0271⟩,
⟨143,0x37af9d104c02400e00610148064022005,36,0xf841fec07501dc00740c6c0af08730868110446f0867126e24f05c20f5616fe011c0c9023910c420b820600902126423c844808f05fc3d8c1fb907d083831847750271⟩,
⟨38,0x1bd7ce882601200610148064022005,27,0xd740130836040408241fa80fb12f60c741f0834c011e103004802fe01a83d587b18f7f16fe011c092023907ee107083e8271⟩,
⟨143,0x33a397709404601d00c105402600e20610148080032005,22,0x4c88aac1c9e237870803e11058104042f840c10c4092c07680d42126423c844886810d441f41388eea⟩,
⟨330,0x1820a804c02400c2021,7,0x42508488aae210c1378271107d⟩,
⟨38,0xdeb82a013009003080a4032005,22,0x8e08de1278217c047824b01da0ba801300d41ec63dfc5bf81922126423c84480200294011c83e8271⟩,
⟨32,0x6f5c1500980480184032005,34,0x20f8077057207880e8008408220cb843986ae046e42001a602d4133024f05571099212842442a6054a004c052801000d41eac3d8c5bf80470838318483e8271⟩,
⟨38,0x674737597708803041520710308080032011,15,0x1e286950f41213242500e3909105f40d3011b86ae10e63ba8138907d⟩,
⟨143,0x69bc1f20d903881840b4019,4,0xf1409587750271⟩,
⟨284,0xdebec8f5939d1cdd65dc1d00c105802a40e20610100064010005,35,0xe4420f84bf022220f846989761b98342833a01e20382237406a0f631f724278430808f10643b6c76c086810e634a87a090a212942564799841c18c209c4775107d⟩,
⟨284,0xdebec8f5939d1cdd65dc1d00c105802a410e0710308080032005,26,0x7060e4f1e7441984bb100506b6275003402430238428876d894a1db0256479980d41a4c21a0439909e1a543d04775107d⟩,
⟨330,0x1b23ce8e6eb2ee16008c03a01b20c905d02e01600a904381c40c20580200080032005,35,0x116c20f882a09720d6407903f91024260433a0dc31bc61c1479790072006400855b09cd1cf639f04fd08dd01a8424c847908910d0023c7a088730838318483e8eea⟩,
⟨350,0xdd5e6eb2ee16008083e418206102c0140040017,12,0x83e0e4422f0976097612e4727898111ba1070630907d⟩,
⟨538,0x6eaf4dd9d1cdd65dc38010006082e01600610100078028005,11,0x1f813c85ab1940119c20f90810d5c41f420e0c61⟩,
⟨284,0xdebec8f3a39bacbb83a01820ba054826010e0710308080032005,41,0x3a112fc191446a0c8809760b841c8847e04342ac80af07050ce80788128879204741e180a51094023834580478d2a10c23d0484f08dd01a83d8c7dc87421a4c422443980261eac41f420e0271⟩,
⟨330,0x1bd7d9167441f20f0074035c1820b0054821c0c205a02a8080032005,26,0x8340dcc0cc22a944bb067402e208c0128823a0f0c306076d8e801a543d8c7cb04102126423c8449091212842641388eea⟩,
⟨538,0x3645ac70a403e00e206102d0124032005,7,0x15c3c907ae0474428479f8271⟩,
⟨63,0x37afbabd91674737597711086d81b20c105b82c01520a604c01c40c20550100064010005,42,0x41f04bf12ec0e4464288d408ce0b844bf0ca10742357c3e906600cca00fc0f101c111ba03507dc8742210200987ab04102122425084c8edb1830066843388732126423c8448f63083841f41388eea⟩,
⟨581,0x6eaf6459d1cdd65dc4421b60b003f41ec0c105b82c01520a604b01c40c205802b00d8040010,21,0x4bf108c235023e0c8512fc119c1708dca1942357c330066511ba423c84490812122425084c907d⟩,
⟨63,0x6f5f757b4ed916c873a39bacbb83a01b20c906082dc1600a904c021c0e206102a8080032005,41,0x6fb16d63284090024512ec0dd413d806800b800fc4cf0b0d154a03507dc8742210600987ab0410031c27e86870f3120062ae46930edb1cd630600cd086710e6424c84790891ec6318483e8eea⟩,
⟨288,0x37af9bacbb81840b005501b8080032005,16,0xd7e0dcc13a845b083e01a002e035903820fe406a0f631ede10706308271⟩,
⟨63,0x6f5f3a39bacbb82601200710308080032005,60,0x11a825f825c8a62108c206c57689de0ee200fc535067415aa048081b9028200e40188010ab913f41e1810d10a11e7e3d000a50d162122066884a0867031c3cc42080187213204704cc02e9004c21cc84188dd17082df47ab0f631f2c3ee45bf81921a4c00800239093211e4224775107d⟩,
⟨284,0x33760e0,6,0x84c90941e82424477b9086⟩,
⟨581,0xdebec8b2ee0980480184032005,36,0x13083f584c109921d00052869509371a2c34985bf819a015200fc0100192008e3d8c5c20b7d09c43cc4849908f21124208840886710e6047046e909121284264775107d⟩,
⟨635,0x1b22cbb84601f20f1074030017409802c0080032005,20,0x1d002b0c69387860a98100c076818e1e62424c84790890e6a1c308489094213242088408eea⟩,
⟨689,0xd916c872ee1fa0fc04641f20f407883a01b20c005c019c0c205802b0080010005,32,0xcf21e582500c791e5409ac1140dec1db605a0424082710ce21cc08e08dd0e1842447c98f600f0c3a00849908f211242088409094213241f46308eea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨47,0x6f5b645b21cff65dc2320f106c83001600a90308080032005,50,0x1785b00fa435d07540cce1cc220dc41d02b120cc41a480390052004336455d8f1311e623dc110023a0f0c3a0006a041010ce21cc08e08dd1e40428484b9093211e422439a870c2122425084c908221023d806938f40214a09c4775107d⟩,
⟨47,0x37adba9d916c872ee11907883001740a90308080032005,51,0xfa4117097d12ea35007950f29130241986f9900515763c4c479890b11ee088011d0786158600bc68c8d271e62422c35206ae0238237479010a1212e424c84790891e80429439a870c2122425084c908221023e4c7b00fb51ebe41f47750271⟩,
⟨47,0xd9165dc1300900380184032005,38,0x4c0822207c80910308802f1f103d8413d8f200e1824f40ae9083170a2df484d84e20d5c1040439811c11ba424484a10991e802e108509097214a0914849908f21124208840907d⟩,
⟨558,0x1b7cd3767442500a804801c4032005,6,0x7e86300a982e104a3107d⟩,
⟨635,0x1a6ecbb85000e206102080c0040019,5,0x3e40e4c4208840907d⟩,
⟨689,0x1baad4e65dc2900f006401840b0019,11,0x8c011d078610e6047046e908921044204138907d⟩,
⟨707,0x3755b22cbb84641200710308080032005,31,0xf90393061d0e1834a874002b1045c3e207c98f7c1ec23d80208087302382374848909421323d005c210972126423c84490822102251883e8eea⟩,
⟨760,0x1bd6dd4ec8b2ee1f80bf047023010107c83d01d00d806b82a40e2061010006402800c,31,0x9dc431841f0d0c0d64480897d0ce83b7c79e0dd11a801040439811c11ba424c8479089214a0fec3860d2a2122425084c908221021070630907d⟩,
⟨766,0x1bd6d6388601ea06102c0154088014,5,0x83e06e4211c4af083a⟩,
⟨760,0x1bd6d9165dc23010107a035c1920a904801c40c2056010006402800c,45,0x8461ce413005768b1b206c409c83302f8170a25186a70f31048607ec20808730238237456a87351f9a3e107b50f851f6e3e2013d861d0e1834a87401093211e42247a010a517084208840909121284264775107d⟩,
⟨507,0x6f5b64597706482400e206102a8080032005,53,0x8460972396840d80fe16322c6c6f60df505f00bf87db8f891f1009ec56a806800b8090c393061d0e6a07ec3860d2a1d00035041d0ec9108a35387988d270a9803b4161841010e6047046e9093211e422484110812122425084c8f40214a2e10775107d⟩,
⟨47,0x6c8b2ee0980480184032005,57,0x10681b9819841ba0aa51db625141d006970ce807146950d1603c400d40b402510f24100c11d02b10f0c07ec6a7054c01da0b0c764883a108a061c4a3002f1e804294122909121283cc42081099170a2e105be84e201a821cc08e08dd2126423c8449082210241f41388eea⟩,
⟨47,0x32ee0980480184032005,13,0x93c16fe00fc02390a5213c00bc841108109c4047046e907d⟩,
⟨63,0x3f20f9074030416e0b0054829812c036,5,0x660198c40488321068⟩,
⟨507,0x6c8c4620f207402e016e0b0054825810e036,7,0x3c0c6ee0abb0cc2401c7a08aa5⟩,
⟨381,0x6c8f4da1d807b83641900b704c01c40c20580100064022005,35,0x1f044a787fb0f5802243ff817d0f0c12ec422909411a8308076c097e1db6377806a0f41049c0d30434042e1f72237433c81c11ec6429484f023704e23ba883e841c⟩,
⟨146,0x6c8f3a20980480184032005,72,0x3aa18a816306bb0f84253c04908200f0c3d6084a07e1034a0e781f504b907d012e846989761b9805f473f903c03f600fc3828aa50ce815405be8007133042000c907421c20165c1f58f560698023c2170fb91a5424f05bf86950d2e024033c81c10740078843080201e82011c06a0f63214a427811b82ea005e138808e08dd20fa10707750271⟩,
⟨381,0x67402c011c03e81840b0050010005c022005,7,0xe4422484ba013e237420e107d⟩,
⟨581,0xce804402000f907403041780b7054824010e07103080d804001e,11,0x18e432282571942118423484490e844208138907d⟩,
⟨581,0x6c8f3a010007a03a01820b7054824010e0610100064028011,32,0x1a4025f80fd88d40c7212ec0ea81e50572091438288dd1eac3ee43a10e1003820d3049e0b7f074007884308f411ec6429411b8356213c1070138907d⟩,
⟨593,0xd37690016c07101d00d8062011,4,0xb3c0c9c192907d⟩,
⟨146,0x36460980480184032005,45,0x44900ee0ae40e9808404a209147278f3a12ec05f483f06af0124023c1a601e2038210b849e08611a542dfc0100192008e3ee47b78f631eac42947a0909e09c4047046e80d41330420011b82ea005e41f420e0271⟩,
⟨581,0xce804601f20d905b02601200710308160032005,35,0xae40d300841eb207140a90786031c3a00849908f04a219e000388740d5e41f88489094213202481a601c103c4035011b82ea005e138808e08dd083809c483e8eea⟩,
⟨599,0x33a197608802400a0030010005c010005,8,0x89201dc15c81d301080ba883e841c⟩,
⟨635,0x19d008803e41e00d904c02400e206102c006402e005,33,0x2281f202388134026600ac0c9c192825702d01e180c409571d00424c84783eb09c4047046e823721284264357886710e802481a602ea005e09c483e8eea⟩,
⟨581,0xce804601f20c105482601200710308160032005,40,0xccc40484be896f11a812ec0be81a51f6c3da87ab8f531ea23d407ab027b0e0a2a9412283a003c407045c284e20238237400380d41330420011b874216fe34a81a602ea005e1070138907d⟩,
⟨581,0x67401f20c105482601200710308160032005,27,0x8c03c30e802126423c1f58f531f2642947b00f63048a138808e08dd046e0ba801790942132024843a0b7f1a543ba883e8271⟩,
⟨480,0xd916c874da14808c04001f20f407803a01900c105e02c015209804381c00c205a0248044010005,24,0x1aba33606790aa6198c240c8318d5103c037b07358edb02d024e00cd01881e62424c84788671c2034a883e8eea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨585,0xce803e41900c1054826012006102c0124032005,65,0xb4a166a11446758d7219b011486ee0d5908d237303ea0d82194000fc124864515641c14552908a0cf0386c0f00e4f1e7418e44bb025702fa02241a10b8416fa26608400092210421d03a10e1006ac3d587b78f961f72064812701c1074007887b190a5125409145bf80d4046e0ba801784e20238237483e8271⟩,
⟨223,0x67401f20c806082a41300900308160032005,58,0x6900f131c3223cc1a78189097441b44bb06611b983b6c01f80df127006680c40705154a424c33c05510f101e181248b8416fa266084010942132219c43a00920e84165c6950fb9032419e40e083a003c43d8c852892a048a2dfc06a023705d400bc271011c11ba3ba883e8271⟩,
⟨223,0x33a00f906082a41300900308160032005,31,0x1c1468906780aa2386c84790931cf639f074000df03823d8c852892a048a34a82cb8b7d09c4047046e823705d400bc049074216fe3ba883e8271⟩,
⟨581,0x67402300f907802a01300900308160032005,67,0x3ab43eb8eb112fa303846a098115aa3a00748897509761e180698dd41da005f40d281c5031c062060f0f311f6c3da87ab90931ea63d447a8108f04ae0e8033c83fc0d2e063c0f101c101822e14271011c11ba001c06a0998210008dc433887406980ba80178630127642940100b842122425084c809220fa3ba820e0271⟩,
⟨223,0x19d007c83041300900308160032005,31,0xad4134844900f001dc0e980841ea63d801228630069824ec852802001be2e10271011c11ba08dc175002f2122425084c80920d5e2dfc138907d⟩,
⟨8,0xce803e41820980480184032005,69,0x10121be21998728097d0d9019e00d283a00356079028e000803c204a44a9094f129c24287af8f7b103e3d5c7e68f751ea43d401fb83e007d618dc2a7093b0f10423c852909300401060430086108181034203886201be38408418b851708138808e08dd000e035011b82ea005e424484a1099012421d03578b7f1dd4107083e8271⟩,
⟨8,0x67401820980480184032005,51,0x3434479878621421f4802b021a1e7e010419383250c72424c4bb0257211e34980be81e2049c06341f5802003243ee47cb0f6f1ec63d581a610a5126e3d000040b7f0e842e10271011c11ba035011b82ea005e425084c809210e81abc138907d⟩,
⟨223,0xce804601300900388184032005,63,0x3f86910dd113bc211c56a8e8013f405f43e907861f6c034c7b50677038a3d4c7a8870d1a9c095c34b871d048a07880e080c109c4047046e80d41330420011b90821e8042940238b841e6221801a603392122425084c82ea005e20e876488450310251843388742126423c60f800801243ba8138907d⟩,
⟨223,0x67401300900388184032005,27,0xad4133044900f001dc0e980841ea63d807ae80df06720d30271011c11ba08dc175002f2122425084c80920d5e0020138907d⟩,
⟨381,0x6d3b6439fccd108142200f106682e015208702800e806202c0100044010005,15,0x321c2288b3400ee0a9480181ca155e35c466c02bf0b62099831c8271⟩,
⟨139,0x6d3b5e9ac8d4de7402320f90788300120087030816009202000a0044010005,37,0xd0c1d503b50479883702d205a03aa801200f016c80be908a1a4e1f4838683330c72022c0ac01521ea63e4c7af8f601ebc3d745be90912128420835790931e402e101a1107d⟩,
⟨8,0x33a00980480184032005,64,0x12fa260046b812112ea09ac83406611ba82a9433b85320e1a05a01d003fd0d321a5c38e819a015207880e081480182022c1a10f200eda24f406f90a1212e21807a01093214a423c0238c1f0010219c43a1082170a2df484d8b8409c4047046e80d41330420011b82ea005e424484a1099012441f41388eea⟩,
⟨71,0x8c03001300900380184032005,13,0x34012540420852870c008e0ba80179091212842640490008⟩,
⟨71,0x4601300900380184032005,38,0xa5019a0152219c25b83420f0c3a0068b0d2a10c200800c90fb9214a24dc49d8b7f008e2e105be84e2023823741750998210000bc848909421320248849908f2112002083e8eea⟩,
⟨71,0x1300900380184032005,53,0x71806c605a021584320d4e08a047b802a096e08841fd81270684101c386076d02ba428449510971f6a3e207a98f931ec842947af8f611ec03d787ae8f63008e2e10271011c11ba035011b82ea005e424484a10990124424c847908900101070138907d⟩,
⟨42,0x69bb3a397608c83001200710308080032005,22,0x1503d608541c981fd83390e18237411b834c05d43d907ae8f531ec03e207b08fb51ebe1070138907d⟩,
⟨42,0x36459d1cbb04641200710308080032005,33,0x78600a83a002170d2a10c200a811710971e803ed47be10a51ebe3d807b188dd170808dc84890942132255c849908f211225181a602ea1dd41070138907d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨65,0x35c1920b004c02400c205802a8100032005,69,0xcf11006343475687fb12ec1f0876d83750870277804103310fa407280ea80411eac42941638f4003622b088011068139a33b04fd0ad51a702e105be80071e62424c84790890698093834c80900cf20e800f100d4154a19d00e0823705d42660840054c01da00a8023802f09c4047046e80082122425084c809220fa10707750271⟩,
⟨139,0xdeb83041300900308168032005,40,0x29406484cc10800a9808ac0b4034c128c2e1011b82ea1e621e18020855001da42445be819a10ce02a40150047005e138808e08dd0820424c84787422112002084a1099012441f47750271⟩,
⟨65,0x3041300900308168032005,55,0x37301ba003f04603538852808b1ba808ac0b4078600822a941d006740d2e15402a601e203820240076819a015210404338b8517082df406a0998210008dc848909421323cc4849908f211225181a602ea0054011c0040092005e138808e08dd0e8409c483e8eea⟩,
⟨139,0x4600e206102d81600ac02000c8050010006,12,0x1eae06987d981e2038210b846e842904e21070630907d⟩,
⟨223,0x6ea81820980480184032005,72,0x1d9239645310e521b86418c7390ad40f8225c04be8df50fa41fe03fd88d411a6260401d02f907ac0e807aa0fb703c23df41fb83e0045c153001008611c20425c7a00b85170826608400f310698110421a06272122218842f008b00820638849908f0054011c11b82ea005e035000384e22112002084a10990124047046e8eea083841f41388c61⟩,
⟨32,0x1820980480184032005,46,0x73907d20fde1fe068b08611a4c00e817c80201eac429406f885e10c4022c313843400822e105be800701a82660840023705d4424484a1099031c00a8023802f09c4047046e80922126423c844800820fa10706308271⟩,
⟨8,0x980480184032005,41,0xf57034c3ecc24383d608520608208040c03c200d839303fb06721c30010018e00540d304a300472126423c84480082122425084c8092046e0ba801780d409c4047046e800708383184138907d⟩,
⟨32,0x1a6e06002601200710308170010005,31,0x2641d18695085012f41d9049a1f6c3e207b50f531ea83d4400f872606981388196070c21040f481d982ea07a20020841811c11ba1070630907d⟩,
⟨42,0x1b22060026012006102c8154010005,31,0x202800f80311eac429449d80200e980cfc41d87a317080f04849908f21120cb0386108207a4424484a109907660ba81e880082106047046e907d⟩,
⟨47,0x1bab13f03c81d00d806b833c18c0870408184098041,14,0x5350c0e1b863ac477087c412fc1c9c39409810e863b40775107d⟩,
⟨47,0x364411806002601200700308144010005,49,0xd2211e61dcc0b6830d098e00c40178f8a214a0934740093412762b503c303400ff01fec1a383420692206c5c204e205d4266084003d121063cc43a1870c077c424484a10990152424c847908921040f481e0800802382374775107d⟩,
⟨47,0x1b2208c03001300900380184010005,32,0x45005a0110876d12543e488528f521eac007c017832c0e18424484a109907660ba81e89083005402a4849908f211242081e903c10010047046e907d⟩,
⟨32,0xd9104601800980480184010005,30,0x1d1845b01480080393034c005e00a8196070c2122425084c83b305d40f4484180a92126423c844908207a40f04004011c11ba1070630907d⟩,
⟨42,0x69b818009803881840b00550100060022005,20,0x1f703db825c809908b6115c1d180a406580ecc08e08dd06981c98386108207a41070630907d⟩,
⟨47,0x1a6e06c035c18c0c00548260110071030815404001e00c0044018005,39,0x304c0da8885154a375016384b3061a02147da0f881ea63da87b68f6c14d009d422b84670746001c4cc108007a2420c08e08dd0e86035c1a607260e1842081e9083b00541070630907d⟩,
⟨65,0xd376744180080038817c0a0030010007c022005,8,0x1f103d5024d008508500af0386041c⟩,
⟨47,0xd3703601ae0c606002a413008803881840aa02000c0044018005,21,0x2bb093402147c48f531f703ed82598041005e1c981a6032c0e1842081e903b30238237420e107d⟩,
⟨65,0x3757b22d6383c01d00d706482a412008804382040c2041,27,0x298c5348b83161040d872c0ce201fc41988318ee116322c6c4b8097e1be637d43938728130223746938e800e862b54775107d⟩,
⟨32,0x6c882300c004c02400c2005,57,0x9da0422401480910100cca2a946ea0a6a0da60c3424d048700823e28852893b005e2b5474007800f0c0d00122023d00b8090c01000a9077c2e1027103c1133042007989093211e42243a1832c0e1842081e91091212842641d982ea07a20020841811c11ba3ba8138907d⟩,
⟨65,0xd3704401300900308124060005,13,0x1f068408f484103d205d40f44004108302382374138907d⟩,
⟨47,0x36440c906002a413008803881840aa02000c0044018005,23,0xbc56a83d0108a266084003d12106047046e8e800e861c3084890942132424c847908921040f4883e8eea⟩,
⟨32,0x36440c004c02400c2005,42,0xc4002f00b8090c2a6001f01760d3049507860680010485090971ea63df08528f601ec60080196070c21224250433909909c40f041d982ea07a2420c08e08dd2126423c844908207a4002083e8eea⟩,
⟨47,0x6dff5e9ac7,3,0x25287980956⟩,
⟨71,0x1b2307a03c81c80c905c02dc14c096047022010e006,7,0x6d46f20ad61bb83c0c7a08eea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨71,0x34dc0c906002601200710308150012005,68,0x10b0192c4160dbd1e5c011c690891d0180299c04e0f3a0b44119c1d189760d2a2a9436982c0057609cc16383b2061a126824380850e4c0d30271000710d00f044cc10802126423c7b78f8a0486019002e0d270f0009107a0908900820cb0386108207a40ecc17503d10010420c08e08dd1eac429484f002020fa10706308eea⟩,
⟨139,0x6c8f4dd9d107883a01920c0054824011008703080c0040011,26,0x369864b061a126825089811b7a3cb86f18ab6200e400c8010e7b1cf827341aa8d1916fa3e28852909e0e18349c7a08eea⟩,
⟨42,0xd3703241800980480184012005,45,0x27510760e8c34a802a05760ec824d0047010a1c981a6093c01161e00122005c00c0090c2711089133042007a08f6f1f140104196070c21040f481d982ea07a20020841811c11ba3d58852909e00401070630907d⟩,
⟨71,0x1b23d3767441e20c906002a412008703080c0040011,4,0x11627e87440f41⟩,
⟨42,0x69b81920c004c02400c2005,47,0x19c244824708e619e41d187c4006e1c9c394056e024813082a602f7008e24f01a607fb003e00e80ee002a09c426608400f561efe3e28852909e00400cb0386108207a40ecc17503d10010420c08e08dd04e21070630907d⟩,
⟨71,0x69b81800a804c02400c2005,35,0x1f103fd86790e4e1ca00ee00b709041308122054c05ee13884ac90940f0c00a8844804106581c3084103d207660ba81e880082106047046e8f56214a4278010107d⟩,
⟨139,0xdd589f81f20f207883a019e0cd06002c01520870408184098041,8,0x1b862b043e20d9c0e4e1ca04c0907d⟩,
⟨49,0x69b81800980480184010005,49,0x1c90576020824d00310116346449e034c0fa61fe43fd801f007407705be84e2133042007c50f330746027884a078600541e000238f4121120104196070c21040f481d982ea07a20020841811c11ba3d58852909e0040107083e8c61⟩,
⟨139,0x3647a6ed2067441d00c005482000c2030010007c022005,21,0xf2a1a1224f01a6081b12fc1710042047708e00aec186849a21103d047ab0f8a214a4278386041c⟩,
⟨42,0x34dc0c004c02400c2005,55,0x401c6a889d31e743b8468c897612fc24f039387280e4c2604045824300621e00693804707463b6004f0f3321281e18015004106581c303520b7d09c40ecc43403c105d4422484103d2133042001e880082106047046e8f411eac429484f00200838318483e8eea⟩,
⟨49,0x6002a41300900408184082005,47,0x8a03920d1702d00d0811e906520c61e1c42e826b1dc234bc4bb097e12781c9c394072613022df417503d121063e58852909e10643b6084a109110d00f04004011c11ba349c7a089471e6c42480100955005409c483e8eea⟩,
⟨71,0xd91e9bc1740a904381840a2011,12,0x158c34a449e078a0f0e0d301a1081b1e8242508488eea⟩,
⟨49,0x3001520980480184082005,55,0x33186a88cd91e2623d0795002b1dc224f019203260c7225f8042808408f80af025980310746027827103b31e823d587dc90a5213c42884190ed82128424443403c1128e3cd88490955008e00a8010099821000ba81e880082106047046e8b7d0838318483e8eea⟩,
⟨139,0xd91e9bf3fd9d111883c41740b00548050022005,10,0x460787198c34a47a090a2128e3cd88490955⟩,
⟨140,0x6c8f4df9fece883501520a50438050022005,8,0x19a023066c90a2128e3cd88490955⟩,
⟨146,0x34df9d107c83c81e20e805d02a410e048,5,0xac30f141e1c6938eea⟩,
⟨139,0x1b23d7b69bf4819d107882e81520870308154022005,21,0xf2912ec05d40ba079d012441a00458d1c214a427884a109101ae349c7a089471e6c42484aa908b⟩,
⟨146,0x69bc1e009804801840b4049,7,0x8c811e908302382374138907d⟩,
⟨187,0x1a6fcff67472ec11007a03c81d00e506c032418c0b805482400c20500180080010005,17,0xd6b1a1e16c069209de00f01f4c0e8003a05d44244851109213f426608400eea⟩,
⟨223,0x34dfa4011884401f20e807283241740a905202600e20610180060022005,35,0x2fcc2308be3074635a40518d570a4c2a906dd0b081a44343c803908207a4428884908451064425084883c10b2e349c4fd099821000f44841811c11ba1070630907d⟩,
⟨49,0x1800a904c02400c2005,75,0x17685af05a0058c053418507dd1dc23b744c08e920fa62bb46f20df113bc40e0816102901be01a005d8f131e1a27e856a80cd0f141e1c04902c701080cc049e008b0118422c1dc8031008e251c6938b7d09c40ecc84103d205d4266084003d121063d047ab0f9f214a42784aa8f362124008076c0868108a035c4191094212200a81e0800802382374775107d⟩,
⟨71,0x34df9d1094044018007103080e80600290100044010005,11,0x168015f00780424074004203210b080d3084a1091⟩,
⟨139,0xd91e9bc1ec0f106b833417008702a812008a005,16,0x1bfa3c4c83388f4205005b43a790a221241e287a082c40f0e42508488eea⟩,
⟨139,0x6c8f4df9fece883c419a0c005d026010e05a02401000740300148044010005,30,0x6678cdb1e2635c447a05b0003401e0008008b1b8c02d4852909e2144424806b88320f143d0416201240b363b6084a109110d039d03c38eea⟩,
⟨71,0x67f81800980480184090005,49,0xe31dc623fc794890211da123c05b056e011624f002387d30b3602a8033054b16fa13887ab0f7f214a427876c086807820b5c018908207a4266084002ea07a2420c1d98008023823743c50f4100400b103c39094212200a883e8eea⟩,
⟨139,0xdd5e9bc1f20f106c032418009803081040600290100060022005,23,0x38c77188ff1e522408476848f016c15b82cd90831efe429476c08680782047046e82c421284244775107d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨187,0xd91e9bc1e20e406c03241800a804c018408202000c0044010005,41,0x499130211c0771801e01c605b476f88f41e0a3e2885290a221243b6043400d710640f0416203a3013c022c16b908207a4266084003d12106425084883b3023823747a0909e20fa318420e0eea⟩,
⟨187,0x7883001300900308120010005,52,0xb7011c82918df519b6337c6678adb1d503c4c05d8e740fa600e884606a51eac429416203a3013c022c34e908b008e2df43c5078705ae00c484103d21330420084a1091076600a87a0909e00400ba81e890830010138808e08dd1dd441f4630841c⟩,
⟨223,0x6eaf4de10107c83c418006102080c004001f,4,0xd2a123c2390f29⟩,
⟨227,0x36a1b23d4ee90b3a20e506c0324150072030810407a030014007c022005,20,0xfa6333c1a3881b0144336c47905200a461af42dc108c1eac429484f02c4212823fc7898f41⟩,
⟨289,0x10007c83c41d00e506c0334192087,6,0x66f8ccf159e3aa073a0f13⟩,
⟨227,0x36a1b23d4ee90b3a210007883941b00c906002a010e0720308104060028010007c022005,21,0x6790cf41ca824484990ff60aec0508084068e1f4c09080e31e823d587c510a5213c0b1084a041c⟩,
⟨139,0x3c41800980480184090005,50,0x7718edf01fc3c1407180df048602ec04584e20d4a42784aa90a221240b5c018908207a41e287a0802005882b543c3899821003b6043403c10746027834e908b008e2df41d982ea07a2420c84a10910054047046e800818c2107083e8eea⟩,
⟨71,0x1800980480184090005,38,0x15d8499010a1c981a6093c01160e8c04f069d2116011c5be84e21eac3e28852909e00400b5c018908207a4266084002ea07a2420c84a109100540ecc004011c11ba1070630907d⟩,
⟨32,0xc004c02400c2005,38,0x1d180a200ee007813f0168068402f411e004705ae00c406b8832212842440150f56214a427801004e207820ecc84103d205d4266084003d10010420c08e08dd08383184138907d⟩,
⟨42,0x3647ac9060821c0c205a0220074022005,11,0xdcc35f886108be02744190aae1e82429484f00d5⟩,
⟨42,0x6c8c13009003080c003c005,51,0x406c8028ca0139a34e02a802440f0c424484a002a1c9e0198034024312ec074c13f009f04f201dc06a846707462df427103c1211242081e90998210038407a0834c12782dfc01002ea07a20020841811c11ba3d587b790a5213c41f420e0c61⟩,
⟨49,0x6c8f5380980480184060005,45,0xde31302401c8019002097627343c008610f0c090c68b02440082007c8488b7d211242081e90998210038407a08fb9057800a80420f56214a42781a6093c16fe008027102ea07a20020841811c11ba3ba883e841c⟩,
⟨42,0x36460980480184060005,55,0x345468510651b8637b03eb8f3a0fc425f84bb04b821442350469898110c2251c4a5042d1db02ab84ac8f33212800c43fd82bc014200a80420b7d09c421a01e08998210038407a0834c12782dfc01002ea07a20020841811c11ba3d587dc90a5213c41f420e0eea⟩,
⟨42,0x1b2304c02400c2005,22,0x3c500921a540cc4197002a12783d041e083b321040f4817503d10010420c08e08dd16fe0080775107d⟩,
⟨49,0x1b22d90e9b42300f907803041600a904c021c0e006102d0044010005,20,0x3c0393c79d0e2f12ec05cc7cb10a5125c24ec0c387861d0034a8849908f21284264775107d⟩,
⟨49,0x1f20a904c02400c2005,39,0x1040e28331006201501a1023d0f0c3a00695086117080f041d982ea133042001e89083023823745bf89572126423c8448d160040424484a1099005442081e9000816fa09c4775107d⟩,
⟨71,0xda76b1c1fa0f806b83241780b805802a412c090047022010e006,24,0x16882cf85ee8b351aea343466c8f1419f03c106db81b1133e26785be8d3915aa40088020fd920062ae45c20c61⟩,
⟨84,0x1b22cd183e01ae0c905e02e01600a9048022010e06102c01540a0044010005001e006,33,0x4b80578211823389de14d03060023897606ea047046e90991e62424c847908910743ee48528f40058e34e456a90071572428479f108217081070775107d⟩,
⟨49,0xa904c02400c2005,71,0x119c53400a3008e16884bb014d051a1f484ef083b10c40150803827415722b5469c806800b8090c3c302c7003e01040420f9f1eac4284198834c214a3cf849b8f40006234586930b8416fa138800383b305d4266084003d121063cc441d00d72122425084c83d0108a061c849908f211242081e90b7f00400f0408e08dd00540020775107d⟩,
⟨71,0x3645b21ce883e01e006101d00a4040011,12,0x60a0d30852858f126e3d00849908f2112424484a1099⟩,
⟨84,0x6f5f3740fd07c83d81e40d806b83501a00cf066832418209804801c009802400c0050010005,43,0x32303e503cc1ae40a9474a0ca61aae00406070d870eaa27d44fe102d126439484f0106620c82b3c6fa8de41c88393c79d0b7d1c202b544cc108007a2420c1269093211e422484103d216fe2e1083e8eea⟩,
⟨139,0x6eac4fc26607c83d81e40e806c035c1a80cf063030412c07d0308144098011,7,0x3ac44bf0c0e069a1f44775107d⟩,
⟨146,0x37afb4ed90e9bb3a203a01b80a4022005,5,0x8ef01640c7c18d8f7f⟩,
⟨65,0x1bab04c02400c2005,60,0x14d4022c33a0679012425d802a024d12682b5474007fb069c0d3040d87860fa4077000f804100583d58852899821003cc406b824402480c6c2cd83d0108a061c849908f21120f04023854c0062424484a109900542dfc01002ea07a2420c84103d207660020271011c11ba2e10775107d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨8,0x4c02400c2005,68,0xccc40484be8dd711a826042ff0a6a0356147010c021404243f087bd8f751d223a007aa0f521ea01e1800f830501c20d3085085861254425c0208047063609102a6003107a042444229094030e255c798909900542dfc0101093211e266084482ea210042081e883b307a40f04004000721062e145c204e202382374775107d⟩,
⟨31,0x3755a6ed36e5dc1820900308080032011,31,0x153069503f71d0007d83c30f5f038a3d4817d10940698104084c892a1e8042785c21093211e1ab8439811c11ba08dc841108116fe3ba883e8271⟩,
⟨32,0x1a6e04c02400c2028,39,0x3a004c20d2a13043cc449b810a1278009869305500a982e105be8fd61324424c8478b7f1eac429400f870c0e6a420884083d105d2420c84009980008001800404e202382374775107d⟩,
⟨6,0xd370260120061,37,0x93c069810400ec01f606360fdc0100f631eac429400f8b7f0e18138839a9093211e00183570873046e0ba41e890830238237484110812100266000200080838318483e8271⟩,
⟨31,0x4c02400e0061,55,0x3a0417e09841ba82c3833a8d180d3a08d45bf892512782df44cb873520ce40184cb0fd613241ab88441082210225547998ed810d03d047dc867903823d8c852909e21321388208909421220018439823705d20f44840099800080020841811c11ba3ba883e8271⟩,
⟨6,0x260120061,37,0x2606600cb80ea834c003e06ec0f10f631eac42941bb909e1064104484c909421220018841023710e61ab81e8908105d242004cc000000080020271108302382374138907d⟩,
⟨8,0x6c8c1820a904882180e206102c0080032008,36,0x1024057863c81e21ca0393c1bc86fa03ec2e8070f106c210026504cb099802381d08708067903823d8c5d5808f1a543d042170fb9214a427846e907d18c23ba820e0271⟩,
⟨31,0x6c8c4cc22410e86401820ba058024411008003f81840b0020,22,0x3e887e10ff625d83ff8e4f097612e4373881b17282bc846e87421e823ee4852909e1fd83ba8630907d⟩,
⟨8,0x6c8f3a20c105482440e206102c0080032008,40,0xcc431bc638801f11a825f833403a0201a07888021002139e035055289d113e600100040d4d0e0a19d00478bab1a541d087080f41085c3ee446e867903823d8c852909e18c209c483e841c⟩,
⟨31,0xd91e7441820a80438160040019,10,0x848854c212803b455680041e823d8c852909e⟩,
⟨32,0x3647a6fcbb87f03f41f806082440e206102c0080032008,32,0x102431e40af0e5003c41b941bb8c75058820c83c3909404ac023c84887421e8210b87dc867903823d8c852909e1c3a047046e907d18c23ba8138841c⟩,
⟨8,0x36479d106082440e206102c0080032008,16,0x7ee07d82a6002020d841c88339080132c266000f80081ec6429484f107d⟩,
⟨31,0x6c8f4dd9d106c030415007102a00e8040019,21,0x9901c9e162048c83e1049e157c2a61093211e42244a30e101e823d8c7bf90a5213c3ba883e8271⟩,
⟨31,0x1b23ce883040e206102c80e8040019,15,0x4200439899808222ab884a1091003e21842060862023823747a0907d⟩,
⟨32,0x6c8f58fa6f06082200e206102d0120040019,24,0x7d020444bb10241c9e26044c9099010642ab81620d2a21281e1c047909111ba38407a08fb9214a4278775107d⟩,
⟨38,0x1a6ece8e6e81d00c10548244110086,9,0x6e2174038748031080132c26603a1107d⟩,
⟨42,0xd91ebdb4859d111603a01820b0054822010e06102c0110040019,25,0x82c06ea03c84bb06721c9e1c1437909d1139a40708031093211e42243a10e101e823d8c852909e01a80010630907d⟩,
⟨49,0x6f5f5edac7d2103cc1760a903081600880400100064018005,17,0x6bf06e609d422d844810580d6407903f90ce41c1408e08dd1ec63dbc06a107d⟩,
⟨49,0x1b23d36e9081820bb05802a411008703081680b0048022008003200c,26,0x1ad909412ec1e187278e7d0de440084e909d10062424c8478742214a427870808681a541e007a080d400083ba8630907d⟩,
⟨8,0x1b23ce883041220710308160040019,55,0x2f203e907f80fc20fa83ff897e12ec12ec7280e4f1302130040d86e715e040108010b94139a00c47f80fe4005401a002e0004004c1e002a1854c211c008011d0239048621a0004042e02382374849908f21121d087080f411f72429484f107d1dd43184138841c⟩,
⟨8,0xd91e7441820910388184040019,22,0x556082c133021a084004340d5c007c430840c081a002008e08dd2126423c8448f411dd41070630907d⟩,
⟨31,0xd91e7441820a804c01c40c2019,65,0xd212fc25d83320e501c9e403c4d709aa178c0ba03c3003010240e6428e03a010d001082af8bb701b205242c383f7047201b084884c81b7a3cbc7970f1a1e24255084a0aac155a0d5c849908f211225187080f411ec63dfc7cb10a5213c13b027204e6023823741f880d40008137800400061dd441f46308271⟩,
⟨32,0xd3767441f20f305d02c01520a0048821c090040,16,0x200828a43710bc60f001e1884489f31e5e42507998dc30e0a3184775107d⟩,
⟨32,0xd91ebdb4dd9d107982e81600a9050024410e0710308160080019,23,0xc03d600db047400801fc88120ce8370c3828f2f12a8424c84790891e823d8c7cb10a5213c0010138907d⟩,
⟨42,0x3757a6ece888843a019a0c804041f20f007003441900c105f82f01740a9050024410e036,18,0x3f607d11ce03ab45070b3415c02d006310cd81942357c33a0679175627cc7750c61⟩,
⟨49,0x1a9b13306f832016007f03e817e0ba058028012208804382000fe07d03081600a0037,12,0x10f61f4840307da0ffe1fec74b8aea141a1a4846e907d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨32,0x36479d106082e815209103881840b4019,66,0x6788d701afc39c05070a1416682b805a00c6219b036086508d5f154a370c018802a18f2206c4bf0976206e39f4579106920aa404c7f60ee81ca0393c4c086fb200c400c80104cf09d227484e889cf1a9a0080047886811ba423c84489460e8438407dc90a5213c13b01f88d2a1e822eac4f984de00103ba8630907d⟩,
⟨42,0x1a6ece885801d00ba05802a412206102d8160080021,15,0x206c21d89aa1302401026786e211ba13b04f984de08383ba8630907d⟩,
⟨49,0x36479d107483801820ba05802a4140098,14,0x61086fa1dc03b9c6a68d451a8834e03a10e101a543d04775107d⟩,
⟨8,0x6c8f3a20c104c01c40c2019,32,0x130208cc11d06e70f144010801002a139a00c401009f3175634a800f83f109bc139027600081f7238408528f41213c047046e80060e8441f41388eea⟩,
⟨31,0x1b22d3688742020f9078030415206102d0154042019,19,0x5c485281c802f208e83c30e7d1c9e34a87989093211e425084c83f1000813781388eea⟩,
⟨31,0x33a216007403041520980388184042019,52,0x100c1ffc42307f8145828fc3c3021a1f2c25f88528f40003e20e80c3802a212c25181f88004130238e037d89d209d813a4267874210362bc84e78f312126423c8449002139a2edc8489094213200204f980061a4c139008e08dd09bc3184775107d⟩,
⟨31,0x19d107403041520980388184042019,32,0xf0c39f469501791e8042947dc801f2004133c4e690960e843cc4849908f21122edc272011c11ba424484a10990010001069309f309bc0018775107d⟩,
⟨31,0xce883041520980388184042019,55,0x28182238dc3174c40643e18976088c28e446a08d3130210ec05481680fa408a40268fb91f2c3d8c3c9023a214a02bc6a70d381232007c69310960e843cc4849908f211213b01ed83d807e22edc272011c11ba424484a10990010001800204de20fa3ba820e0271⟩,
⟨32,0x1a6ece889982000fd07b03a41c00d706483041740b8053028012c091044021c03c01c,18,0x6038a0a17862f1c73b9018036426b822306fa02381d085db800700082b5483e8eea⟩,
⟨32,0x37af9d108003a41820980388184042019,64,0x41619d04760dc51c2000804bb059205d03a440cd0786108421100c3886702b80d7421a043208660e6428e055f0740010807d80d91f2c3dfc7b18357000c4258849908f2112251827604e407b60f60273011c11ba0fc406a023907ee04902a6001f2122425084c80080008137848c907d1dd410706308271⟩,
⟨42,0x6eab5399d10748304150058,7,0x1e18748879f212c424c8479089⟩,
⟨32,0xce883a41820980388184042019,45,0x4370a3424204bf08ec1ca2393c4bb08421088061c1ae84340abe260402100fb00403f487bf90a500542464849908f211225181f880d404720fdc092054c003e424484a10990010001026f041c20fa3ba86308271⟩,
⟨49,0x6eaf6459d108083f418209803880a4032005,37,0x4370a3424204760842030e0d7421a055f008403f44bf058f1e7c394472790962126423c84489462122425084c80d404720fdc0920f7f1fa442944c0841c20fa3ba86308271⟩,
⟨65,0x1bd7d9167472ec0ba058028013008703e81c40c205a02c00e0052014,35,0x2c707400bc2145804bc2af87d215aa0ba01ae816a0f0c21101ba81730334061c4338357000c25187989093211e42248489094213204900020f631dd4318420e107d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<64 then (if page<32 then (if page<16 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x98012c0250049008c011402200430084010001f003d007800ec01d0039007000dc01b01c0006a00d00198032006000b8016802c005200a001380250048008c0110021003c007400e001b0032006000b8016002a0050009801200220040007800e001a0030005800a0012001c0028004000600080008000 else 0x1260240047008d011802280448088010e0218042808401060208040808000fe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800cc0194032006300c40184030005f00bc017402e005b00b4016402c005700aa014c029005100a0013c027004d) else (if page<3 then 0x1b8036c06d00d901b0035c06b00d501a8034c06880d0019e033006580ca0192032006380c6018a031006180c20182030005f80be017a02f005d00b90170024805b80b6016a02d005980b1016002b805680ac015602a805400a7014c029405200a10140027c04f009d0138026c04d0099012e025804a8094 else 0x23c047408d811a0232046008b8116022a0450089811202220440087810e021808b810d010b021204200838106020a04100810101006203fc07e80fc01f603e807c80f801ee03d80a5020001ea03d007980f203ae048007880f001de03b807680ec01d603a807480e801ce039807280e401c4038006f00dd)) else (if page<6 then (if page<5 then 0x2c205800af815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c0296006802b002b029205200a38146028a05100a181420282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097012d025804ac09501290250049c09301250248048c091011f else 0x348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c88190031e06380c6018b031406240548188030e06180c28184030606040c0017f02fc05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b18162) else (if page<7 then 0x3d207a00f381e603ca07900f181e203c2077c0ef01dd03b8076c0ed01d903b007580ea81d403a607480e881d0039e07380e681cc039607280e481c7038c07140e201c3038407040df81be037a06f00dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a5 else 0x46408c4118022f045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d82190430085c10b021504280848108020f0418082c10502090410081c10302050408080c101020103fe07f80fe81fc03f407e40fc01f703ec07d40fa01f303e207c00f781ee03da07b00f581ea))) else (if page<12 then (if page<10 then (if page<9 then 0x4f809e813c027704ec09d4139827204e209c0137826e04da09b0135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095412a025304a40940127824e0498092c1250248048e0918122024303e409081208240047e08f811e823c047608e811c8238046c08d411a0233 else 0x57e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815802af055c0ab415602ab05540aa415402a7054c0a9415182a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d) else (if page<11 then 0x6100c1c183004706080c0c181030005fe0bf417e02fb05f40bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058a0b0816082c0 else 0x6a80d4c1a9035106a00d3c1a7034d06940d241a40347068c0d141a2034306840d0419f833e067a0cf019d0339066e0cd819a833406660b5c1990330065a0cb0195825106540ca4194032606480c8c1910320063e0c7818e831c06360c6818c8318062e0c5418a031306220c40187830e061a0c301858309)) else (if page<14 then (if page<13 then 0x72a0e501c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d00820db01b5836a06d20da01b3836606ca0d901b1836206c20d7c1af035d06b80d6c151035a06b20d601ab8355 else 0x7b80f681ec83d807ae0f581ea83d407a60f481e883cf079c0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b107600ebc1d703ad07580eac1d503a8074e0e981d283a407460e881d0039f073c0e741ce039b07340e641cc0396) else (if page<15 then 0x83c107420e041b0834002020c820d011e106020b8416082a1050209841208221040207840e05621034206040b081410242040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41f983f20040007c1f883ef07dc0fb41f503e907ce0f981f283e407c40f801ef03dd else 0x8c2118022f845e08ba117022d845a08b2116022b845608aa1150229845108a0113c226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a42140427084c1094212042308441084210041f)))) else (if page<24 then (if page<20 then (if page<18 then (if page<17 then 0x948128c25104a10940127c24f049c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e211c0237846e08da11b0235846a08d211a0233846608ca11902318462 else 0x9da13b027584ea09d0139c27304e509c8138c27004df09bc137426e04da09b2136026b84d609aa135026984d209a2134026704cd0998132c26504c9098e131826284c30982130025f84be097a12f025d84ba097212e025b04b5096812cc25904b1096012bc25704ad095812ac2550e5e0950129c25304a5) else (if page<19 then 0xa5e14b8067052d0a5814ac29505290a50149c29305250a48148c29101030a40147c28f051c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ea13d027984f209e213c027784ee else 0xae415c42b7856e0ada15b02b5856a0ad215a02b385660aca158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a085400a7e14f829e853c0a7614e829c85380a6e14d829a0533042614c82988530)) else (if page<22 then (if page<21 then 0xb6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be057b0af415e42bc05770aec15d42ba0573 else 0xbea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca1cd82f205e30bc417842ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e180670b8417042df85be0b7a16f02dd85ba0b7216e02db85b6) else (if page<23 then 0xc6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f6 else 0xcf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc200fc32f865e0cba040032e065b0cb4196432c06570cac195432a065203f61940327864e0c9a1930325864a0c90191c32306440c86190832086400c7e18f831e063b0c7418e431c0637))) else (if page<28 then (if page<26 then (if page<25 then 0xd721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a else 0xdf01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c04886e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba) else (if page<27 then 0xe741ce439c07370e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca0393820e0e4c1c9439187220e421c8038f871e0e3a1c6c38d0718021a1c5838a8714093a1c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f9 else 0xf001dfc057877e0efa1df03bd877a0ef21de03bb87760eea1dd006687730ee41dc03b7876e0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d583aa87540ea61d483a887500e9c1d343a6074b0e941d243a407470e8c1d1439f87440e8601203a1073c)) else (if page<30 then (if page<29 then 0xf801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c10781 else 0x100c20144020802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb61f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8a1f103e107c1) else (if page<31 then 0x109421244240847108c2114422084310842104420083f107c20f441e083b107420e441c0837106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c4050807 else 0x1118222c445088911102218442888411062208440888010fe21f843e887c10f621e843c887810ee21d843a887410e621c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b0054216842c885810ae215842a085310a42144428084f109c2134426084b))))) else (if page<48 then (if page<40 then (if page<36 then (if page<34 then (if page<33 then 0x11a2234046788ce119a233046588ca1190231c46288c41184230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d08991130225c44b08951128224c44908911120223c447088d else 0x122a2450489891212222440487890e121a2430485890a121224204838906120a24104818902120223fc47f08fd11f823ec47d08f911f023dc47a88f411e623c447808ef11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df11bc237446e08db000c236046b88d611aa235046988d2) else (if page<35 then 0x12aa25504a9895112a0253c4a7094d1298252c4a509491290251c4a30944128625084a08940127e24f849e893c127624e849c8938126e24d849a0933126424c41268930125e24b8496810a125824ac495015d125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916 else 0x1330265c4cb09951328264c4c90991132026384c6898c131626284c48988130e26184c28984130626080130981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025b84b6896c12d625a84b4896812ce25984b2096312c425844b0095f12bc25744ae095b12b425644ac0957)) else (if page<38 then (if page<37 then 0x13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd0999 else 0x1430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b810889ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c003f84ef89de13ba27704ed89da) else (if page<39 then 0x14b0295c52b0a5514a8294c5290a5114a013d85278a4e149a29305258a4a149229205230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a19 else 0x15302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a59))) else (if page<44 then (if page<42 then (if page<41 then 0x15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac7158c2b145620ac315842b0055f8abe157a2af055d8aba15722ae055b0ab415662ac85588ab005482abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a99 else 0x163e2c7858e8b1b16342c6458c0b17162a2c505898b1216222c405878b0e16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0adc) else (if page<43 then 0x16c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20 else 0x17442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fa2df05bd8b7a16f22de05bb8b7616e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b61)) else (if page<46 then (if page<45 then 0x17ce2f985f28be417c62f885f08be017be2f785ee8bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f005df8bbe177a2ef05dd8bb8176e2ed85da8bb417662ec85d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba3 else 0x1850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f48be8) else (if page<47 then 0x18d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c29 else 0x195e32b86568cac195632a86548ca8194e32986528ca41944328464f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c851906320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a)))) else (if page<56 then (if page<52 then (if page<50 then (if page<49 then 0x19ea33c86788cf019dc33b46758cea19d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032d865a8cb4196632c86588cb0 else 0x1a7a34f069d8d3a1a72026069c0d371a6c34d469a0d311a6034bc6970d2d1a5834ac6950d281a4e34986928d241a46348868f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d111a20343c6870d0c1a1634206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf6) else (if page<51 then 0x1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e else 0x1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f)) else (if page<54 then (if page<53 then 0x1c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc837886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcb1b9437246e40dc71b8c37146e20dc31b8437046e00dbf else 0x1c8439047200e3f1c7c38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d0e191c30385c70b0e141c2638487088e101c1e38387068e0c1c1609ac7050e091c10381c7030e051c08380c7010e01) else (if page<55 then 0x1d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e473c0e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5d1cb8396c72d0e581cae395872a8e541ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e43 else 0x1d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d240b107488e901d1e3a387468e8c1d163a287448e88))) else (if page<60 then (if page<58 then (if page<57 then 0x1e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef802383bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec7 else 0x1e923d1c7a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f08) else (if page<59 then 0x1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811efe3df87be8f7c1ef63de87bc8f781eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d307a58f4a else 0x1fa63f487e80fcf1f9c3f347e60fca1f923f207e38fc61f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d18fa21f423e807cf8f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d)) else (if page<62 then (if page<61 then 0x202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd4 else 0x20ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016) else (if page<63 then 0x212c00bc84a909421264248848908f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c1057 else 0x429485210a321444284850109f213c427484e109b2134426484c1097)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 15, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank80772]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4047) : wantedMask i=outRhs i := by
  by_cases hh32 : i<2048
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
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
  · by_cases hh48 : i<3072
    · by_cases hh40 : i<2560
      · by_cases hh36 : i<2304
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
            · have h := outPg2240 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases hh38 : i<2432
          · by_cases hh37 : i<2368
            · have h := outPg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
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
      · by_cases hh44 : i<2816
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
            · have h := outPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases hh46 : i<2944
          · by_cases hh45 : i<2880
            · have h := outPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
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
    · by_cases hh56 : i<3584
      · by_cases hh52 : i<3328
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
            · have h := outPg3520 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
      · by_cases hh60 : i<3840
        · by_cases hh58 : i<3712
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
            · have h := outPg3776 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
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
            · have h := outPg4032 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4262, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank80238) j)) : ∀ i<4047, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
