import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<34 then (if page<17 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then (0x1af141d07090f0602318a018061180e05025a33cf01871c0c300603378a09200b040301e1180608040201b4712d31fd2b041e730803063004080304150703378a0425100403019f28350309030c070101c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f03046e32e8102f100c06020801023c01031c01030c0408030134a6010601b433fb01b629120e150807090133d42018018704023c0102328c08670303202002021c0102180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039010e07032c5b32ff01e007070a070401a70a0e0208050435bb10010707050301d60a0e02080106070301e007090b04410602048732b8231d143c060201c0300f031e050236ef03211304091c0702318a0180411f181806025b32ff01b03008060a0106300a0301c02018071105022f32ff55018b100807320f090203c00824030435910803041805033782082913040336f21c25070c050336fb182403090309070237930b2d030337820c251804032d33cf01a20d2505053793010603c9010603c5201008040305070001dd0101018301015c01010e0223030101c02018070510060101892d01b3019d32d2171f0f0306082104040e00,472) else (0x31b80180020531a25d2337092f060231b8018037030401b532c91018040334e8070a0304018732ff01ee020807200702029059019d31e170030c21070f110b0234970807110f050201c11e020401ef1a0807120e060230fc019008292f08060333d97345010707060231a93001873a04042d33f901df12080624070101b7390f030201c03008072205012d33f901df120e050301c01f19030430fc019008580807032108014001020801020420020136da281904060e1f0701038c0c350c0310060236da2503350318060101b532f4084836590602028e019d31a90180181f58070233db01d71c0507050332ff55018b0e0a010630080201e0130c032d05022e2d33af01be0614270702019d31a93f2001991706025b33f93801c004042d35ae45030433fb01b60141040401c038020401b72819030435b235040807050301c039020401f107010610050201b55b01f731f0018821060401b718020501c00f1217040301c02f02045b33af01b707220f09070802048732ef0c38040337820c2c0414050101c0201807120501318a01800858180a060201c30c111f040301c02f100311050132880401830302400102041002015b31be03951309020108390f0a0133fe17020533d70180080707020f070333ac10107512050433d1700c0604040180700f030138060234e8071120040301892d01b3019d3397030e070302e8019e3291060476060a080401c0300807180c050700,532)) else (if page<3 then (0x1c038020501e0180703020c0601019d5a30e701c0160505019d31c101af12150a100f0909010a290609061b060201c020100f0306060130e6018040201014060201c020100f040301c020110e05050201c0201f030401c0300f03020408070031c204052801c305012d33af423e0193050102eb010702e7010702e3010702d720100804040a160a060a0503060101820a012f34fa0f31516b0601018701e132f6106c0c0b610801048931a6600c2f050235a90838510f5c06015b33af018041040202b35a380952050136da180409035006015b33af018003045b33d7583e04032e2d34af030534c2010633e7483806064f060136da15020436e303090318050236e6090310040336e31309030848060134aa0401830128050236da0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f0602018934a664370705060336da1c09030436e31804030c44060101e010080742050101e01008070341060110100202080802021c01030c010304044003012d32900a1e37213b070101f932b8372a32050102b2150901070a06060311060f09015131100136f2101904062d0601018733cd64180f2101021d2b0a0101805b150c030917070236da301d0328050133d7330b1a060e060232b80106332b0c0227050131b8018008382f24050700,521) else (0x200102041002016e32fb0c2009070c0701240c0f0312050301c020100c030d0600019e33c40201048732b8430c3d0501018060100c04045b32fb01804f0c1b0603090902018070020601e0100c03030638070101f93387201d040136da0c410309180601019f1c41030401c0201c0309080c070001ca31fc100801870501018001012020020110010330010210100201380809030001f81731fa181012250950090132ff018f020433fe100711040202bd32a558286707020f08022c5b32ff01e00e02080741090101e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060101f932b83729040231b80180370c1d30060101e1170106051b060201b5019d31e17e38030e0702019d31a9724e2e0a06032d33f9020632c701c03008040301c031070721050101c03807031e0501019d1730be5401981003150d320a0301c030020501c12f0205019f0e2c030503018027110807060301b937090605050201c0300f030401f0080703021c060133a767073108190601028f32a240041d171807015932f60830061201840b080201895b33c9041a60031c090f290b0301f730df01c02018050301c02117030332f004aa0d070907110701339e49018622040501c0201807040301b90739030401b70a38030401c020190605050201b2101707110e02030c080a00,511))) else (if page<6 then (if page<5 then (0x100838030101f8329118214d050332914f3709200501049d31c2200121018d0602049d31e201211d70060233c620205048050202e9019d32ec2b030e060231b7018f0203019d3397020432910186020431d8724d0908050232e9018801211d13560718090136d830020636f018110e01091507010102d031d908018f2711090f090130e36e01986a040a1068500903019d5a30e7019f21161a0708110a0031d7180a0e1901a0060131d92020019104015b01f731d7292017060232af010331f920080189040131e601025b31b90180030131ad4079030130c001af141d280502318a1c03110c03090418780a012eea01d6019619312806032f9f02c010311f0901770801329908137604012020306104012f8902c04056040231d940464b0401180a5e18040131c320200185040231f920018303033299087b020c050131d940020331f9200189030231db40026f040201c0201f050408060102bb01cb5a2eed02a83107222f03113004100e00018001011001020220020108180201201002020210020108080201201e020f04000180600d060c023f0701018060100e01053c0701018060100e010938070103a6300e0109180e0700018001010180010320023e030131b8018040202b05012d2fa502bb24110c0c7324090140010210010204200201318a6120105e0913070140100d0300,498) else (0x31ff010331bc23020231ae01c03f090810080702329c02040180040131cb407f030131f92010030233ad1019077905012f9602c31120180709016f090133d601030233e609181810126e08015a34a0232648050132a23d4303015b5932d6423e3e42070133812858030233cd10020332a008110751050202d331de1a2f091947070232a7383128040132a25d23030131cf102740040233c511081f310f1907011731fa28085f081107013288047c030232a27a0204180500018001010840020104a828020104c001020180101003014001020208020101c03e01050c018706033801031801030206021704004331c70180403806061c080101c0380601050c10160800084002012401013c0415030036da0106038c1c020534e04d01881309050436e30106039518040311050236e3130903080930070134d43704030336e33903140402039c3804060e100601028e34cc1c07162b060201c12e0907040201e0010e090106051408000180010102eb2fda02e80202523709084f0a0134b1612f070148060102ec018902032d3281019a1f271a101f080303ec0920030202ec0199020303e7021c1040050110043c03012c5b32ff01d7090e020f080203ec290203200838110400,455)) else (if page<7 then (0x2ef102d92018077d060133b201024332d9020231ff019d020233c21b02710402019d172ffa01c03f0908106022021c0c000180010133c6380202329118221558050133a757020333c6380203329029020432a910271048050132ed0851480402592f32df59040301b530f602af0819212747080132f62068100741060132f94d4508040201b43386018f030333e90186020332d4516e030334e801045b34e6020433cf0197020433a567070140050108023e030108043c03010180601f060b37060101f731d707020708310718310a03253811170402253811051205023481019a020308100202040c020233fe17020433e620183811060a0730090101b62f6e31de013908071830190b0203851920172117111001072f0b0101e0130507052b0601329118020333ae0612030333b80e6f200401021e020110010231b801b70c1d0f050232ff01c002033487380710040132ef4002020838080301019e31e028080f0191060201872d019e30a701b0110817110f5103350d0202be2f6e31d70910280807182018110d0301b502d230c0018f210f21100f092709030d280f02338f18019117040231f202bf11080f08300a5e090332f004b7020434a807092001990709070201c03305070401081801c00206050140040419040002d22eff0297091f1101900701202001890301328a01022d31df0180180400,505) else (0x36da0c09030436e30106039d0804032105022d3298029c040181131120080101b70a30070705060101c030080703022407000180010132b801037131b1086f040132b801034331df37030232c02f0202102802024003151803072607022540020102b13f0908701f21070058019e33b0030101b5019e31e00f01810502019e31e00f19680502019e328f614004012d01cb30f0671117081108071830090d020180601f03020406020180601f0603380601018701cb30c030018f21100f0901071f0902360f0133ac110f0849011e0c35090133e960220e04020180601f03020c060201895b33c608191f6907030180631c030605030180601f05040401807f0302040806020180601f03090530070135901b021c7f0908012f090130f001e01f0909022d070102019c32a84718050201e01f03021305025b02d0309701e01f090906290901318a018708022f2018070130e6018043041910200700018001011e024003013c010120010302103003012020020101fe01090522111f070140081803013e01021e02020134821901b01f0502020107100f09081f093810020189018730b50386125d19033509020180601f09090629011f090032b201021732850180030130c001cf111f050401691e09000180010133cd7c010b084f06011c044003013e0101040838030101e01f030608330601021d0200328601022d31db01801c0400,515)))) else (if page<12 then (if page<10 then (if page<9 then (0x33d70187020335b1092003022c01e301f831d708193f0830090f200c0101c11e020f0f0501020e02015b338c4811262b0d070131e130305f040233cd010333ae4f020333de1f400302019d32c1352a0402019d32e00204039b010432914f370908050103da31d8084810381719080233a70191020301b6338d18682905032d33f901df0304339f3801a7030435b129020401c01f120707050133d9018a2e0b040240040429040035b1102001a10401019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010233c0010433b40c02040180050132cf400203070920690401338418161a0f096007013488010434aa073119215f060133c6225e030131d840790302329118680302019e01052e70329f2051050201f832a9214718050130c702b30130070184060233b80e720e04016f32aa2003036f2fb402d7300509015906090132d2047c030233987a0204280500018001012020020140010202080201300e0202380103020836044404360703080602270400018040380601050c2608005001011801010e010108040321019b05023c04250300,417) else (0x1f730e1019f0838110f092e09022d01b3019d30e101f00f091801150a300c00018001010e024003010208380301100103022020030101fe01260208180602400808030101fe01051c2d050236e10e01211505020e010201fe011e0a2006022f0800339001024332d102024332cf01800301338a0878082e0500018001010c044003011001030408380301401002013c040201022d020032d001022d32a50180030101f00c0321200501019d32900401830e05013490010234b20103019d3397020303d2010303cb010332910180060c040271329b018008022c06000201032001023801f80708190101ae070102b708081120018f06010180010102203f6f040102bf060111062a0568080131d70712080f210f0821470a012e2d34b1030331d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e09050234d8010333fe010331d901870840040108023e030101f731b842023c3706022c01b5019d318857204030380901018a01b2306e31ef181910083807300c0133a767070a2705012d35b8020301e334de020334862020290400,433)) else (if page<11 then (0x4332c70202019d329b018003010801d502081706030908700a01019e2fa0040f018d0197180a170f0b0d630d0101c0380601051c0602019d309b01b706381b060301c03807110403019d309b01c03e06050401c03e020601f80601050c0503028011270a0707031060090131d02c13090107070c0c5b0a0101c00f101f040501c0380601052b060243308402801206090117060c270b0232c511100127072207024201b60711111f01111f090201c03f11050218060201b718260a21050331f202bf0a30010707130f090201c038072e02510601010d1e130505070a10090305040105020a060109560a020a01c035030601071019470a0b017130c701f5030c0c105c04360a004201010833020001804f200906010532080001800101021618380a56060133c4010333ae010431b718370302202030030233c6010418181f030233c6221540040110043c030133de1f162a04011020200301731702013291183737040235b208484e200931070031f3120e780401339c201008490f41070101f00f0302043806012d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d0109060301f00f0306040301f00f05030401ff03020418050235af7c0f090315060232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235ab027c020d091803080201f0030c031f05032d33b101f00f0919060334c90f091801021d0701308902ea7c010e28060231ff01f30c03061807070201f0010e09190619300800,559) else (0x19d5a31d60859050107111017072906022f9f02b13f09270502022028030333bd01042e338f0818510501221d030e100109084e090131df1020090813114c0801019d30a901c02e110918070201b40101f62ecf02df290711480901019d31d1182e0a07091801470a011f2009082a050240200b460401019d2fd502023801c00304211e020711263a0f0132a7102831040131d80712382105031f090f08030e1f0a27200a0132ff3f091007361b07010565021440050001803f020001fe010c0530050101e32d01cb2eea6c2c01d03538110d0210230e0101fe01050418050201ff05040810050201fe0105130920060101fe010504150a19070101ff09051012113e070001800101383d020001fc0309081020060101fc0309191f050101fc03111304193c0700339501014332bc020101800101202066030131d9401056040140010101fe010908330501329210271026050101fc03091821050120010101b532a22721070e06016a0214050401040101023b02002d3387018003013381067a0302019d309101c049071060070231e040203b0214063a0800018001013c01010439020059019e31d0070920070910080868380d0038080180030108047c0301401070030108103003012020501624050101fe01110d0a19060201fe0118090f1107070133c61708500237060004b1010133880180360300,505))) else (if page<14 then (if page<13 then (0x3e7021c03031010020220181f160a080601019f32b827210705012001031002060301200103100404030101805d0a090f0501490800018934a8080801a1050132f6200191030133d2010233a701022f33a5018003015a3384406104013394400202019e31d719380f0502338e410751040131d7212f100849060131dc01e107031e400601338704102b223f06016e31d70712380f082128090101019d31df48113719070102019c31f0371138060201b6019d31df41071831070201b530bd0387180a271848080001800101100102082002011801030806024704000180010104100201100c020208040445040044019c100f03061c100f090a0132d101805b0c0a120544080041010033ac0102338301022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03016426019a1f2009060301df20030204050301c03f0603087006013c0e02022f309b642601a910310769090101c03f03020405030c0c091b070218070201c03f030e040302a43f0205019d309101c0013e0906042f30ff01c044040501c03f05030501ff03020408050302b13f0a030426019a3f0703071007023001c00f09180f11010f090201fd3f0502110960070132f1401f5e040102a43f070a1759400700,463) else (0x28009483f040133a30467030202ec0189020331d501e0100f411706030386660910100501046810010e160a51080001f00f0302041806010180601f03020406020180601f0603085007000e0220030110010302081803011e0210030110100202020e024f040004b1010133cf01022d33cd0180030102af100f093503404e08001c01030c04018003010c0420030110010304081803011c041003015b34e60407090501200103040808030101e0031c030609024d08001802ec01ae030133fa010233d101022d33cf0180030132ad1802e50838050232ad1802e5103075060102c1100c020141060201e0100c03033e060202c408080807053c070201f1030c15080403050c30400b0132ad1803e8023005011803ec02021803866603022d30b502e61f09170a18180d2e4c0c0010010101f00e014b04000180010131d90801870302019d31d9503f040233fe010335b1010820040132ef310224112711070259019e31d707020f210f183108170c0133d413483f040233d4130186030334e801045b34e60204348e070110040101e301f6329019500f060133e9630c19030c06012f03d731b5313f050202ec0189020303e7020c030303ec0920030202ec01991008490500,454)) else (if page<15 then (0x181920106005000180010104041803012d01cb30c001bf041d100f090126025f0d000180010134cc1c045d040035af7c060e10050132ee080877110b025c080032f5010143329c020131d92020460401329c0241030131d940020331f920083e04012f8902e120100f09012c080120010131cf102716040101fe010908130501040101025b0200359d01012d359b0201349501800202319802e008180811171011065a0b000180010138185003015b01f732b8030302d030ff60030333a7010401862f01b331f2303708070134ec04020101b533a5670701590600028e01cb31e8281950060102019c31d701990858060034f201015a010101892e34831047050233d7100c3b4205015b349f104104011e02080301045702002d33f101800301028f33d2792604015a2d33cf6b040706015b34ea040356050001800101082002011010020118010233cb0c573804031c040803010601011c010204040201025502002d33f30180030134ef01025b33e64903035b349f103e0605012f33d4019d03025b34ed020333d710473f040331c202c419212d04025408000180510200,415) else (if page<16 then (0x82f020102021c030128010202bd3292102704021f0102020e0202040c1061040034c0010233e901025b33e70202338f010233cf18020234af010333d4130180030179010101e01f0302040870070159019e32870861050159019e328f11500501381849030132ed083803035832f61110170503019e31d7300819050232ed0830091848060101e01f03020438060201e01f0306040401e01f05030501ff03020408050301f101081801e00711070a07070331e901e00127040430070201e01f03060b2d06020196019a0e11090803070446019a1f090902131a40090131e901e02803065b31e701e01f040702b00e1109040430013f09010603040a07090404181b0a0231e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080159019e31e00f1809270702019d31d008510f050201e0031c0c05300603019e31d73009200739070102a80e11090404300937090101e007180c082d0f31080103110b033e03112c08011f0302043807030e28090133e71f020301885b33d728040407020f19073a060201b632b6019f0921050501f60207081907192108020711070c05071118080302b00f0907090f19101909025b33d6020602d131e0280f29050301a001901f090f19100f0a090201b430bf02bf2107410127080134b1130617210f0b26080118039a4d021d050135ab0d12090803111c241c0a0134f0010333e76d13600400,522) else (0x33fc0101018001012f33f1026104010873020001b633cf01860301358d0180020134b10940377205000180010131bc4a020135ad027b10040102020c71040034b301025b34b1020201e30103018833d7020234a908018003015b34ba7903015a33d7072059050133ce1002035d31f102be0904035a33d7074039050131bb02e50927103021070135ba60020235bb3120030101e3329f01f00f180a17070133cf087e030233d70a0272040234ce0f314f0270060002040c0301020e026f040001800101040c046d04000180010102bd32fd0203019c31d908285f050135b208480302019d31d93003032e01e033ac03040328203f04015901712c31e00f09102f300a01329f01b008280e2928070131d908483609050134a90828071040086908002d32ab018f104011030c0306680b00018001010e0208030106026703002d34bd02022d34bb020233e30180660300018001010810020104040201026502002d34bf02022d34bd018003012d35bb020234e301023489010231d90192020234bd027e030235b10c02640400018001013019182f610500,406)))))) else (if page<25 then (if page<21 then (if page<19 then (if page<18 then (0x19f22020601af121f0305018d0401cb040d050502d40107029101070289010701f116020602e10f0207019d30c101c0030c070a070501e13f0908100f06031f110f11110e060301c10619130c0503019d30c10401d20a040c040b090301b709013e080503029f3807050418080509090212200601060b06070201af122f0f0504010187080031c2010103ab010103a7010103a30101039f0101039b0101039701010612203b040133c70106028d31ba07111020320701328c0226030107212f030231c94008030202ee071a280403338627040607072307013f0908101a050131ba3f18180b050101c020100f09050101c020100f040201c02018030301c030020401e0100807030501019d1731d22718180902018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c5018601e0031c090830227e0a0018039a4d027d050035af01022d35ad0180030133af01fc0d261140060132ad18039a4e027c06002d35ab02010180050135aa06021866050135aa060238467b060018039a52030101fc03020301fe014140040103852d133f040102f52040177a05000180770200018075020034d6010101e301025b34d4730300,446) else (0x340201f00d09020115160a1f0b031e01030e0208030101c020071701110602200b050703050307080110030617210504019f1031030501c02010030401102908070906041c140c0309040f07030c140c100309030505090102a71806014e05023e0102202002021e0102300103101002020e0102380103180103080802020602020101a0040d100f050302b7070a040c010e07030401dc040c010608070302b70722030431de0198111804041302ab0a071105043281010731a701e0020602be0a100807050331a701e007090b044107020291040c010e050431a701e0020702be0a100b04033e070201b0070a0709010e0f11090301c0032e0e04030f01a00742040407050c101e0a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a30030502910107028901077901c0020701b1010701b60a2e0208072107020199070729111f06035b32af019f59040402ac071a38040401b70a020501c0013703040703021c040603020c101e1a060401cf0107019f1a20030502d91e021807050301c038010611050201e11707050c05022f9f02e120100f090101870800,427)) else (if page<20 then (0x80802023e01030e0220030102ba1509011127180701040d110e040302be01210730050202b830080721050233b51102032d32fb01c038071006026001980711103806030185019f071c360503019f243503030722070f1a05030a1008071118060301b00749030402b3014107090712070120200202100102380103180802023e01031e01030602100301029e091e0108390f070101d0091e021f05030185019f0752040401c02018070505020809100807111f03020d0a0102be011903042d2f2d31ff01d709100f080331a701e01008040401e010010707050301e010090604030401ec040503033807021e120e072905020705030a0f020d191f0902019d30a901c02e020f060331de11181904045b32f901c030040501b60a2e02080718070201f00807030213060201c106020530c001c30419040401c3040f0a1005036001900f09073106056001900f091820030d0803190106592e32df090f200604300f0711040402d4160a07090f0602028809100f19130603019f1034100403019f241d10030c0602329001042801030819010e0f21060331e810200f10050302d908201007080a070112080f09220203090909013801021801020801023e010301c03f050425020801870800,460) else (0x18801b60a31070721070101c0300807040301d908010605050201c0300f030401f0080703021c060131ad01d00a0e09180601432ecf02b611091e021f080230a701b00752040330b80106028f432fdf01c00405432ecf02b61a2018060332b101c0211704032fe801ef06031810200807110a0101c03807030e050101c0201f030401e0180703020c060101d70910030501e007090f03350602018d01c00f070a1f0602028011161118050202d331df280811081707022fd84202a303050837070401a81027030401a821161a0403308d02e1200304018d01c0160305018d019f280f0a100f090801019f1031030501c020020501c31d100f040301c1021d13040401c1022d030530f92d031d030d030c03060a0101c020100f040319071007050305070201c0201f030401c030020501e0100f03042c0b05030c0302040188090001e0070c0804420601080802021e01030e0103060240030101e0100807053d060133e820020234b11a173a04010711030d080304113109010711070a0818060202a40b071e1230060102a7080601211d060231d8070109100f0f020f09024f01b0220e120e06025b01b3019d31d10f102011080301c0032d03042d32fb02062d32f901df1108050301c107073b07072207013488010333d038020334aa0731030307020f19071921070120010230102001870400,502))) else (if page<23 then (if page<22 then (0x20020e030102c03c03090705022004020201c708111c030c060102b8211e2104021018020201e019080302019f30300408050101bb14111f090301910700019e32c0020101e0100f03023c0601303102012b010101c0300f09040201f00f03020418019007001001020220020120100201201e0202319601f0080718050230100202300e02030101c020100e01018f06004e02b20e0a080f050418200a0102b6300e010918060101c0201e010908060101c0031d030d0f03018e080010104003010420020140010220010202b13c06051005020410020101c020100f0401201c0202300103100c04030101c0300c03018d050002c0010602b8010602b5300c030918060101e10311103c050301bb0c191c040302c510200c030d0311080101c01b24040d050101c0201c030908060101c020100f0302018c070008043c0301380820030108041c03012010020238081003010838020220010308180202300103100808030101c020100807018906000198071a080741060101cf14100c040301e0100807033e060101e0100f030401e018020501f0080703023c01880700,414) else (0x2401011e0101100101400802013c01020404020102d1010402cd380403019505000402a90205070a040242090102bc0409030839060102ad130c080435060102ad1804031130060102b8142904060915070102bd010602b4010602ad3804060e10060101bb14200d0309060102d0091e021f050202cd1721030302d5010501c520180705050101c020180703020194070002ec0920030202ec190203101040030120010310023e03012001031004020202023c030102e7022c030302ec2902032001031008020202060202040438030131d00730083005015b33c707111f080729080132fd010332cd40020233ab010301f731b610030202ac370203019d3290070920050101f0030c091b1d1f070140021e030140041c030101f631ef38030231c401c02e1104027901e702080e05024001031008020202a430200418050131ef0103433196400302328f01034331b602032020020201d907191004010196019a0e11090b131a0802029107090f040431d707220719050301e0180f0a10050232fb11170f11090f01910800,396)) else (if page<24 then (0x19f5d020201e01c02019c040002b00711030231d101f807050c050202b007070a040202a50708094f050101f80703021348060101895a33d7030332ff010333cf08020333d4031047040133f001025b33ce20030233e608020233d7100740040101f807050c10050201ff030e030d3f060120023e030120043c030131f302b00707290502338e1802022010020202cb09070c040202af1d070804300601083002022028020159019e31d8080f0910082709014001020820020101f807051d201e0601019e31d7090f0910081017090110010232ef07090f300810070131ef010301b940020201d9071908040102cd1b1d030207031e031d18060201c028171110050202b4100f19040430d601191e0a070907080134a6041844040202d9010501e9201803040199060001e018020401e5130711040202bf020407030e060201f80703020c300601019e31f027101105015b01f731fa2e10050101c0201f0302040198070020010202400201201e020197040002ba010602b7010602b2010602a71806011105020703040a0a060407030106070a070901030e300a0102a41b0601110f21070102b7031807112d03019608006001012801950200,442) else (0x1c03008060101a7060002b6010602a708060121050202a7040406041e06020a0505040118020720090102b30a022e0807060201b709300b040301a607005001010440020120010201f804032004011401010e010102b82b0c090401380102040802013c0102040401a503000804030d08030425080102bc010602ad0804032120060102b811380705050101c0300807030201a4070035b7520201433196020301b9010320202001a1040002ab0830071a050101c31c200306050201c03f060318050101c1023c030401c31c2009040301c33c0306040301ff0603030302b1211e07020810070101fd3f0513040201c31c2011070901a007000208380301021002020808300301202002011c01010208180301019d329002130d05013e02019f030001e01e0111040201e01f090830050101c03e01050c050201c03f05040810019e07001c04400301040838030101fc030c0c1805020410300301400102042002011e01011010020102a4301d030907060101fc0309084b05023c04019d030001e01c0311040201e01f020401fc0309083005014331d902019c0400,412)))) else (if page<29 then (if page<27 then (if page<26 then (0x41002013c010201ff0418052b05020c04020101f00f0c1507190307010201ad020001f00f0918200501019d3290020402e002080b040102de0e050301339001026f32a3020233b20103019d3297020302f7010302ea010302e30c0201ac040002b0070302024906015b34aa100302018934af020334aa010402b7010402a4070903025b34b0020308010334b1010434a906010840050110023e030110043c030131d101f82803020f04029d0721050231d101f80711040301ff03020c102f060131d101f80721012e06015a32ef070828050233de010331e820020232ef28080720050108300202182002022117020202b70729081805014001020810020102b007070a0709200f080101ac040701090f220e08016f31e002032f9f02c040030202bb010402ac37020311030d080304030c0803019d3290020402e3070908040101cf29110807050140020603014004020201c001300703040601072d01f00f0504012d0e0301a90b0001f008020401f503072120050101c030050a0901a806001001020208020102e30e030201a70500,401) else (0x21030030102a4021303022501f8030411042d070102b0010532ab010631d101f8071110050201f906051309210601080103022002021010020201f80705130a050201ff050c1001200601329601b107210f12060102a60e0901210f06013e02080301400102080201b7030003b1010101f806011130050101ff081029040101f80711102001b606004201014001010a010102f7010302f2010302e3040301b3040002023c030101f00e01211d05013010020140020e030102020c030101c03e0105040501b1070001f00f03021c050201f00f0306040301f00f05041805020703050504100820080101f00f03061b050202b00e010919021d070101f00f0a18061906012801c80f090304090f03160a0111072011040101c10707012105042d01f00f09011703070302a40f09190213060232862d01f00e01091b040f0a0a0102b31020090801b00600020838030110202003013010020102080803013e01020e0201af030001f00e0109380501019d3290040f040101c03e0105040806010191030c0918160a0201ae09000c044003011001030408380301100103042002020818200301401001ad0300,427)) else (if page<28 then (0x5b31cf01f906040401fb04111017050131cd0401fb04111f0801c1080001ff03020c102001c0070002043c0301041c0202101020030101e01e01110f0501023e0201bf0400090718080301be06003801013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03090810050201fc030c0c040301fc0314040920060101fc0318090f1101bc07003295010101f701024331bc02014001010401bb020001fc020141040101f903031e23050101f9060a300701ba06003c01011010200301380801b9030001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b040201fb0403050930060101a907020501ac04070a0729060101f80703021c050232ab010531cf01f80d1b040202a5070204319902b10608040332a601fd0c0319050201c9010501a90711030301f80705030401ff03020c040302b0010631fe02a507070a050331d101f8070a0710060202a50713020c050230bf02b007110404019907070a070920070101f807050c040301fb040809111f0601319702b02802021c060102b00730030202b00707030302b703020229050201f807140418050231e601e107210f050201e331cf01f807180a0e1101b8090006024003012501f9060502013a01b70800,474) else (0x2081803011e021003010208080301020e0201cf040003b1010101f00e010918050101e01e01090801ce06000c0420030104081803011c0410030110100202100c04030101f0030c090118060210020201cd04001802ec2e030101f00c03041d050101e01c03090801cc060001fc03020101fe0101cb030033e0010201895a33de030234aa010402b7010402b00709030231e00820030110021e030110041c030101ff03051018050133d001035b33ce20030202a407190302101010030120020e03011010080301200103100206030120010310040401c9040001e0100f03020401c8070020010208010202100201100e020208060201c704000420020101e00711030201e01008070401100c0202180404030101f008040301c50500020602020404380301020e0202040c0202080830030101fb04030e27050133c8200202021e0202041c020208180202101020030101ff040d101b050101fb04031e040208191701c10400,359))) else (if page<31 then (if page<30 then (0x801010401010201f302000206020204040801f1040002040c01ef04005b34aa020301e333ce08030234aa010402b7010402ac07010801e9050006021003010c010108080201e70400041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b05015b01032d34bb020201e333e102023389010233cf12020234b1010302be010302b3010302ab0c0201e40400020602020404020201f9060218040108081001e1040031db01e0020008101001d9040001f807030e1001d8060006022003011c010102101003011801021e020803011e0102060201d703002d33f3020102b7041f03015b33ea040301d60500042002011e01011c040803010201d5020002a20d11020b050133f301025b33f1020202be010302b31c0201d4040010021e030102021c030103a0010220020e030102020c01d1040010081801cf0400,331) else (0x19c01010198010101930101018f0101018b0391020001a201010191038f020001a401010194038d020001a8010101a4010101930389020034d802ff020034da02fd020034e60101019702f10200019c02ed020034f6010101af010101ab010101a702e10200358802cf0200358a010101bc02cd020001cd010101c602cb0200358e010101cf010101c8010101bf02c9020001c102c7020035a002b7020035ae010101eb010101e8010101e4010101df010101db02a9020001ea02a7020001ef02a1020035ba029d020035be01010280010101f7010101f4010101ef010101eb0299020001f90297020035c601010284010101fb02910200028c010101fc028d020001fc020101fb040002020401f904003587010134ab0101018934a902015b5b33cf030103ac31d901f80300040401f503005b34b0020133d601015b33d401f30300,323)) else (if page<32 then (0x3f03dd02005701015401014c03d902005f01015c03d102004e03cf02005703cd02005901015203cb02006701016401016001015c01015701015303c902006b01016001015c03c502007001016b01016701016301015f01015b03c102007201016d01016501015e03bf02007a01017501016e01016901016603b70200018001017301016b03b102000188010101830101018001017c01017701017303a902007603a7020001900101018c03a10200019201010185039f02000194010101870101018401017f039d020001960101018d010101890101018601010182039b02000198010101940101018f0101018c01010187010101830399020001a003910200,255) else (if page<33 then (0x18701012b36a102005935c902002d01b60201590101018b2d02012b35c702002b359d02002b359b0200029001012d34ef02002d34ed02002d34bf02004133ff02004133fd0200019b01012b33d1020002a701012d7133d0030001b333bb02001533a502002d33a302002b32f702002d32c9020027048102003301012f01012403fd02003501013101012901012203fb02003701013301012f01012c01012701012303f902003901012e01012603f702003f01013b01013801013303f102004101012e03ef02003701012f03ed02004701014301013c03e902004f01014c01014701014301013b03e102005101014501014101013e03df02005301014701014403dd0200,260) else (0x2b37ab02002d36d102002d36cf02002d36cd0200018701012b36a30200,29))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178).symm
def seedValue (i : Nat) : Nat := bankIn (if i<2118 then i else 0)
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
def s0 : Store4 := build4 6 seedValue
theorem seedInit (f : Nat → Bool) (h : ∀ j<2118, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨391,0x34dd9d007803840c0020,39,0x20783fa075909c0096c0c385ce0f0007b815182ca07d20328112019709a006041eb859e03da1bb04168032004003e8002046e105020a4415083b03de0fc4418831703d816282bb031a⟩,
⟨493,0x1ac7d1f674046022511088743e01e007c83c41c20d005802800c000d,27,0x1ab03ac869d083e00bc3cf8845108217380c0825a0d60179011203e70dae19843ae000408dc20a0414882a07e220c440b881c⟩,
⟨494,0x1a6ed1f67403500f80788124040019,30,0x332848d09580b34112010601fa067803081b90dd800102370828105220a807d08310b3215d81d503b70f001e1c3cb08450f0c20ec0f7831a⟩,
⟨391,0x1a6ece803840c0020,46,0x2aa85fe0e90120824485db095606040f7033210700f2041e878703da202440a87d70f861f343e387c00f7c1efc3de87bc0f76169c25c8599030e1628376046e105020a44150576021203e80f783f106320c5c0f6031a⟩,
⟨367,0x1b23d646a6f4dda3ece803e41e40f107003600e4018,41,0xa108040d7c06d836e0b480e00228047f08f81dec11f0484091408902fe832a0af61790255816f030205c43760034004003e8002046e105020a441508310f4a211442084380b3215d83bb831a⟩,
⟨493,0x1a3ece804601f20e806c035c160055024808003200d,12,0x560089006380fd033c0080002046e105020a44150831⟩,
⟨714,0x1a6ece803c40c0020,45,0x759103c096c3fa022409c40fa4193833203da028805981b902de1ddc2cc800408dc20a0414882a0aec03e81f88834063220c418b81ec07e80ea41db883807ee211021d03c007e41e58422884107ec061c0f7831a⟩,
⟨807,0xd91e8f81e0072014806401a005,5,0x24c005e1e7c4228841⟩,
⟨810,0x69bb3a00b00300120040019,39,0x31c0c602b00e540cc82bb002007e20c641f903f410700fdc21a00b30f2c211442083a9076e173c112032705940f001fb01ef01f400102370828105220a8418831703d8061c0dc831a⟩,
⟨810,0x34dd9d00580180040019,32,0x3da0ca81f880b30f2c211442083a9014406e41db866d04480c9c16500fa000811b84140829105420c418b81ec08740f001f903f607e8061c0f7831a⟩,
⟨810,0x1a6ece80180040019,18,0x10b032a064e00102370828105220a82bb00fa062e07b01fb03c0030e07bc165031a⟩,
⟨1154,0x1b23d7a6b2358fa9bd1f674046021d07c83c01c00c8058826411807202480c0052027,44,0x6b41b9837d835f06861034143828d0804082c104067e04e419d834584570572178812d8392072c0e081ce06ec076e1ec44228841103e208c11f009d08680010160820d0fbc13a8160022c08dc20a0414882a⟩,
⟨366,0xd3767400c0020,68,0x1361140201057806441c641b705fe01be130425e83800a3411f024107c10f9c1f2406a823e0ff6121029b848a05400cbc112057b0bc80f50255816e030205c4195043405941e943cf884510820fdc1d483f407800fc81fb0187106220d018b831903d80fc437603b70aec042401a002001f400102370828105220a80f7831a⟩,
⟨391,0x34dd9d007802c0040018,36,0x69001e819782240f4a12681c008450a7004b024585f80bea17d82188434076e00100a5883b03de10040b884ab07fa05b84188317099206042bb046e105020a4415031a⟩,
⟨118,0xd9169bb3a00f905800a4040018,47,0xb0403b052a03bc1df022b835f06dc0e802fe85a40b4c0e00197825504b212282bd85e4025817cc37603b70008052c200817109560ff40b7031710680c6426481810aec11b841408291054061c41e8780088007bc12c031a⟩,
⟨300,0xda76c8747c198094028013a099044021c0e004c02480a402000d,10,0x7e007204560b0024085ba03900010121031a⟩,
⟨118,0x6c8b4dd9d005800a4040018,66,0x2e00481024a0b0034100720976099c13184e9006017f80e0812c09820db81af80e20030090819903a00f8e13e83dd85270a5012e012287a50f3e210c42287850f0c01d837603b70296042401a002001f4001041d817109560ff40b70834063220c418b84c9030215d82370828105220a80c3878003de20e041e831a⟩,
⟨118,0x3645a6ece802c0040018,35,0x16e82ff0530091c12f426106650a3417cc3e484980bae13c02f0022400ec1e00376010901f420ec0f78171095620c418b84c9030215d82370828105220a80c3831a⟩,
⟨478,0x1b23d3767403300b004a01c80c2018,42,0x112048f047c107c01a83400efe1f5c27307bd0f781eec28d04c20d5c14c024086ec0008042407d0831062e1e944228841074e0cc029b85e40f0e12ac0b88319099215d8237082810520604415031a⟩,
⟨293,0x34dd9d00cc02c0040018,41,0x1250b481a081af8267006200c00e085ba0b7a17000ef043d0bdc17d029b84f4105c00100a580fa03de05b80b884ab10680c644188317099215d823708281052061c2f2078700ec0604415031a⟩,
⟨118,0x1a6ece802c0040018,62,0x12c85fd074e115c0f081e503a80eec1b7055200f616e8303832f044817f80e586750ad812f425f051a0b4c0e003ec07be0f9a1f1c29407c60f881f083e081250f5c17904228787108201d80c386ec076e001008480fa080205b80b884ab10680c644188317099206042bb046e105020a4415031a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨118,0xd376740040018,49,0x4c10a360db81c000e200381e941a4023f0908211419785e4107a17e02fa85f60be210c421a0598042a0bec03b0834062e0c641fe84ab099206040b883b7105a15d80848034004003e8002046e105020a4415083b03de10040b7031a⟩,
⟨264,0x6b235362660a703380f406e02f014001c00d,6,0x84044906ae04301b7073b⟩,
⟨90,0x34dd9d00588280110020,66,0x28d854509821674084020b021e058813181be10680dec08180ff031c0c5c18c843c00b40934126043403500e9c1c200be00a601fc0c981880f541e58422883c019a017c02e00c501ba06502cc821505f60e7015183b7105c20b42bb0109005a00c801000fa000811b84140829105420ec0f7840102dc06e403b031a⟩,
⟨198,0xdebe9bb3a01910580280052020,49,0xc6089208e00a8843c0e76167021a024c09be160839504e3005e069c18b83190a2206a01d38384029a014c03f81930f2c20b82bb0032037203140ca01ef080205b801683b7004003e8002046e105020a441500760f801fc83de831a⟩,
⟨293,0xdbe6c873a020c09401c4052019,9,0x5f046610e016f800408dc20a0414882a⟩,
⟨391,0x1baad90ea703f00fd07b03c4190048,6,0x19903190e100cd83c3031a⟩,
⟨198,0xd4e69bb3a01910580280052020,49,0x3170e1003f43bb01870e4409683bd8432024a113c0ab07930f24096c02983850b9c06a43c0083c0f0c210442280c610381f003de8034107e20ec0dc8258018a06500f7840102dc00b41db802001f400102370828105220a803b031a⟩,
⟨253,0xd916b2358fa9bce803300c205e02800a4040019,17,0x7ac03c21e4c1ca039900a606a41db800408dc20a0414882a080206e412c0194⟩,
⟨125,0x6b23537a6ece803c41600a002f00a404001f,31,0x8e8199014c00fa1e58422884101fa167c265802d000807bc200816e0372065003b03800970031841c010901f415d82370828105207040e1082a⟩,
⟨253,0xd63e7401e007003080a4040019,12,0xf2c2114029843208680edc002046e105020a44150194⟩,
⟨391,0x69bb3a027e0c804601e00b005000a404001f,33,0x43c08920c9c26a8317034e144411d02c1074e0e100a6014d00a601fc0c983b7105c15d801680fa000811b84140829105407bc200816e0372065003b031a⟩,
⟨125,0xd646a6f4dd9d00500220052020,36,0x1078049442287930f2c061c07e807d03a80db839d81cb098212f428d00c6018a06501db8576021200b401000fa000811b84140829105420ec0f7840102dc01d802d0838⟩,
⟨391,0xd646a6f4dd9d00c804641e00a0044017804001c,44,0x1cc0cc8339826e0b3803ec1ca036603c212f81c0051a09701bb00a585760212008007d040100b420e03c587920f461e503d60793035205b81c480a5108221143cb01b900ec00102370828105220a81db81ef⟩,
⟨398,0xdeb6df3643ac8d4d88c04221fc0ce05801fa0f407903c01ae0bc050027411807103081780b00550280110048020,27,0x10680fe86c70cdc102021085bf0eb01bb4378055208a60e3c1ca03bb07f4115c0f081e0107e100441c08410f0c21144218389⟩,
⟨492,0xd4e67401fa0f907902c014009103881840a2028,14,0x267870c044a0c4c1990582067c0e00376046e105020a4415031a⟩,
⟨391,0x6b23537a6ece804641e00a0044017804001f,52,0x31c20903e687c00f78061c08480320f281eb03c9883c0e900e481ca838903d81e00219078600fa20e002d05760382070818081d8089e055805281b90f2406a44208845076e01d80b70034005a03e8002046e105020a44150796107e20ec0f7831a⟩,
⟨391,0x3591a9bd3767402320f0050022004001f,50,0x2bf06850c6419bc3b3068f0e800db43df87bb0a34145c260836e08a607500eb83be030e07040e106ec0aec042402d07480724113c0ab00a503721e480d48841108a0edc03b016e006800b407d000408dc20a0414882a0f2c20fc41d81ef⟩,
⟨339,0x1ac8d4de9bb3a01190780280110020,52,0xab218c83418680081019bc3df87bb072009f428d015306be097c25e8100006200c00e581be030e113c0ab0843014a06a441e0841108a1e483c887960dd80edc16f8576021200b401a00fa000811b84140829105420fc41d81ef02dc06e403b005a⟩,
⟨20,0xd3767402300f005800e0050020,33,0x18c0b9e089041883170632144421a084107080e940d4019f074e005006e0012076e20b82bb002001f400102370828105220a80f7840102dc06e403b031a⟩,
⟨220,0xdd5e9bb3a00f00580164072020,28,0x318065c18b83190a2210d01c203a50350067c0d281a6074e1bb01db882e08dc20a0414882a0aec07bc200816e037201d8166831a⟩,
⟨391,0xdd5ec8f591a9bd3767401e40f00548280110020,38,0x22801e30b160ef03378719098212f80f583800ff4146825c07d90fac1f5424904940cd61bb02370828105220a82bb010901f410040b702cd0f5c211406e001402a601f402d0787⟩,
⟨391,0x6eaf647ac8d4de9bb3a00f20780280110020,14,0xcb821a030e1bb02370828105220a803b001402a601f402d0787⟩,
⟨256,0x3757ac8d4de9bb3a00f005002200a8020,36,0x20007840df016601840df41c2077f030e10d005283b7105c07bc200816e03720b040ca87ae108a02fc06e001400fa016803b002002a600b407d000408dc20a0414882a⟩,
⟨358,0x3757b23d646a6f4dd9d00780280110020,48,0x10481ef022705200982115c39d81e006c40df43bf8187086815d820082c1032a1eb80e0835f013c0b300618020060211400ab803401b800500a9807d00b400b407d01d8037c0148080000408dc20a0414882a108a01d80b7031a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨391,0x6eaf645a9bd37674019a0a004b022010207102c0154072020,40,0x32e190031087bb0a3e11e405704540a40168828b84c107f4073437605760802016816682c1032a06f80e0805200ec11400ab816e108a00d001680fa000811b8414082910541d201c901ef⟩,
⟨398,0x358fa6e0c884001e80f006b82f01740b005001c0072019,12,0x32e10ac18386ca0fd620703df87bd059a10c041d831a⟩,
⟨251,0x3757ac8d4de9bb3a00f005002200a0020,77,0x50606100880137827204dc09a007d878c0f4e0d4c086042306b00d581b7073b097c168828d04b8031c1e0c218018708ae078037603b7105a052c2bb01091076100416682c1032a1ea83d7016706be027816600c3021e02fc010030108a0055c01a00dc0028054c03e805a005a03e80ec01be00a400102370828105220a8422807602dc1e003a40166072404000f7831a⟩,
⟨220,0x1babd646a6f4dd9d00780280110020,56,0x56c13fc33b8197032c14f433786060b7a16f83f007bc0f7612d423e04b8070003ec18081d8077611401af81c1037c05500ab809e00a404000b380bf01b821143760576021200b401a002001f400102370828105220a80b702cc059a065400a015300fa016803b031a⟩,
⟨251,0x6eab539a6ece806441600a805000e4050020,33,0x5a00b040cc83c5009a0e1a1c301820197032c0894376000408dc20a0414882a0aec05b8160819500ec1e1841d8780108207bc3e388200f761fac3df831a⟩,
⟨251,0x3755a9cd3767403220b005000e4050020,18,0x26c066901f61f5c3de87bb0dd811b84140829105415d8166878610761e0042081ef⟩,
⟨256,0x3755a9bd3767404cc0f006b834419c0c605c02b81520a60500274110020,53,0x77a0d9418f43ab05c10f141d882a903620d021cd01b605580c5c162c30387190ff41f343378820031a1f683eb87d90fac1f54248848d0cd81bb02bb010901f4100402d078610761e000d4816e014a21040dc8076000811b8414082910540edc0f7873b⟩,
⟨358,0x3755a9cd3689984480f906883041700b005002440c2005,9,0x5a006641e2804d070d0e180c28410831a⟩,
⟨391,0x1baad4de9bb3a019008083f01820a004401580aa020,29,0x156089e1eac0c581e80134115c0168034000820fc2008786107606a442081ef02dc0edc03b04b8021203e82bb046e105020a4415005a⟩,
⟨341,0x6eab539a9bd3769b73a019007e03c01820a004401d00ac020,26,0x7303320b36061c0aa8576005a00d001000fa107e1e1841d81a902dc029442081b900ec00102370828105220a81db81ef⟩,
⟨20,0xd646a6f4dd9d00780280110020,69,0x7190c0c1fec3f402fd060e08a0386070802aa18cc0b0081c0fc0059830486b7043e065c0cb0225020007040e101cb098212f425f04c40986146825c00fb017e02cc05481a907541e1842080dc0582065416682cc0028054c37603b70aec0424016802001f400102370828105220a841d81ef080205b80dc807600b420e003e831a⟩,
⟨73,0x1baad4e69bb3a00f106402a014005e0280134050020,40,0x8861b7c024881c0ea61eac31207000dc4078404d031706c80cc84188399070a173811282240dd800b407d000408dc20a0414882a080206e43bc0786107606a442081ef02dc0edc03b031a⟩,
⟨73,0x1baad646a6f4dd9d00c80280110020,65,0x1df01661dd03ab063c0ec41d1034206860ab018b830386750fb41f5c3ea8317084e19642e78049038200c40ea01cb06be0db825e84be0988130c2d2059f070011fc28d04b8000811b84140829105415d808480fa107e10040dc805a107001f421c077800281e1841d83aa0f0006a442081ef02dc0edc03b031a⟩,
⟨220,0x1a6ece806441e40f105802a4110020,10,0x24c05cf08dc20a0414882a080205b80dc8076⟩,
⟨73,0xdd56b23537a6ece80280110020,42,0x36486e2089e0c5c0ab0831070a173811200dc0f241e58083081c01f61ef402481a90f001de03c30841076e00b401a00fa000811b84140829105420fc41d81ef02dc06e403b005a107001f400a031a⟩,
⟨256,0x6eaf645a6ece806441e20b00540280050020,33,0x70a06081140109015700ae01840d483aa0dd80edc016803401f400102370828105220a80f7840102dc01d83cb0845062e20c411207c70f761fac3df831a⟩,
⟨256,0x3757a6ece806441e20a80500220050020,22,0x2e907000a5608683c381000ff81ef42370828105220a82bb040102dc06e403b005a062e20c4112031a⟩,
⟨125,0xd646a6f4dd9d00540280110020,49,0x5030f0e0e101b3015203c2005c0ea035f034e03081b705a40b3e0e000e4847f0970040018b8831044a08901db882e0aec04240168034004003e8002046e105020a441501ef080205b80dc807600b401f400a07960f5c2114024831a⟩,
⟨256,0x3757b23ce803c81e20c805c02c015c0a904e823011006102f0140040019,25,0x68608a015600f1862e0c0e069c33783190fae1f5432c84940ccc1e1c37603b708dc20a0414882a08021eb8422831a⟩,
⟨73,0xd646a6f4dd9d00c80280110020,45,0x1e1072806a408001c1018400c40ea01cb06be0db825e84be0b48167c17e038008fe146825c03b70aec0424016802001f400102370828105220a80f7805a00281e583d708450092173c03e840102dc06e403b031a⟩,
⟨20,0x6b23537a6ece80280110020,25,0x42d0ec8123c3b987700fae03703de87bc0092173c03e843800281bb02370828105220a80f7840102dc06e403b005a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨73,0xd4d69bb3a00f10548280110020,38,0x21502c10614087002b87d70cd021140f707850f0c06a03c383340cb216002e78258076e00102370828105220a82bb083b03de10040b701b900ec0168419831310681bb021c031a⟩,
⟨73,0x6b234dd9d00788280110020,21,0x59f09700cd006301dd044801242370828105220a82bb010901f405b802d0838106220cc41a0014⟩,
⟨125,0x6b234dd9d00540280110020,34,0x1390058097c0a8428d00c501fa08e8063019404480edc2bb0109005a008007d000408dc20a0414882a03de10040b701b900ec016841c0831106620d000a0049⟩,
⟨194,0x3755b21d4d08c02020f206082a40c2005,4,0x668195804d0786⟩,
⟨198,0x6b1c1820a903081680b2019,2,0x1d301a8⟩,
⟨194,0x6b234dd9d00d48280110020,45,0xc2039c0c3c26006f708ae0c180e4851a08fa0c283f507bf0f6e1f8c3ed07d70fb01f643eb07d5000811b84140829105415d808480fa107601682e784010372031803e831310680050376007602dc07bc1db831a⟩,
⟨20,0x3591a6ece80280110020,41,0x79500aa1e9016000350a740cf819a051a0cb810ac20f856c0b1e030806305cf00fa012418988331068005037603b7000811b84140829105415d808480fa107607bc200816e037201d802d031a⟩,
⟨73,0x34dd9d00548280110020,46,0xf3038008ae12e03650492092219ac37605760212100402d07810ea220b816680dd0372058805f8796004006a80df0052070e1e0c228014e108a00b40b70076006803e8002046e105020a441503b710821e1c41e8014⟩,
⟨20,0x1a6ece80280110020,20,0x32e086802481940f0e03743c0883d00281bb001000fa000811b84140829105405b80dc8076⟩,
⟨73,0x1ac9d376740150020,14,0xcb850501ba1bb001000fa000811b84140829105405b80dc8076⟩,
⟨85,0x1a6ece80300112020,34,0x42282410f2c00bc1120106018a20c419901a7032e0c5c18c86ec076e00b401000fa000807bc200816e037201d82568838009212b02bb046e105020a4415031a⟩,
⟨90,0x69bb3a008902c00e0052020,44,0xdc20bf41ca80ad01fa055812d81250dc40e641c285ce0f0020f03c30841108a1e4c3c9079603b400d0421083e107606e4256057600aa03140f7840102dc00b41db802001f400102370828105220a803b031a⟩,
⟨125,0xd63e7401900c105301840b2019,11,0x14440d701a7074a0e9c1db846e105020a441501b9⟩,
⟨90,0x1a6ece80280070020,48,0x89e1c2040e075302ac1de03120700070a1738073078610820cc83d18845044a1e503c9079600b4076837603b7005a00d001000fa000820fc41d81b910700124256007d00aa12b42bb04b1002811b84140829105401d80b701ef⟩,
⟨173,0x6eab645a6ece803d8140020,61,0x1fc0aae1e883f40035060e087c20f86330d501a3415782b7055620703f00380061412e0421809a01f620f03c306ec021200c801a00fa000820ec257007d00aa12c40b702cd0584065810b0332044a065002d0838009212b42e7038503de0edc25600140aec11b84140829105406e403b031a⟩,
⟨194,0x3d81820be05e02e016e0b0050022410e036,5,0x7e90fc00c18155831a⟩,
⟨221,0x3645a6ece80364140020,58,0x38105d3104c1ff82aa0683043e1a3406103940776070437a015400a4025042280ad0ea61bb0084802d006803e8002040100fa0154258816e05980b341610196042c20d019902250328016841c0049095a17381c283b7073212b000a057608dc20a0414882a037201d80f7831a⟩,
⟨173,0x3645a6ece803d8140020,68,0xb4412d830906310b920d6840305540d06087c358868d03b003081ca03bb038206f837a009e02a8014804a0845015a1bb0084802d006803e80020401095c12cc03e8055096205b816602cd0584065810b0834066408940ca005a107001242568385076e0e643a585ce037201d80f784ac002815d82370828105220a806e831a⟩,
⟨173,0x1b22d376740140020,53,0x433067c0c3007183bb080e05503d288430128211420687850f0c1d9035b86b6015a0e142e706ec076e00b401a002001f4001041d81b900fa0154258816e03de0b301668196066408940ca005a00ec20e002484ac095a00502bb046e105020a4415031a⟩,
⟨17,0xd376740140020,48,0xc4810643f00011056e0d0005f86a90efe1df83d28796043421143c38841015a0cc811282c1032c065016102cd00b401f402a8838009212b025684b1095c0050376082e0aec00b401000fa000811b84140829105407bc0b70076⟩,
⟨20,0x34dd9d005c02a00b0020,53,0x6d40ef614bc22785150e440558199024b070a1738120862808821e1842088450f241e580830034107e20ec0dc831900aa20e0024841f005e08904188317018a065c3760588002215d80f7840102dc00b41db8020000811b84140829105401d807d031a⟩,
⟨90,0x1a6ece803e41ec0f207883a01b00c905c02dc040017,29,0x6d10d5413340b005cd039612f4261851c0fa61f882a284e30b3e16642370828105220a808480fa080205b80dc807600aa16200088576⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨90,0x69bb3a00f605c02dc150020,69,0x4a6016414502ce84c10210033c0b1010f04c606f8106810301fe0dec0c400cd02a210f011c024c08680168080803200aa20d0024841f005e08904188317018a10041d381a8034e0edc18c8384034a069841707aa017c1e584228841074a00500dc81ef02dc00b40cb86ec0b1000442bb0076004003e8002046e105020a4415031a⟩,
⟨20,0x34dd9d007b02e0150020,56,0xa381514151859c00b00d7c13184bd006200c00e581be02980b0002d0796108a21041c201a7074a06a00d281a6074e005041701090372015441a0319009208904188317018a065c3760588002215d80f7840102dc00b41db802001f400102370828105220a803b031a⟩,
⟨48,0xd3767402300f906482a006e020,48,0xa381514151859c00b00d7c13184bd006200c00e581be074e0e100a6014d00fe064c41701090372015441a0319009208904188317018a065c3760588002215d80f7840102dc00b41db802001f400102370828105220a803b031a⟩,
⟨20,0x69bb3a00f907b0324150020,59,0x1d6440f077b0fe8113c2a1824502ac145412588430e440e142e701a90c50110441e08410f4621143ca07920f2c00c001a083f107606e418c8055083e00bc1120831018a065c37601ef080205b801683b7004000102370828105220a803b00fa05801ac000a03170b1000442bb031a⟩,
⟨90,0x6b1f539a6dce803200d206101c00a403200d,8,0x108a1e5812081060664069c1db81b9⟩,
⟨83,0xd63e7401f006101c00a4040019,12,0xf2c211402987860f0e0edc002046e105020a4415083b⟩,
⟨125,0x1a6ece808903e01ee0c803f81e20e807303941a0088,11,0x12fc28e05990dd811b84140829105415d808480fa⟩,
⟨125,0x1a6ece80340150020,73,0xc0019a0ba81238238049810d003e8457102a208040887f90da81fc83fa07f00a26151401900551068107c0a680be074e01fc16086b00d821c403b186bf058000c03bf02460f2c211442085ce04ae005002d002f018a100401683b7004000102370828105220a841c0049063203e802981970dd805b80f7822410620c5c2c400110aec06e403b031a⟩,
⟨20,0xd376740150020,46,0x224843c0e7609302ce859c0b3e01f416080300f2c211442085ce04ae0050029805a005e031441c0224032e012437603b7005a008007d000408dc20a0414882a03de10040b701b900ec0c6441883170b1000442bb031a⟩,
⟨48,0x3647a6ece803e4192020,48,0xea207ac28584a6091a0ab01878167058002fc06387ae0f2c06304228434108220b8016802001f4001018b883406520d4818c84910cb807bc37602fa105a173c200816e037201d802a8588002215d800a046e105020a4415031a⟩,
⟨48,0x1a6ece803e4192020,32,0x31a123405281a90f0000c0194865c06a41bb01db800408dc20a0414882a03de015441a03190b10004417d0576105a173c00a040102dc06e403b031a⟩,
⟨73,0x347d9d011684601f20e806b82c015208e04401840b0055024808003200d,15,0x2c427e871602ce0b000f680bf00ac00b4010000408dc20a0414882a⟩,
⟨83,0xd9169bb3a00f907803a01a2020,44,0x83c211400d8796009215ac1c0002001f40c5c0d38440066420e041e803006321d201c900a500080edc3ec848d00aa162000885cf080205b80dc80760f0007bc376046e105020a441502fa002815d8416831a⟩,
⟨27,0x34db9d008c83c019007202c0140092008,10,0x20f084500361e581db800408dc20a0414882a⟩,
⟨27,0x6c8b4dd9d007c83c01d0020,73,0x156089e1eac3d7078903c0184022b82b9055e1d4c16001ed00ac006c19d01d406dc072c26084bd097c130c261051c00a61f8c3ef07d5091a124824886ec021200b401a002001f420fc41d831700aa20d017d082d0b9e005020081a702dc1e002200332107020f401803190b1000442bb0748072402940dc8076000811b8414082910540edc0f7831a⟩,
⟨27,0x3645a6ece803e41e0020,31,0x1e9401a8845067c19b0215841f003600102370828105220a807d083b0028069c1db816e00ec1e000f78332107020f401803190b1000442bb031a⟩,
⟨83,0x37afb22d3767401f2020,56,0xd0419d41ae0394077615ac26084be013c055002480b30152018400b8796021200b401a002001f4001018b8834034e0ea81db8332107020f401803190fb21234333801b00aa162000885cf080205b80dc80760f0007bc376046e105020a441502fa002815d8416831a⟩,
⟨73,0x3645a6ece804601f2020,57,0x6100ef80ae415784bd097c130c3a98167058001240f680b300c202fc02b002d004003e80020317034e0ea81db8332107020f4018031909221f643ef07e30faa1234333801b00aa162000885cf080205b80dc80760f0007bc376046e105020a441502fa002815d8416831a⟩,
⟨90,0x37adb22d6388243f00f907883a017006102c0154088014,7,0x1b24227874802ac0e4841f883b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨27,0x1b22d3767401f2020,52,0x1bc0c8419d036e0982147000e838300b41e8c3ca07920092014c248866701b8006c19908380f0020f43760109005a00d001000fa000811b84140829105407bc02a883405f420b42e78014080206e40d38030076e05b803b03190b1000442bb031a⟩,
⟨73,0x6b234dd9d007c83c411e020,49,0x1000674030c1b705cd0396130425e84be021200b441a07d20fb21250335805503360be8416830f0580031c3cb08451082069c01803b70632008007d000408dc20a0414882a062e1620008801b0b9e0050200816e037201d82bb031a⟩,
⟨83,0x8b4320148058029812c091047023011008702c0124088008,6,0x6f0325070002c428e0004⟩,
⟨73,0x1a6ece803e41e2020,53,0x4500d9205383a8804900a6066c417010900681e940b380bf005a13f424886ec09241f6424a05cf080206e4335830f0580031c3cb08451082069c01803b702dc0c6403b002001f4001018b801b08dc20a0414882a05f4005041680550b1000442bb031a⟩,
⟨73,0x1a6ece803e4092020,65,0x27902100db821e00c3070e0d380e5827200c800d426084bd097c045419f0053021200d041a07a50f540b040b380bf005a13f424907d90928173c20081b90cd60c3c16000c70f2c211442081a700600edc0b7031900ec008007d0004062e11b8414082910540be800a082d00aa162000885760868012400d831a⟩,
⟨27,0xd3767401f2020,61,0x4be0c2002bc3c482ae05721c5822802af0d6e0ac00a7075110700cc802487e30fbc1f5424884940cd613f41878167058002fc0638796108a210400d81a700601bb01db882e005a00d001000fa000811b8414082910540c6418b80550b10004417d0576105a173c00a040102dc06e403b031a⟩,
⟨48,0xd376740090020,47,0x734213047406580ca419901b900aa20d018c82fa105a110041c083d058213f416000570350100418b8588002215d800a01be03820148030879607541e1c1db800408dc20a041488450f0c006c41d81ef00ec05b8415031a⟩,
⟨48,0xd37674019c020,62,0x34e04900e70169022b841f0866073007101cd06dc1bb002a82fa105a173c00a07850f4a1eb81608057080206f8029045002ae0e500aa0061075400b400b8020006803e80d403b7107a05b841a03190b1000442bb00a90f2c21143c3083b037201d8002046e105020a441501ef0f0e006c018031a⟩,
⟨17,0x69bb3a0020,54,0x5787bb0a2e148426080300728070427e815400a4059c16000b30152018405f801700ae1e5842283aa107a1e180d4078700360be800a083400aa0c5c18c8588002206e403b040102dc20ec0f783b7105a15d80168034004003e8002046e105020a4415031a⟩,
⟨20,0x36fdb21ce806641e40b805802a4110070,8,0x85812383e306ec08dc20a0414882a⟩,
⟨20,0x36fda6ece803c81c00b00548264110070,26,0x28d0498098417c429805370028178008481f90b74070407f001101f420ec41b8834063213242bb046e105020a4415031a⟩,
⟨27,0x6c8b4dd9d00c881840b0029,44,0x3004b0121033209f409143d2879f108621143c287860bec122c3e187c00f7a052c010000403f2070407f00fa107020f420081f307fa0c5c41d8780106e20d018c84c903ec00442bb046e105020a4415031a⟩,
⟨48,0xd9169b747c198050026412c094044021c05e029,16,0xf3e01bc4218845040c1e143c302c00660122c2408532000820ec41b8834⟩,
⟨73,0x1b22ce805201f00d104c82440c2029,14,0x42182450f0a17d8200883710680c64264846e105020a4415031a⟩,
⟨73,0x6f5f645a6ece802c00c2058,56,0x83e00d42fe832f0092115c1bc07ae0f4a00100e801be070012e03e303bb0aa41f343e1003004e413083038675097c146800d8224002820e81d503b70f0020dc41a031907fa100441881f302120c5c264857608dc20a041481f90b7407d80e080fe002203e8415031a⟩,
⟨20,0x3645a6ece802c00c2058,62,0x3d683780f46115c03d05fd10860cbc3bc083c0f0c17e04228049077615483e687c60f8400c0303867504e412f826103800a3412e000d82240028001008481f903a006f820081f307fa16e80e080fe01f420c418b883b0f0020e841b8834063213240fb00110aec11b8414082910540ea81db831a⟩,
⟨20,0x1b22d3767400c2058,48,0xaf00d7c228001802ae1e942d58242108a0cbc2f204310bf017d82f883820b32085417d839c00280edc416802d0068008000201f9107a10041fe85ba038203f807d083b106e20d018c84c903ec00442bb046e105020a4415031a⟩,
⟨27,0x69bb3a00f20788360192088,11,0x1200271859f0b3211b84140829105415d80fc8011⟩,
⟨20,0xd9169bb3a0061,24,0x65a0cbc2fb001b07400d201d380140f0020dc41a0319099207cc0fb0401076e11b84140829105415d8008831a⟩,
⟨48,0x1b22d3767401f2099,29,0x34c08301784294833209160f5037601f9002220e041e83f1095620c418b878007ec20dc41a0319099215d82370828105220a800a031a⟩,
⟨73,0x69bb3a00f80780384132060,13,0x5e507ae0fc441b8834063213242bb046e105020a4415031a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨48,0xd9169bb3a0099,34,0x2aa85db0e8c1f3424487bd0f7814a425c8599009200c01fb0780106e20d018c84ab09921bb02370828105215d808481f9038203f800880fa10540fc400a031a⟩,
⟨73,0x6c8b58fa6ece804601e20e1,33,0x4b7032e0b34027033206320fb81e405990dd815d808481f902c206f807f00fa002220e041e81810f00029000a000408dc20a0414882a00600ea81db831a⟩,
⟨83,0x6c8b58fa6ece803e01c20c0,50,0x1dd815407ca14b000b873d0b4a06780d1033209b40be825600ca06321bb04168576005a00c801a002001f407e40088838107a0fc40c087800e900e480520014000811b84140829105400c01d503b7084c01243cb08450f0c20ec220031a⟩,
⟨83,0x3645ac7d3767401f00e1,26,0x2e0215054610541f703ef00a61098024879f0f2c21143c30440107600102370828105220b42bb0014030200c0415031a⟩,
⟨85,0xdebebd347c0f8078032009202900c805801a005,6,0x12781a0005e01343cf8796⟩,
⟨85,0x6c8b4dd9d007c03c01c20c8,28,0x4620a54422805506680b7c002046e105020a40b081be01fc03e800883aa076e00500c08030105420cc1128834106e16400298576⟩,
⟨87,0x6eab645a6ece803e01e00e1,27,0xb8122041c0f0c00102370828105203e80fc801100280604018082a1066165c18986ec044a20d041b859000a615d802a831a⟩,
⟨85,0x3645a6ece803e01e00e1,35,0x1284129041f005e1e7c4228057090016782568055000811b8414082901f407e400883f100280604018082a0f1020cc2cb83130dd8089441a08370b20014c2bb031a⟩,
⟨83,0x1b22d3767401f00e1,50,0x398873b0df41374307827d04c400cc1b0830b0d5c15dc3f587cd0fc61abc2df87bf0f781eec25d02f80e0612e402a86090b2e0c4c41a083700a61bb016f800408dc20a04148576021207e40e0882a03b006f807f001101f40fc400a031a⟩,
⟨27,0x34dd9d007903c41b00c9,7,0x6c256846e105020a44150576⟩,
⟨85,0x1b22d3767401f00f1,51,0x11f021504ac04260ad016002c104480654166804d009c067819a001b087007e40e08161037c03f807d001107e206041f98392014600c0002046e105020a441503b70b2e15d818986ec0f2c21143c303f8106220cc41a083707ec014c00a031a⟩,
⟨83,0xd9169bb3a00f8,46,0x29d02c00a340654260804e03440ca0256043000cc01543cb0597062620cc42288340f0c20dc05183f807820fd802988440f101bb01db800408dc20a04148576021207e40b081be01fc03e80088014030200c0415031a⟩,
⟨85,0x1b22d4d69bb3a00f0,31,0x28c1e5819e0c88203819a02fe03e00fa80d906e207da0e782cb831310681bb01db800408dc20a0414857600220fc400a0181006020a8029831a⟩,
⟨46,0x1ac7d1f67401e005802480a403200d,7,0xb811f800408dc20a0414882a⟩,
⟨87,0x1ac7ce804001f20f207803841600a90488180092019,10,0x36e048d03461bb0256046e105020a44150655⟩,
⟨46,0x1b22d3767401e0049,32,0x42c015c112002e10620c5c1e6819e06a415d83c000a4000811b8414082907540edc0c283f6106e015400a0053037c03f800880fa030200c0415031a⟩,
⟨87,0x1b22d3767401e00b0,26,0x1990319025c0fb80a58576107020f402983f60e900e480520014000811b84140829105400c01d503b7106e0154017031a⟩,
⟨90,0x2000f907b03a01c20d80648318122088,4,0x103c1fd03ac852e⟩,
⟨90,0x6b1f539a6e08003e41c20d806b830012208702400a403200d,15,0x1e7c422802f0e56107c02d0515095a0cc818b8319000820ec12d831a⟩,
⟨46,0xd9169bb3a00f0,35,0xf341f7805a042a015c01707480724061405203f60f0020dc02a800408dc20a0414882d0aec06f807f001101f40ea81db8838107a0fc400a0181006020a8029831a⟩,
⟨20,0x6c8b4dd9d0,49,0x25a0448207008b07480f801ef40d587920f2c0e4825c818500920f2005203f6106e20c441a031706321c002cc802e00a6060401803f100280ea837603b7029615d8084802d006800102370828105220a80fc81be01fc004407d031a⟩,
⟨46,0xd3706401e20e10500244118087,2,0x25c8599⟩,
⟨48,0x1b23d63e9b82000e106c035c14009104380a403200d,23,0x20e002d0442047e093001707c0103e1d6420f802f062e140c12d8757000804243c3879f108a210412c031a⟩,
⟨73,0x1a9cd3704a01900c003880a4032005,5,0x5b066408dc18c831a⟩,
⟨83,0x6b1f4dd9d008003601ac0c1,13,0x6c80e9a0bf4371051108dc20a0414882a0aec1e1c00a031a⟩,
⟨46,0x6b1f4dd9d00708320052019,44,0xf9a155417207bc087a0544017023e08680cc80248109005a00c80e080fe032820e03a8882e063200bc18b8053006007e42bb01b204b01e1c1f88190002200102370828105220a83cf88451082005007d031a⟩,
⟨73,0xd3767402000f10740384192060,13,0x123079216640a581f900220fc4256857608dc20a0414882a⟩,
⟨45,0x358fa6ece80384052019,43,0x1f3c2aa82e4094210f40a8843e064e01242cf04ad005c107c017831700a600c04170576021200b4019000408dc20a041481f9038203f807d082a0f3e211442083f1032806c812c078700280640008831a⟩,
⟨27,0x1ac7d376740052019,33,0x3320036013841c0319064e06c405103f7079e0f001f9002d03280edc002046e105020a44150161037c03f807d0796108a210400a01b907e20640008831a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨45,0x358fa6ece80380190019,39,0x1380ca8332056020e0059866b01440fdc1d483f2076e00102370828105220a80b081be01fc03e83c38796108a210400a01b907e20c641120831062e0fb810b05760320004400d831a⟩,
⟨46,0xd91e7402000f207082c0152088,10,0x36e048d0cd61bb02370828105220a832a8787⟩,
⟨46,0x1ac7d3767401c2019,33,0x1240f801ab8364030f0efe1d5c3a6802e030a052c0df00fe01f40fc4256046e105020a44150655044820c418b83ee042c15d80c8001100361e1c00a031a⟩,
⟨27,0xd63e9bb3a0019,34,0xcd036e0e7610d02ce838009a20d482c1002d07ee0fc801704ac044820c441a031706320fb810b001b07e206402370828105220a82bb01f900221e1c00a031a⟩,
⟨45,0xd376740192099,16,0x65e100419685ea07a80d480fc80110f0e0050264857608dc20a0414882a⟩,
⟨46,0x6b1f4dd9d00700360150061,57,0x2eb02de09e81a5045406dc08f4139077c08ae01ec25f05fd0700146812c847f0a50166421a03fd076e001008481cf037c03f807d07b3108a210441a0319065e08904188317099215ec37607be0f8814dc255857608dc20a041485e40302006c4150787002807e4008831a⟩,
⟨46,0x358fa6ece803801b00a8,72,0x20e0d4c086036e051613041c0051a0a3a01c424102c001aa08bc11b84340f4c1e640b7823e0f300fdc1d483c007e4045c01707be0f881f0429b857b0dd80edc0a58109004000100fc811003a006f83cf87aa0f62211442084ab0b74070407f001101f4179041a0319005a0cbc3c38014044820c418b84c90302006c2bb046e105020a4415031a⟩,
⟨46,0x1ac7d3767401c00a8,41,0x380006a14a011f01de087a16642f685ee0be20fc41d3802e04480cbc376082e000807e43c387a5108a210400a04ab0b74070407f001101f420c418b84c90302006c2bb046e105020a4415031a⟩,
⟨47,0xd63e9bb3a00a9,30,0x21e81de0bda17b81f8848e098e10b417d02f10dd820b841684ab0aec11b841408290b74070407f001101f417900c0801b10541e1c00a031a⟩,
⟨27,0x6b1f4dd9d0,56,0xea20af041c020d0664035406b034c046e106029985e108681ef829487c40f8220382d605370b5c17c8200802e044800bc0168831062e0c642f205ba095613240c0801b0dd820b82bb0020000811b8414082903f2070407f001101f420a83c3879f108a210400a031a⟩,
⟨17,0x34dd9d0,28,0x64e10f811207000a220fb41f881f6030213244188313106620d041b801b0f0e005000880fa0aec1bb0002046e105020a4415031a⟩,
⟨20,0x33a00f007080a4032010,34,0x31023c06661014097008204520a8c02c8192049810d016f800408dc20a0414882a087e0e1c1db8751105c1e1c3cf87a5108a210441e8838106a00440dc8194⟩,
⟨20,0x33a00d80488180052019,37,0x5620bfc0f981ef04b9101416543e587c0103c206840f87590ef21d702d3801404b61bb02370828105220a841b0751105c1e1c41e8392070e20e041a83b7029616281fa8011⟩,
⟨27,0x69033a00f106c02440c0019,35,0x1b303e002cd0972041808480f9033c0ccc097021e0ef21d702370828105220a841b0387076e1d4441707870f2c2114420883d107020d40dc814b0b140fd40088014⟩,
⟨45,0x67401b00b004881c40c0019,43,0x20241f287be0c161cf425c036006de070408483390700038802880f9033c0230076033c069e0ccc097000408dc20a0414882a070e0edc3a8882e0f0e1e944228841107a20e041a81b9029616281fa8011⟩,
⟨46,0xce807801b00a00388180092019,33,0x3e50c161cf41b0036f03820ce41c000e200a2067804600ec06780d3c002046e105020a44150387076e1d4441707a5108a210441e8838106a06e41fa8011⟩,
⟨47,0x67403220d804881c40c0019,20,0x9c016783960333005c20243f907be0f7a11b8414082910541d4441c0835105c16281fa8011⟩,
⟨48,0xd2067f73a01f80db03a01b0036,19,0x1d9415987710d541adc35a06b0057e11b8414082910541d444170787107a20e041a8011⟩,
⟨73,0x33a019007e03401620a8050024411008003f81c405001e,27,0x158c107851b04da12f40e381cb037c20c8168050508dc20a0414882a0dd80b7c1c88450108220f41c38838106a00441db831a⟩,
⟨45,0x67401b00c905402440c0019,70,0xe9036f058c11bc20285630106083c0798023004002f80e8815e030a01240ca803008a011503af075f08ae0f8c404881e0fc41fcc3fa04a10944167839604ad0f021d44417078700960e1c1db80040f2c1ecc4228841037220c82c503f504480050151802d005e10d000d82d00a0a11b8414082910541bb016f883d107020d4008831a⟩,
⟨20,0x33a00d805402440c0019,52,0xb8612b815f873d08de06541b78325100e041808480e200c400b807c819e011803b01a78333005a00bc21a001b044800502c503f500080e1c1db8751105c1e1c3cb07a5108a210441e81b905a014142370828105220a841c083500221bb016f831a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨45,0x1a40ce803d81b00c805c02440c2019,38,0x2c9881406c020743bd809e0da208782280017085e10d004b8098011803b00db0333105c20d81c3878700fe06a81db800408dc20a0414882a03721e584228841107a20e041a8011⟩,
⟨46,0x34819fdce803c41b00c904e824406c028,14,0x1807e2099a138c10f046e105020a441507810e5820e041a8011⟩,
⟨47,0x1a40cfee7403f00d806482dc110036,18,0x25407710fc41ad0018046e105020a441507810ea220b83c3883d0e5820e041a8011⟩,
⟨73,0x1bab13307781c00df067033013c07c,4,0x89a115439d8612⟩,
⟨20,0x19d006c02a0122019,58,0x26f804903c612781be03be0fe6170c401881d103400bc21a002e0a2a1cb0256802d0d6e13bc358008a03b008900e081be00fe0b0402901aa011207d8200801400080e1c1db8751105c1e1c3cb07ae108a210441e81b905a014142370828105220a841c083500221bb016f831a⟩,
⟨45,0x19d006c032416e0a8044016006c019,36,0xfe6128040e8360005e0038112018601000e1c1db8796108a210441e82d00a0a1bb016f81f8004204a4002046e105020a441503f507fe00500dc872c107020d4008831a⟩,
⟨46,0x19d006c03341920b7054022006c019,59,0x9280a50224026000c03ae875e103c20803f103db0da81fd03f8049d0e3412803c083920f5c0b4028286ec05be0fd41ff872c0a2a0b0435806b70f0e1d4441701c100180e8402581f803720c7c0168387076e0084002046e105004a400a0829108a210441e8838106a0044415031a⟩,
⟨45,0xce803601920b7054022006c019,47,0x12883f98380103a02d4017810f0448013c035000b001c00b01b0002e037c00301d0831f005a012c1c383b70f1e1e584228841107a0b4028286ec05be07e00dc802102520050002046e105020a4415072c107020d4008831a⟩,
⟨46,0x19d007083601920b7054029806c025,39,0x170c15e881a0fcc1f8836886c50ee209f4204820e00d401b00358004108820d83c082d00a0a1bb016f872c0a2a1ac0277846e105020a441506b70f0e20f43a88838106a0044417031a⟩,
⟨47,0x33a01f9070836019a0c906002dc112036,32,0xc781c3c3470513057a0aac3f985c30fcc1f8840e881a103e1bb03c0872c0a2a13bc35b8787107a1d4441c0835002220b8258846e105020a4415071a⟩,
⟨45,0x67401b00c905b82a006c019,49,0xf30056020c204845005381dc43c181300d6800bc1b0000e005c12c401686b705be211041b0781070e0edc3a8882e0f0e1eb84228841107a14140fc0021025200102370828105220a81fa83ff002806e43960838106a0044160831a⟩,
⟨46,0x33f99d006c0324150019,44,0xc5a1dc434086310812099c041802b0e3400201b0031f001c0150035022405be211041b078700960e1c1db8796108a210441e81f8004204a4002046e105020a441503f507fe00500dc872c107020d4008831a⟩,
⟨45,0x33a00d806482a006c019,15,0xafc01682d00a0a11b84140829105420e041a80110dd80b7c017031a⟩,
⟨12,0xce8024006e019,25,0xc07420c7c0df00c7007c012c1c383b70f2c2114420883d107020d400881f803720084094800408dc20a0414882a⟩,
⟨12,0xce80360150019,58,0x40f035c0d76143c15f86820e6a1d701b0020f044810bc21a03bb005800ac08480800090055000b80f9033c0230199802d00180fd401083ff0252005041b0751105c1e1c0258387076e00103cb0845108220f40dc883205a014142370828105220a841c083500221bb016f831a⟩,
⟨12,0x6740150019,53,0x3590b2616901b0077b0c140eec04f021e021211400aa0017038210bc07400f901300230076005207fe01fc39181af066a0fc41d3800c05a0141437602df106c1e1c1c9004b070e0edc002046e105020a44150796108a210441e8838106a00440dc831a⟩,
⟨20,0x67401b2019,39,0x1b742488450043c12b004c03ff0ea60cd41f883b7000811b8414082910541d444170845108206e412c065508721e0421f82d00cb210d00dc000c0f0e20f441c083500221bb016f831a⟩,
⟨23,0x6740122019,42,0x4c033308a0138c36487da0922125c00d821e09580edc002046e105020a44150844106c1d4441708451082096032a84390f0210fc1680659086806e00060787107a20e041a80110dd80b7c00a031a⟩,
⟨12,0x33a0019,42,0x4184090056142407c865006661b30369865d0eb80fd41ff8129002e005021a04390caa06e000601b905be00102370828105220a821f8844106c1e041c383b70f0e2114420883d107020d4008831a⟩,
⟨20,0x19d008003a01c2011,57,0x67a041e1a202e1806b0acc186800500f40b8820682ff002a095412cc27b05d5037e120c3f307cb0fa21b2c2fe80040f020e481c383b7108a21040bd8751105c17903c3883d0be820c8168050509f011b84140829107020d437602df01d40cb800885de03020030415031a⟩,
⟨20,0xce803a01c2090,30,0x147034f0538050022a04340ebc1d7c3ae045700280cb82ef043f10821e1c41e850509f0060400606ec08dc20a041c0835002204a4414882a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨23,0x33a00f10740184092011,40,0xc0a1ce00df81c106c00034007006c0daa17f4202877b01c6114009f8097013002300750347105c0010237082810520e1c1db87a5108a21042f20787107a17d00c0800c105420e041a8011⟩,
⟨27,0xce804001d0090,45,0x6ef0c0202ac2dd05c0093e14c424f08010daa17c024606d40bf400103c0884107240e1c1db817b0bc817d028a84fb0f0e20f43a88838106a20b82580333002e17dc1fa801402520044237082810520604006082a⟩,
⟨20,0x67401d0090,36,0x9c816e80f380ab08a81dec3be045700360ccc00b81f40bee0fd400a000408dc20a01c383b7108205ec3a8882e0bc81e1c41e85f40302003041c0835002204a4414882a⟩,
⟨23,0x69bc2020e103881a00a0030,11,0xa3822a075e0ebe115c21f88410f0e20f441c0835⟩,
⟨27,0x674012007d,37,0x323050202b042207870f620a7028284f80302003037600df028010bc41b041f011800102370828070e0edc3d28845108220f407503330e58005041c0835002204a4414882a⟩,
⟨33,0x674016e090,53,0x81a0bc4170c0bd85f4013a10fc19280df011800101c383b70f4a211407500170538141427c046e10501bb00a003330e5804a4414842f106c107c30d01cb038407042eb0450003621042fb877700281e043c3883d030200304150751107020d4008882e⟩,
⟨20,0x33a0090,61,0x205057e0084192011402241014107006c00d60808112000b016c002807a002a03821758228001b01be0230075029c028017dc199842f0eee1cb020f80140252001041b0781070e0edc3c3878f0f401e944228841107a0b4028284f8030200302370828105220a841c083500221bb016f831a⟩,
⟨27,0xce803f41e00b6,49,0x63f0c84159823807560e30186825e86da0bfc1d782eb017b09f0179040f857b0dd81f403e4848a0f021f503e08488095617d03a8882e013a10d019705f70256052c00a0181001800102370828105220a821f8787107a20e041a8011⟩,
⟨33,0x19d008003f01c209c,34,0x30103d00b080e481c383b702f620082bd84010c3417f837607c9091412ac2370828105204ac0a580140f0217d00c0800c10541e1c41e8751107020d4008882e⟩,
⟨33,0xce803c016c09c,43,0x49034f875d0ebe00842b3061a097a17f80bd8751105c141427c04840bc8208c2bd86ec0fa01f243f2048a095611b841408290256052c00a07810be81e1c41e8838106a1ab82fb8181001820a8008801b⟩,
⟨45,0x67401d20e105902740fa071,52,0x5020a8c1ba033b0a340dbc25f046f0cde158430385b00c6e02b037607b1090817903c087c10f84122025585f40ea220b81a7809d087e1e1c204809c000811b84140829065c04ac0a58014108a21044220836107a20e041a80110b740604006082a⟩,
⟨27,0x67401e00b6,54,0x15182900686049022a075d08ae1d602fd85ef005a0084204809c08a0006c1a7832e086817dc0020844106c211442084840bc81e0440f88230af61e1c41e86ae0d4c1bb03e28488095617d0237082810521d4441c0835002220b8095814b00280604006082a⟩,
⟨27,0x33a00b6,33,0x78a0b521b2436b05280ef2006c35708360bc81220255846e105020a43a8882e0256052c40f88230af600502fa0787107a20e041a80110dd80604006082a⟩,
⟨33,0x33a00f1,36,0x13011401fa83330d9214a43bc84c8076e001041b08451082179024404ab08dc20a04148751105c04ac0a5881f0af600502fa0787107a20e041a80110dd80604006082a⟩,
⟨45,0x33a0266,43,0xa8c1410124090812ac2f2078108a81ae442084570ebc1d742f1009d08680cb8095814b000811b84140829087e006c3a8882e103e17dc01088230af600502fa0787107a20e041a80110dd80604006082a⟩,
⟨45,0x33a0030,67,0x1574107846f06c009b41b7828705240a003d8883205a0141427c02df090817903c0834f08ae104822a06b900ee0b04016879f015811403af05e2103e15ec4220836090c027421a032e0bee0084002043f0be81bb0255846e105020a435b801b0ea220b83c3812b029600500c0800c10542114420883d107020d4008831a⟩,
⟨12,0x19d0,57,0x36a06f20d801c0012608f80a8c0168412015811403af045708a8178824306b9013a0d3c19704340bee008435b801b103e1210245012b0af612ac0a580140be817900c0800c0f6221143c388410ea21e0441e8844107020d821f8835002200102370828105220b8376082a⟩,
⟨17,0x19fc,2,0x417800c⟩,
⟨20,0x1a6c,2,0x418000c⟩,
⟨27,0x1a3e,2,0x4188011⟩,
⟨33,0x1a9a,2,0x41a0014⟩,
⟨45,0x1ac6,2,0x41b8021⟩,
⟨46,0x1af2,2,0x41c802d⟩,
⟨47,0x1b20,2,0x41d802d⟩,
⟨48,0x1b4c,2,0x41f002f⟩,
⟨62,0x1ba8,2,0x41f802f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨73,0x1a9d0c805c01c20b0050024411008704001fc0fa07103701a0092031,52,0xb841110263027503021d440e50271033a0eac0ea83be04cc0ed0085855c0aba12f425f04c40984045425c05220b460d8019107aa06d409b4202884506f20c5c18c031501361e1c420833b0a24110841e836f107000141f8840108fc003000d831a⟩,
⟨73,0xc805c01c20b0050024411008704001fc0fa07103701a0092031,23,0x88c0d1023402fe0b7423b835f06d40de419d841406dc14482648316105820d4024840108fc0030010831a⟩,
⟨78,0x3755b22078032010e060,8,0x106a20e018b883d079c00b418d001b⟩,
⟨78,0x1baa078032010e060,2,0x270841⟩,
⟨79,0xce03f81c40de064,5,0x36e080c0dd82090021⟩,
⟨82,0xe105801c40d2049,8,0x62c1a581a78351083e10e018d000c⟩,
⟨73,0x19007082c0140091044021c10007f03e81c4092031,12,0x9e012404e00050f622114027043806a41004029047e⟩,
⟨79,0x70833810e04e,8,0x62c144841a836e06de0c680060021⟩,
⟨83,0xd3706401c20cd058028012208804381f00e2049,31,0x4c07603b40a2205fc3040475078411dc2d1800507e21e9442280520676013c23f082c09921c1437a031608a0013821c0352080200b4006031a⟩,
⟨85,0x1b22d3703f41d80e106702c014009804381fc0e2064026812406202c,48,0x77a042c224082004ea044c37887e704c20c0830d817f02da088c07680240120102007083221086101021d83cd08801e003d287aa108a013821c03520802014822a833b06ec013c41607050de80c58045800500180c68017802d⟩,
⟨85,0x34dc19007082c0140091044021c0fe07c03881b4092031,27,0x1b3418507730ee01b88288878700aa0da01af80530e0a1448264831607e211f8228004e08700d48200842104d20c68010800c⟩,
⟨87,0x36460fd07903841800b0044021c0e4028,8,0xdb6125021c821704301e1c18d000c⟩,
⟨73,0xc803841600a0048822010e08003f81c4092031,36,0x888121c16c82d505ba08c802b87830ebc0c543c385120f0220f441c043f106a01541bc83760676013c228004908fc0fc43d887b3108a013821c035208020148006031a⟩,
⟨85,0x34de0e1048021c0e2031,15,0x4f4094816d030013e00dc082b05380c542890838106a15cc006031a⟩,
⟨73,0x6401c20b0050022010e08003f81c4092031,41,0x60b07ca070039e835f00a202cc1a2033906fe0e001c303aa033806883c2878702d619602f3051210560a6414e831610580154024800507e21e58422804e08700d482008021005a00c018d000c⟩,
⟨90,0xe1050821c0e2031,12,0x3700a5808d02db0296015418b8315053c003000d831a⟩,
⟨97,0x69bc2000fd07082c01100870388140092031,24,0x4b81d4424383ab05aa0b5816e8232013a015c18a87870a241e0441e8838087e20d400283f108020168006031a⟩,
⟨100,0x3200e1058022010e07f0388124076031,32,0xa22004c031804f08fc0a740ce00ec02da0b5800283f10f4a2114029082c0bcc0c58030843608aa013821c035208020a6022b804900b400b4006031a⟩,
⟨83,0x3200e1058022010e07f0388168092031,58,0x7c03bb00401bb807084080808027c1af804f00a611f8046016b070c067000287a50f5221140290435053414482f3061c0de8210c3c284930fae0c283f6061b0ca81e003c38658044608d0032031600c210d822a804e08700d48200829808ae012402d002f0018008418d002d⟩,
⟨73,0x19007082c011008703f81c4092031,24,0x8fc0a640d0817400a6088c11a00640bcc0c584160061086c0a6022b804908aa013821c035208020168006031a⟩,
⟨83,0x34dc19007082c0110087038816c092031,14,0xd1022308fc08d014c817405ac100402d082c0bcc0c58006031a⟩,
⟨100,0x34dc0ff07083381600a9048822010e07102d0140092031,55,0x172028084ee088814ec13a862f064409842040404010a027c1dd835f07d00f84046075410860e183f587d702da05cc3c2878708ec0c2418501a20cb0195000283f10f2c1ea4422804e08700d48200805200b420b028905e60e0c0c58027800c005e0084016831a⟩,
⟨19,0x69b83200e105802441100870388140092031,29,0x5110026018c0b682340048088c032004f08fc00141f887a5108a014802d04540092013821c0352080220b02f3031600a600b4006031a⟩,
⟨19,0x34dc19007082c01100870388140092031,11,0x6700b5829d002610042f3031600a600b418d000c⟩,
⟨19,0x1a6e0c8038416008804381c4092031,22,0x1bf83e708fc1cf81b7033b0700004c3830512062c0fc402d04540092013821c03520802008418d000c⟩,
⟨83,0xd3788942000d806002801100870388140092031,13,0x29605aa1988245081c0f021e1c41e8838106a0c54006031a⟩,
⟨99,0x6a7429814806601f40e2068033813c092005,11,0x3e0010036a01c2022c1b003a101200c8819d8838⟩,
⟨19,0xc8038416008804381c4092031,34,0x1f105a307a4018c4040053080a027022800610ebe0cec3c3804f0a2420f423f083800aa20d400984540092016800283f10f4a1ea4422804e08700d482008052⟩,
⟨73,0x1a6f070833816008804381c40ce05e028013c092030,26,0x6d80240118015c1c3845006a80a0419b8374000a1e943d507b1108a013821c03520802014821f883d0f02144841c0835⟩,
⟨11,0x34de1e0070833819a0b0050022010e071028013c092030,52,0x6b40e48241838701060ec016d03570842041008480a003fc002c16682cc0ae6035c16085a3004808c01f300570e6c1140046809b00d810342028049077c0f8400283f10f3e2114027043806a4100421f883d0f02144841c0835002e014839d831a⟩,
⟨73,0xdebea741980710340194092005,7,0xe1c04f831b0f5220e00458360⟩,
⟨87,0x1a6f070833016008804381c409e049,24,0xae009022800e100c61014024808b06c000143d287a9108a013821c03520802014821f883d0f02144841c0835⟩,
⟨11,0xd3787801c20b0050022010e071028013c092030,19,0xeac1da075107b4186439e073d00160f841f88401062a144841c0835002e014802b831a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨87,0x69bc44a10007a03c01c20c8050022010e030,24,0xea21ad41d582bf02e805c80c90230042e1988245081c07e210043c08787107a0c542890838106a004418d000c⟩,
⟨97,0x290128034019c0a004902200c0052005,4,0x1be0830012006e⟩,
⟨11,0x34de19007082c014008804381c40a0049,40,0x932198c10b806108121014045804906c00f7c2b9847e06de002c40407c900ae0fc43cf87a5108a013821c03520802211041b0512013a1e1c002883d107020d421f80170026014818d000c⟩,
⟨99,0x6d4364610007903601800b0044021c0e4028,8,0xda6125c21c8218042e1e1c006031a⟩,
⟨11,0x1a6f0c8038416008804381c40a0049,54,0x40f05f901621afc27502d5064a103812e825e01be01840890115006802e801580b8041a0468012006e032408c003181f90016005c1f8878f0f3e1e94422804e08700d4820080520026211041b0781062a0c60289009d0f0e001441e8838106a10fc006031a⟩,
⟨100,0x1a6f0c8038416008804381c4092029,35,0x1f241ef805706fe112c374847e06820d0c08d02c1032408c01f8804e08700d482008013062a144804e8787000a20f441c043f02800d8019c836f0676002c41a831a⟩,
⟨11,0xd3786401c20b0044021c0e2049,28,0x30004a4278847e092e046821c81b80430085c032036f06760500005882b062a1e1c2890781107a211041c0836087e20d4006031a⟩,
⟨100,0xc8038416008804381c40a2049,44,0xc160f940e0073d00a202cc1c303aa0f0e1960111805b03000ed8094837f08fc0db81af812106760ce40a00380000a0fc43cb079f108a013821c03520802004c415882c0a24179818b000b005a0030010831a⟩,
⟨102,0x34dc2670f0038419e0cd05802800e205b,17,0x7c80fd00f7c16782c50d5c0b041f88401062c0b580de01c503ac20b0006031a⟩,
⟨56,0x3757a6e13f07801f00e106783341600a0038816c0a00490180050022008,38,0x229070505d01140192011404f60da8202026101ea02d8036006b01be00b001c008b06ae0198399000507e210043c787a50f521ecc4228052062c0b581d683ac06a80ec0006031a⟩,
⟨68,0xd64053019805c0250124022005,3,0x1101af8021⟩,
⟨102,0xdd5e9b83800e105802a4140071034016c0a0030,21,0x454051e1c1822801ba0c401ec4422882c0ca8210c3c287870cb00c580eb01c5005e003018d002d⟩,
⟨56,0x3200e105802a414008804381c4092019,47,0xa201b8070608ae00e01f0080a0f8e1fb03f587e700cc1cc80220129037811f81db0354038a07581d601a2033803b0025000507e21ea4422804e08700d482008052002620b028900640f001e1c32c0316001600b4006031a⟩,
⟨102,0x1bab08083e01c20c103881a00a0030,11,0x10482020454051a0a28383070508ae1ec4422800c⟩,
⟨107,0x34dc17007c02000fe0710340140074030,8,0x4d60984202027c08240a34146000c⟩,
⟨113,0x67f83500f805c02c015208804381c40da066,13,0x62e0a76099827f026b081e101042187850f0e0030017802d⟩,
⟨113,0x1babd3767f84601fc0fb06a03340fe07483841ae0b0054822010e0710340140074030,37,0x6ad09f813f428085ff0c1c14ec37886ee0c5e1020209840a00e21084145842200d61bd0228028f08a80fc420087b1108a195042187850f0e019832c0316005e003018d002d⟩,
⟨56,0x19007082c01520a0044021c0e2049,71,0x16c02dc86a50ac413f42ab853b0edc1db0317040804cc099004f808507760d7c1f403e10ea801c440508240f8e1fb03f587e80fce20603eb817d06140bd40460392106405cc1c302d102e805fc0b68038000a0fc43cb07a9108a20b028905e60ca8210c3c2878700cc196003203160016004c029004e08700d48200802f0018008418d002d⟩,
⟨56,0xc803841600a9044021c0e2049,12,0x3380ed40c10038080220b018b000b00c800b4006031a⟩,
⟨97,0x1b4e0a404a015009803401900b405002480c0052005,7,0x2300308385080e2100016802f⟩,
⟨113,0x1f20f007083201820b805802a0140087,8,0x10180c2832203cd0e081a58200831a⟩,
⟨11,0x6401c20b0044021c0e2049,58,0x2ab84210cf018cc35401fe05720ae008487e80fc00184277825b001402300be830a108605cc1c280660f0a1e1c03882cd059808340ba0182057c034c012006e00b608b40350223007001902f303161058002c00980520f4a1e7c3cb0845009c10e0200800506a4003018d002d⟩,
⟨19,0x3645af40c803e01c20c1058028010e07002b0124052014,11,0x42425c8428001210983c2806a00480014220002d⟩,
⟨56,0x2250c803c81c20c105802a01400870380168092029,14,0x38003cd0026012c1d503850150144400283f108020d482f3002d⟩,
⟨56,0x2250c803841820b805802a01400870380168092029,11,0x1c103b206d90f001dcc3b8003810380fc4200802d⟩,
⟨56,0xc803841820b805802a01400870380168092029,6,0x3884300d2200e01a9002f⟩,
⟨56,0x1a6e0c803841600a804381c0092018,18,0x9804b07540e641c287870dc400e00ba0182000a20b02f30316044600b4006031a⟩,
⟨19,0x34dc19007c03841600a8050022010e049,28,0x37613300e281d607680ea823a80130a48169c3818428073210c03c287871058179818b0223009400e00058005005a00bc006031a⟩,
⟨19,0x1a6e0c803841600a8050022010e049,10,0x38000710dc4004c1f8840106a40c58006031a⟩,
⟨19,0xd3706401c20b0054022010e049,23,0xf3421800d00ae804dc16e0586025a004c0ca0038004801a81118401000a0d48005882c062c00bc006031a⟩,
⟨19,0x69b83200e1058022010e049,13,0x50a0e0610c03c287870cb0004c18b000b001800bc016831a⟩,
⟨100,0xc803841600a0048822010e049,38,0x266067407680b401c382ed05a8002808484bd097c12e4292039d062a2114420806a0048018c3ae043400161e1c2890781107a20e041a8844106c10fc00983f108020014006031a⟩,
⟨118,0xd3784001d00e10500240110087034016c074029,23,0x120c0ba06bc0d600644020813602520ed800283f108021e1c18a8512108a210441e8838106a15cc006031a⟩,
⟨125,0x1a9dcd207801e20e10500260120055012006001a008,16,0x7b205a41b0002a001c04a40c0000507e2100442288410eb81e1c41e8838⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨118,0x69bc1e20e807082801200880438124074029,37,0x10204bc064402c807d091220283e3081e103e1d6412d800a0ea20e1c1d5807607e210043ae078710560c54289079f108a210441e8838106a01a812803520048001418d000c⟩,
⟨100,0x6401c20b0050022010e049,45,0x7650e6e1a5034d83e410341cd43ac836004b600383a8812907560b5016f02d600ec15cc032039d085e0c54422884100d40090031875c0868002c3c385120f0220f441c0835108820d821f801307e21004002831a⟩,
⟨125,0x11806002a00aa0490100064028008,4,0x18806780cc000c⟩,
⟨127,0x34de10007403841800a10480168092029,40,0x80a0820041825e005601b80b6811a02d401f42ee87cb103e1d6412d800a00961d441c383ab07e210043c383150f2c1e7c4228841107a20e041a825800d409401a90024000a07e418d000c⟩,
⟨128,0x69bc1c20c005081a00b6029,11,0x64409b0168023e0ecc0e281d605ac0c54006031a⟩,
⟨11,0x3200e1058022010e049,36,0x23401f40a5804b00fe0e1c04001f900c80090128025800c61e583ae0845062a10bc21a0787108214483c0883d108820e041b043f106a004c005800507e210041a9031a⟩,
⟨19,0x3841800a104c0168092029,33,0x4050410020c12f006e005604d80b6811a00fa0020012025000d409601a901f9062a1e583cf8845108220f4025808c070e20e041a8317000a0c68006001b⟩,
⟨100,0x3500c0058022010e028,16,0x92e10e410c0217087e211041b07810f0e20f441c0835062e003018d001b⟩,
⟨125,0x1c20b0050822010e049,15,0x200009825000c80c5c2ee862606a41f1c3dd87d70f7a002c00d831a⟩,
⟨41,0x708300160088043816c092029,44,0xd780afc3ae0029085e10d0081029604bc064402c804a02e81e7c24508450f0e21043c0883d10700b401280836106a0bb418b8315000a0fc420083520f7a1f00005807d05ac0e301cb82580022003018d001b⟩,
⟨127,0xd3707c03800e807083041600a0034016c052008,31,0xc0c38185a7086009c011a823400b203603cf884510861e183c287870d2c001416881bc03ac071416b019402e820b02f3031a005e0044006002d⟩,
⟨130,0x19107903a41c20c105d028010e06802480e8052019,38,0x130810200b20360004079f011621141af87860b0815d03bb070310860f2c1e603f108020d483e007c70f7620303de825800d4009041a88380a2401280028194001800bc010802d⟩,
⟨127,0x3220e106082c0140087034016c092029,29,0x7000ec819103b98770010401fc1f8840106a420303de87eb102a1efc16b0258004800140de01d6038a05d04160835107014482f3002d⟩,
⟨41,0x384160088043816c092029,12,0xd2c0d4020f807f106a20e0289002904b0002c03e800c⟩,
⟨41,0x1c20b0044021c0b6049,57,0x27405120d0413082e7058209b420202c50f6611501dc809c086621143830457088e1140334041f0f0c1e143c381ba0c360bdc32c06540378088c4160835107014480320029076007140eb03ac075a0b58200800510401eec3eb87bd0fd61efc005807d001800bc016831a⟩,
⟨130,0x1c20b0044021c092028,53,0x5b80b621580353055909fa19bc344853b0a7a1db83b6062f081002701c9042c108a210c1c3078005ee11403c307850f0e1e2030f061b0cb019501118835107017982890064000a1eec3de07be0f801f5c3de87eb0f7e002c03e8029001800bc016831a⟩,
⟨137,0x114088443a1e80e003e01d20e106403041600a8050022010e05a,27,0x11c438b874a06080f4c1f384750dd0169c1858396072415d038183aa070a0e643c006450f0e0fc420087c71012179818d002d⟩,
⟨113,0x7c83841900c105802a0140087,5,0x710e001b881f88401⟩,
⟨138,0x4581b60cd03d81c20c105c02c014008c04381c4092029,42,0x1bc8421068410482ac863108a819e0379870608ae0aa018202be058201dc20404040138114030f0620000a1fac20d88351070144842187850f0e1e7c3d888450f0c01c412c035200180c68017802d⟩,
⟨138,0x22c0db06681ec0e106082c01400870388154092029,32,0x10e101015282d200ee08d015f00d80d5e0b34045041b106a20e028908430f0a1e1c3cf8109001421143c3007104b00d48012006a000a0030017802d⟩,
⟨137,0x1c20c1058022010e049,54,0x182060f0dd01d281818475061612e82d38703085010c0045010904b600281cb0392108a0ea81c283990f0002243c307850f0e01c42f303f108020d483de07be0fbc1f1c3f187bb10181ef43f588150f7e002c03e802904b001a80120082000a0c68017802d⟩,
⟨138,0x8c03f00f907883841ae029,4,0x4b41d701f88401⟩,
⟨83,0x2000e1058022010e049,34,0x1a082da0d5c014c14b06b500ae0fc4200835200fa096004e843401141d441d58029010420703de87c0001600143c3883d107020d421f83170112003018d001b⟩,
⟨11,0xe1058022010e049,45,0x29605aa0a081a182c100ee101404e045008a81d743af075f08ae014c21a008a0f3e2114244878710821d4441e8838106a0c5c18a808904b002081d5802900fa20703e188200f801ef43dd800b000a003000d831a⟩,
⟨41,0x8083e41e00e106b821c092030,45,0x65f0cc6207810b85c80d6e13bc11685170e7a102435702c106de02701a1033b08a0115000b875e0ebe0fc43cf8845009c211041b034f013a10d0002883d107020d421f8317079a1d5c200835206340030016801b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨83,0x3f012808003e41e00e106b8300092030,24,0x2e417e415f819204b608ac10b86b50cc40fc4200834f013a10d0002883d107020d421f831706340044006001b⟩,
⟨87,0x7c83c01c20d7054022010e049,45,0x208081c09c0158868b057213bc15f820d02e411c8037019204b608ac3218572042e00141f8834f086820f441c0835062e1f183f107dd103e014c01483cd0eae1e7c422804e06a41004151800b00220c68006001b⟩,
⟨87,0x3e41e00e106b822010e049,63,0x19f422805bc0b700a042d9827b081c1d94353867c042213f827e86400a7800e80258140070e20c8094817402fe05c80c001700370177c334865504b0015c41207da1036206840f805300520d3c21a083d107020d44158317062a0f343ab874b000a0a8c005879f0f62211402703520802003018d001b⟩,
⟨125,0x69bf3740ba054821c0e205b,3,0x5d027c01b8⟩,
⟨130,0x11883e41e00d806b0300162087,19,0x15ec177057200fa0bb41c903ab08681d243a8883d107020d418b831507381f7418d001b⟩,
⟨137,0xfc83e41e00e106b02c410e049,47,0x1bc8144867e0d6219d8350034305640af8160822b084a089c41a84190d521dfc3bf077d0ee61dc021f062210700f341f686e20e081898289008210481fb03e587e21036206840f83f105461e7c422804e06a41004006002d⟩,
⟨155,0x7e01f20f00708320182087,7,0x1b601e686e20e080fc4200802d⟩,
⟨87,0x1f20f0070822010e049,54,0x2d4057207aa1f701448448002e122835c834102e80afc1608080032408ac10b807d05a00bb41d802d6069e0e481d584340e921d443c0883d10701d40411880b106a020818b83150136022402b879f108a01381f8840106a40a8c1ce000b00220c68006001b⟩,
⟨160,0x1f20e106b022010e049,30,0x3b008004a00888328883205a00b3817682d607240eac3a4875106a40e700058779107a20e041a8836062e1c0002b83f10802003018d001b⟩,
⟨118,0x7c8384140090044021c092029,32,0x2da01d824483150140064436582cd01ae09401a90024000a0a8c005879f108a21043ae0779107a20d83c08838106a0c5c380005707e2100418d001b⟩,
⟨19,0x3340e10600284092029,8,0x100004c2ee8250062e0d4818d001b⟩,
⟨118,0x1f20e1044021c092029,39,0x16540bf80760912004c3e586cb1034207c166875901ae0644128025b004800141a902a300161d7018a87810ef220d83cf8845108220f441c0835062e1c0002b83f10802028018d001b⟩,
⟨87,0xf9070822010e049,24,0xcde15cc40d06490c901634330021700ec1de441e8838106c20d418b87000eb8015c1f8840100160c68006001b⟩,
⟨118,0xd3703041620a9,4,0xae61630326000c⟩,
⟨11,0x70822010e049,86,0x2b480b20f741cf01ad03e60aac0f440ec0736064a09f4210845002d205a01af80df010207f804e040d005600a8084800e09de02301c9006100cc0024094817307540e0c1a202cc02b208340c0016d02e805e40c102be01b001b802d822e004801a8111807606a210c02f306a210560c5841608350f4a1e7c3cb0838108a210c41e87860f0a1e1c02b839c0546002c1a9000507e21004010802d00600030017831a⟩,
⟨42,0x1a6e08003e01c20d006682e81620ae05002600e20680148060022008,38,0x1f3055602d21cd80150450001007fc0478404041019f82b182700ce40fc4200882b01aa0564069879f108a1e18035000505460e0c0ba078707380b440b6882c00180044016802f⟩,
⟨87,0xf80708304162090044021c052008,53,0x7ca07c002c0059056f00541c681af800e02741454277812902e60e0c10682be030005d00c100d501ac017c3cf8796108a1e0021802530f0c1e143c383f108021798199000b105620b041a88380a2401a800285730ae80a8c1ce0021005a00300178014⟩,
⟨128,0x34dc1b6094030417c0b2053027c10e06801d00c0052008,6,0x27602a701b20358008800c⟩,
⟨128,0xd3706d81f80c105f02c814c09f04e026012008703400f006002e0148060010005,15,0x1a0214844f108a1e6c3cf808004c205a40b6882b105815d001f000c⟩,
⟨57,0x19ba10482400fa07101e00e006002d0148078028005,8,0x25200e40de826d00d00544035002d⟩,
⟨57,0x1a6e0db03f01820be05e82a014c09f04c024010e06802b00c005c005,31,0xe440a78381054a0b5813200390852113c422879d0f361e683cf805c0328020003502230ae803c017206a800981824415882c03b000b4006003e⟩,
⟨104,0x1bd7d9101f40ac03c01d80e0048005,5,0x6907060a9416b002d⟩,
⟨128,0x6c884421e008003d01c20cd064828013e094,6,0x1ee85b50e340fc4200802d⟩,
⟨57,0xf907083241820b105782a0120087,52,0x32801a00b6826401080d7c0400450108a094440d87800da4093420f80390bfc18242e006f505c8188c18686410d1609f42f3082c00d4088c41a88380a2400142b9857405460e7036183f108021f883f606260f961b1c38206e200180084016831a⟩,
⟨128,0x34dc1e009404001c20c906082fc14009f01800b0052008,19,0xb681308449040c1cec066871c04760f9c1f082be0d5c185c30a83f1080201a8002800c⟩,
⟨60,0x1bd7cdd026012004d02200ec048005,4,0x7804a40b682de⟩,
⟨88,0x34dc231094035c18c08e044021c06002f0148064010005,9,0xb209de083415f00cd00b00650035000c⟩,
⟨60,0x7083041620a8048022010e069,66,0x70129070606000ba005804c200f02b4871c0640150c2a105150e900d7c2aa83d80bfc02003cf884504a21e0036a024d083e01a8002857405460e7036183f108021f3c3dd030d0d121fb031307cb0d8e1b88382026e0ac619c801c805701e020ac41605e604460cc80058835107014482b9802d0018008400a031a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨88,0xdeb878033410007083241820bf048021c0d005601800b0052008,29,0x51107080294007035f07b004a41d585fe030005d0040005c0f3e0fc420085e6105620b041a88380a2401a800285730ae818980168021⟩,
⟨16,0x37540f90708304120088043815807c03001780a4030008,45,0x10a041000400870279080e0d7c027840d0e341c7024f85430d8414541cb012907540e0c0c00174000a1798415882c106a21042148574108620f036a072b066420e0289000b0dc41c101f88401005e00840168014⟩,
⟨132,0xd64082439019a08804001d00e10648280120087038813406002f0120050022008,14,0x38e051306dc0c800870006016c00b00a3800507e210042b98021⟩,
⟨49,0x3755ac810484402000f907082e0140090044021c0e205602680f807003001780a4028008,39,0x2ec0888407009e103438e01bd093e150c01886c20a2a00181cb008e07540e0c1db0129010820b041a806a000a1f2c3638841108620f036a072b066420e000583f1080200bc0168014⟩,
⟨132,0xd91078039019a08003a01c20cd06482e8140087,8,0xbfc0f7428c03d80e340fc4200802d⟩,
⟨6,0xdd56b202000f9070835c1700a0048022010e071034015807c03001600a4032008,41,0x12905bc00b0130000600621e703cd80d100b80650025082c106a01a8002844106be021042087cb0d8e1b0c2b983200a841b50206849f0a2a1cac36103321070002c1f88401005a00500178021⟩,
⟨16,0x37540f90708304120088043815807c03001600a4030008,9,0x261002005b42f3082c106a20e0289000c⟩,
⟨6,0x3841820b10540240110087,59,0x98416b003107541e381cb079e0f36001802e0194009400401af80840da81cac2148841108a016001e02ec04dc0c343390689007218983f607cb0d861b1c371070400ae0e70151800507e21004199000b044615cc2ba00f0105620b041a88380a241798006002d004200bc18d0014⟩,
⟨16,0xf907083241820b0,13,0x3120d9a1fb03e587260e4a1b1c34b06e20e080fc4200831a⟩,
⟨6,0x1c20c10540240110087,52,0xf8e0f803f3871a060a05f41af813a001c04a41c182be030005d00c102cd01ac0170069879f046c21141cc87800860094c3c307870020001807805740ae60fc420085e60664002c415882c00d4088c41a88380a24001418d0021005a00300178014⟩,
⟨49,0x10007c03841820b805802a0110087,43,0x1a011a02e408a001800ca0430060e18800be84a1078e160430e86e807ce0bbc23b03f1080201a81118835000a16182cf0006066420e0289000b0f000e643c385e60f3e21143c3000c005e0c680168014⟩,
⟨60,0xd3703e01820b104c0244052005,11,0x17c0bc86a205461e143c3879f108a1e18017802d⟩,
⟨87,0x6f5f6f9b22d3703c00fa07102b00a4032005,9,0x6805a408d002f819400d41e7c006002f⟩,
⟨104,0x4041f00e106082a0110087,43,0x10200ff871306401500270051502e61fc80ba017800ae114021802530e0a1c0c1f88401105801a82cf033200160e6442187850f0e1e584228786007800181118835107014482f30005005e00b40060014⟩,
⟨49,0x1f00e106082a0110087,42,0x238851507a61d283a4060d0bfc1f1c3df07bc0f760f9c1f303c608f611e037406af05de11d4018806800781e003c3800507e210042f30223106a16182cf0006066420e0289000b005a0c6800a000c⟩,
⟨6,0xe106082a0110087,17,0x6220fd8165036380100dc41c100188586000c20d419908380a24002c0060014⟩,
⟨6,0x708304110087,76,0x5920c442e3826409de145416b8085072c0d94047039107540e0c35702c105320f0c142837608a811401af804f0e7610c0383070508ae1d0838d071c07000c98187031209481f1c05487da0fae1f603ea87b20f621ea43cb05070c94211442187800f0c1e143c380760cb0195032d8006066420d441c05e60a2400141f8840100160c68006002d004200bc00a001b⟩,
⟨49,0x10107082a4110087,63,0xdc0099045104ee1934108820d02520a4c29e02bf0d5c10140b802a30c5e126c20685080656127028a83920ea20e1c1d5817f030005d00b901b80caa09601f8840110560c5442208360bd61cb0199800b0f02211422b84340eb811503af84500ebc1e1c420883d107020d418b80060018004418d001b⟩,
⟨60,0x1010708240110087,44,0xeba20800a501290fe00b040c001720946035802e8293004a08e400283f1080220ac18a843f0bd61cb0199800b0f3e211442084570ebe1d781248217006210d03ae0787107a20e041a8317000c0c68006001b⟩,
⟨104,0x34800f6070835c1740a0048822010e036,27,0x1d943b885000d68022015f80050f0e20f43f9881e0fe813842cf03f108021cb041c08350a2a0ccc18b80060016004418d001b⟩,
⟨116,0x6b241e007d01b80c0052005,2,0x11d8074⟩,
⟨49,0x101070822010e030,43,0x1d0034025b010404680bc017f02e401740028315087e17ac3cf884508681d70228075e0f0e210441e82170062052c25087810fe413842cf03f1080200f03960333001620e041a8317000c0c6800d800c⟩,
⟨49,0x808384110087,25,0x52600b40a5c15180310fe01294270859e007810d03ae03f108021cb0199800b0f0e20f441c0835062e001818d001b⟩,
⟨60,0x69bc2000e1064821c0e2031,13,0x7590544160c02a805a05460fc4200872c0f0e20f441c0835⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨90,0xf00708244110087,38,0x41025702f01d6402e881e042e1fc83fa04a10cb413842cf000507e2100418a843f0bd61cb03c087870f3e2114420803c086820f441c083500620ccc0058317000c0c68006001b⟩,
⟨104,0x1f808003a01c20c004c02400e2030,27,0xafc06b0172004a017412482170d74198800283f1080220ac18a843f0f0e1e7c4228841107a20e041a831700220c68006001b⟩,
⟨116,0x3757a4007c83dc1ae0a7043813c060011,12,0x4ee04cc10882bf08a81d6035b825b108a08340060011⟩,
⟨116,0xf007082c4110087,62,0x3a085c60cfa13b804300740c8004a429e03a8030005c831b0360065601f40dc06550a84127828a874b0ae40208002882b062a211041b08410f0e15cc40d07da0fba207c412081b0700013c38e04a20fe62074034005a007810d041e80310bd60fc4200872c107020d41998317000c002c18d001b⟩,
⟨37,0x780384110087,41,0xe02520e1c0c0017406c0009402e806a0940019003a07f30fb4207440f806800b400f021a000507e210044158315087e17ac396033300161e7c4228841107a20e041a8317000c00c418d001b⟩,
⟨60,0x70822010e010,40,0xa4a047c0900129078a12943f803b607561d4418a82ed07241d2412b8759103c1fd0251871e07e2100439605eb042e19740128333001600c43c3883d073a20e041a8317000c0c6800d800c⟩,
⟨6,0x384110087,40,0x8204d801e02ed05ac0e481d587490ea2095c3ac86b0103c1b503fa02170946197438f0025006221143c38841073a20f439605eb10700ccc41a8317000c002c00283f10802003018d001b⟩,
⟨11,0xd3783c41c2086,27,0x1d441d58257042e0ed83ac8463062a17ec3ae07000ef21e1c3c0883d107020d841a83f1080211b4414046e103c11b018d000c⟩,
⟨37,0x3c41c2088,40,0xe7a0e5822e83c407540e642b8056e06160c383c385240e061a882ba07000c4e17981db03161058002c1f8840108d420a023707eb08d81eec23407b908d21f282358006005a0c6800d800c⟩,
⟨49,0x1b7cd3704a01e00a804301c4032005,5,0x5f0536088c017800c⟩,
⟨60,0x1a6e11204001520a0,6,0x18500760ca80c5818d000c⟩,
⟨90,0x3539a6e09404001e00a804301c4032005,13,0x6c70dc40cc83c2005b006211b418b022305360050006031a⟩,
⟨100,0x6eab5382300fc04001ec0d806082a00aa019,10,0xcf0332073e1b1c3ac86e20f0c0050006002f⟩,
⟨100,0x3645a6e08003c01c2086,39,0x170151841f06141d64371043000b41e7c422806404b61d201c90838070c20f400283f1080211b440f046c076c060041585e6044600f03138316105011b8416046a063400bc016800c⟩,
⟨100,0x1a6e08003c01c2086,29,0x41f00b81b403cf829b0dc4119c42284340f0e21040320223007800141f8840108d411b43138180105620b02f30316105011b8006031a⟩,
⟨100,0x69b81c2088,48,0x18206540de82c100a206781a180ec03380cc417b80310f3e1e5842283860f1410c03c307850f0e1c18382870400c801280c006270bcc0ed841586eb062c20b02008005105011b83ec882208d80018012802d00280c68006002f⟩,
⟨104,0x1a6f05482180e2060,5,0x175037020f441c0835⟩,
⟨116,0x708300110018,23,0x14e40bb031508d61e0421b818307e220a02370068086820f441c0835004a0190200881e08d80018016831a⟩,
⟨116,0x384110018,31,0x1ad414a00b40ea220ac1d5872c02d806001d7870707d6179803a000507e220a0237081e08d81e1c0340434107a20e041a802500c80018200802d⟩,
⟨5,0x1c2088,41,0x21d023c016c151804806660c280d6872c0dc41c1c1f58626075e06dc0dc807400d01e7c21b884508681e1c420883d107020d403200250f9420a0235046b08dc00181f8800508020c68016800c⟩,
⟨6,0x35939ba0788304150091,10,0x414058708dc117c28286e20e121a883c3883d⟩,
⟨37,0x3593a6f08003c41d00b804c022010e059,10,0x2cf84a30da80e8c1d38787107a0ffc1fb8005⟩,
⟨91,0x1ac90e403c41d00d80648244110087,2,0x2cf84a3⟩,
⟨100,0x6b274de10007883a01b00ba05c024411008702c00a4042008,22,0x23e05a40240007c12800cc00b61b5036786d00eb61e041fb80050f0e052c3d28845108220f400201f9⟩,
⟨37,0x6b274de10007883a017008804380e0052019,31,0xdc01ab01640674006000b03b000f0094006603350e46019003f004d00a800943ad878707fe0fdc00281b90f2c1e7c3d28845108220f40758004⟩,
⟨100,0x1ac9d3789981c00d901c00a4032005,20,0x6e00d5819d0018076001e012800cc00a80cd439183a707ee1e1c3cb07a5108a210441e80eb⟩,
⟨116,0x69bc29012808c04001e40f1074032011008703080e0052019,22,0x34c83b106de0a8c19d00cc03f2169002e007800a8007c128033307461d6c00283ff037220d40758004⟩,
⟨37,0x359210007883a018008804380e0052019,53,0x6030c081dbc2db876a0d24137034e069d07620bb4090039207561d243a882570eb2205440f08000fe81fc43f8005b09c6167c03a00640d5c1ac037205bf004a1d6c3c0839d0f0e052c1ff83f7000a06e43cb079f0f4a2114420883d062e001018d001b⟩,
⟨100,0x375610107c83c418005c02d80a4032005,17,0x25e04d2016402e03b907700ec01d682d60f3e211418b84570ef60c68006001b⟩,
⟨116,0x10e86401e20c905d0280122088,2,0x2ca8525⟩,
⟨116,0x3593a6f07883a01920ba0500244110087,8,0xe81fc0252805b0b3e1c8c3c3883d⟩,
⟨37,0x1ac907883a018008804380e0052019,26,0x66007403f201f802a01ac00c80ee8228077b004a00103ad878707fe0fdc00281b90f2c2114420883d062e03ac18d001b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨37,0xd6482a0110019,24,0x76c06a841400e908dc00940758198042e0018217843403660ffc21d03f708841e0441e875b000a06e4006031a⟩,
⟨130,0xd3766e81e208603080e0032008,19,0x1e58064084503501e183120587076c1ba841401f108d411b82ba0316005a00bc006031a⟩,
⟨134,0x353997707882e815006102c0080032005,22,0x199059a068c02a83bc0786108221143cb00c801d6065011184380ae80c5841a8014005a0030017831a⟩,
⟨134,0x6a7337597707882a00c2019,17,0x70007480e9c04306ea03ea06e418b0004010406500758223106a00b4006031a⟩,
⟨136,0x6a701e20880308164052019,27,0x4701d881c503ac06242cf81a80f0e0cc8380019f031e0e9c351014b0ae80c58041019401d620d43ad8005005a0050006031a⟩,
⟨160,0xf207883601920c105d0280110087,5,0x47809c6167c2ba06a2⟩,
⟨9,0x1a9c07c03c41c00c805401840b0019,48,0x67402401b8023c06ac10101d8008d0754002000480fc02c8006000b005900b80cc820d8438029615d018b004a00d40e643c381b90f3e1e94026818400241e584228786000802083ad80eb0328088c41a800c005a0c6800a002f⟩,
⟨162,0x3757a6ed2007c03800f1074034014007a02e00e806202e,12,0x7721c2822b830304d209c013086a2062c0c68008800c⟩,
⟨163,0x6eac2020f1060816c06202f,8,0x8a809d838584570f6621141d683b0⟩,
⟨162,0x6eaf6f9a6ed2007c03800f106482800b6031,25,0x73b0d3011243b406820d5c19ec34e02cf0146099813400a20d441c9c2cf8574062c0b581d603b0106400bc006031a⟩,
⟨162,0x6eaf6f9ac807883241740a0044021c0c205b01c00a402e008,42,0x86835604160db839d8270098212f808a80ae0a2c103c0b2020d01a4033405102d107600b58002806a0008210c3cf87aa108a059c23c881608f0167c2ba06a2062c20d441c0021002200bc006031a⟩,
⟨162,0x1f00f105402200c2019,56,0xd0e0c0c25c070a0212114000401570640150438b039607540e0c05108160fe411e023e04790140167c393800903f2013403f00120f2c21141cc87800f0c1e143c381b90ae81a8818b004a00d40010041019401d61d6c0028088044620d441c0025063400b4006002f⟩,
⟨163,0xd3704602000f106802e01400880308160052019,19,0x6e823c818400fc030400901b90ae81a8818b004a000802080ca00eb0eb60014006031a⟩,
⟨164,0x3755a9c07c8364150058,10,0x1990722068c210418b0835002800b4006031a⟩,
⟨168,0x1babd9107e01f20f107402e013006102d0158092005,6,0x364839601280ea81c1802d⟩,
⟨29,0x1e20a805002200c2019,65,0xcf0218098408a8354075a0b5828d00a80066042400407bf01161dd4281801d0fd60db81af85d2066406e82d305a40b3e0e00051881c0ff80c280dc85740d4401a838486e20f3e1e943d500c1009406100090796108a0290380031601440010041075b000a03ac0ca0088044620d441c00250018008400a031a⟩,
⟨29,0xf105402200c2019,22,0xfc801d00241e5842280a40e000288044000401041d6c002831601d60650111883510700094006031a⟩,
⟨29,0x7882a0110019,12,0xe000fd01f8801d000a0c5841a8838004a00b4006031a⟩,
⟨51,0x6a701f20f007002a00c0019,12,0xf3e211402d0434108206c80d883f6000620d4016801b⟩,
⟨90,0x1b22d3766e823008603080e0032008,7,0x6a41db00c8105007c4237002d⟩,
⟨130,0x35380f9078022010e07003081640ac019,35,0xec4250838003ca115c2ca059a023806f021701c503ac0eb41c983a20352063c1d3875b000a0c5841a814b07fe06e43c004340f5c2114219000c005a00bc00a031a⟩,
⟨22,0xd4e058025010107c83c81e00ba050022010e06102d80a4032017,28,0x2c059011f834006641b9c253082307620e000d2070c0e1a115c3ad800501d60650002059407fe06e418b0835005a0050006031a⟩,
⟨136,0x369da9c0a404a02000f907802e812208804381600700290108078038008,25,0x407011a08f00720090047e0cc81c006c708f207c00dd075b000a1b8800201f90b280c5841a802f005a005018d000c⟩,
⟨18,0x7c82a0110019,61,0x7c009a81b141af877104b60cc804f0408072c024c1c880a707540e0c22800160e1802202ca018403f2013403f00c100240208025000400b41eb83d2879f0f2c21141cc8780086410c421a01b307fe00cc371075b000a06e418b00eb0328088c41a8838004a00740108014005e00b4006031a⟩,
⟨18,0x2a0110019,10,0xd9843007e8004800e81b9000a0030017802d⟩,
⟨22,0x369da6e0b802000e2068030813c074030,4,0x4fc0dc8017800c⟩,
⟨29,0x1ae0cf06682c014c0a004b0244110087,5,0xae0b44130428b8004⟩,
⟨29,0x1babda76b201ae0b0050024411008703881a00c205802a80e8052008,27,0xd601fd03f9002c0db839d801d06be027827782c1041a0b3006c80d601aa034c3cf87b1108a08d041a883800d40010010800c⟩,
⟨37,0x6eaf59027e08003241740b0050024411008703f01f009803a,11,0xb3c23c86ae0b380d601af88351070003018d0021⟩,
⟨130,0x3e01ae0ce05d02c0140091044021c0e206802c0154074029,49,0x4ef05540af810681fb03f41010166009f013c009422a03fa08ae00581b7073b0f001e7c3d88392046801a819900240de811400ab8026003a210c3c283f4000a211402580040f0c0c5841a8838107a1e1c18d000c004200bc0168014⟩,
⟨136,0xf806b834018c0b0050024411c08804381c40d005802a8134060029,24,0x9de02b815f020d03f607e820202cc013e02781fa00050f3e21143c30835107020f43c3806a00080030017802d⟩,
⟨162,0x34dc0fd068033416e0980488238110018,19,0x147c0be06780c2a187c357847902e205fc0bc831608dc20a00c0082b0eb60014006031a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨29,0x1f009804401c40d005802a80e8052018,55,0x7f81358390080809840fd8073057c02881af80880b3a1304041051508a00cc80ab8024004c0074421878502fe1e7c0b98796108a1e180ba017102f20c581ff83f4046820d441c083d0f0e01a8025800408dc20a00c0082b0eb600140060021002800b418d002f⟩,
⟨115,0x1f00d806a033c19209804401d00e206802200e8052018,51,0x1cc15f0081014409ac22801fe03fe1020389854009bc12843f907ee08f011f02ce84c10f00210c3c2817f0f3e05c40bc831607fe0fd003500040a2a11b84140180105605cc3cb08450f0c05d03ad8005106a20e041e8787001800bc016831a⟩,
⟨22,0x7c03c0150088,65,0x479059e168415f02c103f6101004f802508a811401fd03f908ae00581b7073b00e60e8018f838b074e0074035023402f200100b88223062c11b81c9083510500e0c3d8879f082c20e00bf818002e8211442182d807fe0e64220083d0bec10c03c3078507e81e1c415875b000a0048006031a00420050016802f⟩,
⟨29,0x69b81f20f00680324130088030813c052018,32,0x5100dc811a024c084a1d983c007730ee010f83868457094c05f423c047902da05fc2370828030020ac3ad800502e205e41ff86e2062c0030016831a⟩,
⟨37,0x4001f20c906082dc1600a0,4,0xd8e0c14371031a⟩,
⟨115,0xd91e9b82e00f907803441920a8048821c10003a,9,0x27f0468093421a02230a0a0c58006031a⟩,
⟨129,0x8c01f20f607903601ae0d106482e0110087,7,0x1dc436884a70e52207c3fa87ef⟩,
⟨130,0x21d0e006403180fe07c83601ae0ce063030416e0b00500244110087,9,0x3060df011f42e18803000a1b88277831a⟩,
⟨136,0x1a6e11882f41740b00500244110087,8,0x8e6182433f83160f801ee0006031a⟩,
⟨115,0x3757a6e07803381920b70540260110061,68,0xd681cc02e085540aa4156c0be06780c2a0c18044072f1034203c3ff80820fd81ee03e787c00102145412d839202e60e0c1cc878000e60e9c1b1837308a011503d887ae0f2c21140ba016d02fe1b881af859c003a0db8111850508dc20a00c0082b0eb6001422b870d0e1800940bc817100240ffc18b001600180c680168021⟩,
⟨32,0x1a6e07803381920b70540260110061,55,0x35801002c101ee11443d4044f0f601ec414302910508023811a025410860e0c1cc843210782104039870c0e1a115c012835f0b380e0000e801602e805b4002022302e205e41ff873b06dc141418b046e10500600415875b000a0048016803e005e0030010831a⟩,
⟨37,0x6c881900c105401a00c205a0278124010005,10,0x3d2884500320d181d00440067400b40060014⟩,
⟨25,0x69b81f20f0070032015009804381840b404f,21,0x190f4a0d2c21f08450a0621040128024067408fc1990004044620e02828316005a0050006031a⟩,
⟨29,0x69b81e00ce0540260110061,55,0xa1011a08430f620944219083c08981128386070d08ae05f43f6008104b60e5839103aa0732140c3bf84490e620d7c357059c0040007400c836e0e7605d00b6822302e214142370828030020ac3ad800502f200481ff86e2062c0058017800c005a00f8010831a⟩,
⟨32,0x34dc0f9078033c1920980440184052018,47,0x7fc201802603f60368160837d051c1e7c11a045008a82114212876604981e003bf87730ee010f8386070d08ae12980be847808f216740b6817f02e205e41ff86e2062c01a8002046e10500600415875b000a0030016831a⟩,
⟨26,0x3647af607c83c01c00c1054026010e0680308124048008,13,0xa070800d400d07a5067c0d2c42284340a062104002002d⟩,
⟨29,0x34dc0f00540260110061,44,0x8f20e000be80e40e181e9404a0845068c02301d0038307320068012023f0664008000e883800d41b880bc850502e2088c18b001602fe0ffc1d58174000811b8414018010561d6c0028012005a003000a031a⟩,
⟨32,0x1a6f07802600b403a01b80c0052005,14,0x41822a080a07ec11d843400d41e7c4228841107a20e041a831a⟩,
⟨36,0x1a6f04c01c40d006502d00e8048005,12,0x4d607f81c80083011e0e1c4228841107a20e041a831a⟩,
⟨29,0xf00540260110061,61,0x44d07f40fe4141836f06c01d0c1be04df093c128c3f985c6103a206835a07710812009027782bf0582008028a872c06660cd403e006a04b60a580b9024c0868210410a07510a0820f44220838106c10fc41a801d000811b841403ab07fe05b40c0017410561d6c0028012002c0044006031a⟩,
⟨62,0xf90780394192099044021c0e0036,34,0x1b583620aea1cec28a05440bd21d1c37386b40dfe1bf82530823103e1fec3fa84f9085c17c42fa84340ae6132818b077105820af82fb8005005a00bc006031a⟩,
⟨115,0xf007282a011008703401840b4036,45,0x39607381788185081f06bc12282418370025400600128047004e0e80199003e057c0b043ad85e40be217d43d288450bf020e041e80040ae6132818b05f7000a0ea821a03fd003a1dc400b002d06340050006002f⟩,
⟨115,0xf0054022010e06803201840b403a,69,0x73a0ace1450262027005920b1c2a202730d561d1c1cb045404b8115c37f86c50d8e207c40c88120fea0a8c217048a090607e8199012a041201dc021023b00e61d6c2f205f10bea1e7c3d988450bf020e041e806a0008088c168857309940c582fb8005075410d0203876b0ee2102021883fd003a0058008802d005e0050006031a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨115,0x7802a011008703201840b403a,63,0x12f039c81ca0a2813100e887d005921510162048a10521aac3a3839608a804a8094825c08ae1bfc02106c50d8e207c40c88060fea00f827c8411049c107c03987710ed6101c204075b0bc800582f885f5044610c43d988450bf000102b984ca062c17dc00283aa08680ff400e802d001800bc00a031a⟩,
⟨129,0x11806641f20f607903c01b00c905c022010e070,5,0x4a90d8a10b8017802d⟩,
⟨39,0xdebed3b539a6e078032015009003280e806e005,15,0x98400a8072011a08b411f802706641e7c0350223001800bc0168014⟩,
⟨129,0x7802a01100870308168074037,66,0x130826a04f00b881bc037006d20d9c228840c0d5c0e601af845408a01afc1cb04570700127437f86fe010212a036384f30a2c10b8013881f0916120c09500420eb6179000b05f10bea088c3d707b20f6621142fc0838107a00102b984ca062c17dc00283aa08681d9c206807308620ff400e800c004200b4017831a⟩,
⟨130,0xf907b03c01c80c904c822010e070,17,0x7500d8a12a027c842e0bc817c42fa857309940c582fb8005005e00b4006031a⟩,
⟨115,0x3c015008804381840b403a,50,0x156878a0fbc1c043e08823103e122c2418340025401e8023823f07400cc804106bf09d40af816080810ece1034039875b0bc800582f8822308621e9442285f8107020f421a03fd000815cc26503160bee0074002802d00280030017831a⟩,
⟨122,0x1a6ecdd05f025009003f81f40d006102d80a4048008,3,0xff806a000c⟩,
⟨129,0x1a6e11207f03f41f80e003f41f20d805d02e014007a,6,0x18502f20e180c5818d000c⟩,
⟨122,0x6eaf539a6e0cc84001f20f206c0264110087030816c06c029,41,0x2ba08a8083403d006e083e0cc8368048c0f3e1ec8422806a046a008809483b600081f783e084ea057c114004088261046207c241848509140ec83ad8005076015cc26503160bc8003000a031a⟩,
⟨34,0x1e00a8044021c0c203a,54,0x1f04080664102c11f83b901a8115c03d04500102010801108261046207c094848b090a122824183b607640ec01d600730eb6179000b05f10bea10c43cf87b2108a17e041c083d08680ff40350004044615cc26503160bee0074002802f002800b4006031a⟩,
⟨62,0x35e817e07c83dc10007f03d018407c029,5,0x39605cc0970222002d⟩,
⟨71,0x7803200e006102d00a4022005,9,0x47047e0e801990838107a10d00168014⟩,
⟨62,0xd7a08c01f20f0064826411008703d018407c029,23,0x17bc041003e08a8115c37f86c7103e17902f883160bee10d03d988450bf0001421703fd005a00bc006031a⟩,
⟨34,0xf0054022010e061,24,0x9f200f8023812907540b7816982da05ac00882b984ca00081d6c00b0316044617dc002843407fa0074006031a⟩,
⟨29,0x7802a0110061,17,0x2ff0a6a20a0235846e004417d42f885f70bc800743ad8005002c003018d002d⟩,
⟨22,0x3c0150088,21,0x2ff0a6a20a00bb846b08dc1b88281831607e40fd81fa83f1003a00583ad80050024003018d002d⟩,
⟨29,0x7c82a0110086,38,0x29885ca0b8204ec36888450244096c3bc88410a6c17d03a8883d107020d841a8217062e179c2f20016103c11b03e08468030020ac00903ab076c20a0237075b000a0c68006001b⟩,
⟨29,0x2a0110086,57,0x4640aba15b41af851e0a460ce02d300e506dc03b80ed845708360cc01d3845f05ec14d42f186a208000bfc1118316106a1eb83d28838108a210c0f88780107a1e183c283f40f0e00740c003b60f7620a0235846808dc20ac3ad800500240058010802d0018005018d002f⟩,
⟨34,0xf806c8320150088,36,0x70011e800e00ee0ba60cc820d800410861e143d288450f0c088c351017102e805fc2650400002c0fd018b0835107020f43c3801d00241d6c002802d0028003018d002f⟩,
⟨34,0x7c0364150088,47,0x1dbc388869c0b261c2822801570640150440b07f50fde11e02cf872700441c581d386a202e205fc3a581730f2c21143c3004b070a05d0009075b0994100000b03f4000a0c5841a8838107a1e1c002001d00180c68016802f⟩,
⟨34,0x3e0150088,60,0x20a036431a07bf059e05f425c047906be04241c006f40e140060005001c012803b81d1033208360280011083205a20e140bf816d02e805c4265006a0d4410001118316106a1e943cf8838108a210c3c0083d0f0c1e141fa07870eb60014009001600080074006031a004200b400a002f⟩,
⟨62,0xcdd03e41e20d8068032016009803080a4030005,26,0x34d877b04b61ce02280751003e02601d583a302e81de441b07a5108a210441e8838106a09400770333062e1c0018d001b⟩,
⟨115,0x6c03401900b00540280122088,33,0xa02120bb428f047c090812282f2003e0eb600481fa800500d4001000e8781073a2114420883d107020d40770333062e085c3800022002c0c68006001b⟩,
⟨122,0x66e81f20f106c034419009103080a4030005,40,0xdba114040f86bf01421ab82bd840e080a112422301bc01b6022c0ba03b0038a07581b7873b06c001ec2d305a407001de441b07a5108a210441e8838106a09400770333062e1c0018d001b⟩,
⟨115,0x1b00c80540280122088,37,0x24306800ed037486080c2c19c02450172058219d011605920b220a8c039807a0eb60048002001d042e10fc1fa8005107a1e0441c083506660c5c3800022002c0c68006001b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨64,0xd806402a0140088,43,0xb8416602cb008004d809483b605ac0260228077b08ae1b4024185e407fe15cc039825006661d6c002001d042e0fd400287810ef220d83cf87b2108a210441e8838106a0c5c3800022002c003018d001b⟩,
⟨115,0xd80540280132088,50,0x1d703ab06ea1d44222040e0d68121828704a90f8214d035707310f1411503a2877b08ae1b58363881f09060dbc39d85730e3a1c6c2cf882109e412282f2001d0f021de441b07b3108a210441e8838106a0c5c3800022002c010018d001b⟩,
⟨64,0x6c02a0140088,21,0x7407fe05fc03980400eb6004800e83f5000a1de441e8838106a20d818b8700002c008818d001b⟩,
⟨115,0x1a6f04c02000fa0650308168074005,13,0x2e004d809a805380830f642114420883d070e20e041a831a⟩,
⟨115,0xd806482a0130088,60,0x2d203c82af81090a3812fc2098409080a01cc228077b0ef8115c3ac8815103c1654408825b0fe41fd03f804a500961d4402d859f070e0eac1ff817f02da05d0415875b0024001000e821707ea00144220779106c1e5c4228841107a20e041a83170e00008800b01f900800c6800d800c⟩,
⟨91,0xd806b8324150088,35,0x13142dd005b0c2614c43f985c60f8c207440d06c50da213ec28a84eb04b6001400e82170f021de441e8838106a20d818b8700002c01002f2007300440c6800d800c⟩,
⟨63,0x6c0324150088,44,0xe3613901b004ea007e010409b011b05da07140eb02d60b760e481d587490ea2016c2f200730eb6001000e821707ea00141ce8779106c1e3c4228841107a20e041a83170e00008800b01f90080003018d001b⟩,
⟨91,0xd806b02a0132088,48,0xa621f1827506d0008204d822b811b03b80bb40e281d607580eb416b05bb07240eac3a487510eb6001000e821707ea00143c0839d0ef220d83d70845108220f441c083503f20100199803f062e1c0000b05e40044003018d001b⟩,
⟨64,0xd8054026411005b,53,0x5be0a620adc10687e20f8c08b003706d0008204d822b811b037807700e281d607580eb416b075b000810fc1fa80050f021de441b079f0f5c2114420883d107020d40fc80400666094001f83170bc8096c10b870000440058275805b003a003018d001b⟩,
⟨64,0x6c02a0132088,53,0x20c081c01b839982a310281a6c40e87380ef61b441b780e008a0025c1bf033a0700023004c034704860e1c1d5804004b6016c2f20004003a0fd40028779106c1e7c3d28845108220f441c083504a003b8199803f062e085c3800022002c003018d001b⟩,
⟨63,0x360150088,38,0x40d07590b2a1dec12d803e08a01d4403d009807560ffc0bf817400800ccc01f88450ef2210441e883807ea20d841a8217062e1c003ad800500240058002001d00440c68006001b⟩,
⟨64,0xfc84001e20e80678334174091,4,0xd26165440e081a⟩,
⟨64,0x69bc1f20f1074036417409802d00e8052005,39,0x20c20281020478035c16686ca008003803bd87a50f3e00202280097108a0dbc046004b10820df819d0751070e20f404c807b01dc09001a90838066a20d41d383ff07e20eac035031a⟩,
⟨91,0x69b81f20f107403641740a804c021c0b4018,26,0x5403990664140c39086de01481f9c40e083802fa189028287090dc405c42cc831600080e9c1ff83f1005a005018d000c⟩,
⟨64,0x3e41e20e806c82e81500980438168074018,8,0x42820e0020083500b60010006031a⟩,
⟨64,0x7c83c41c00d9054026010e018,22,0x2e907750ff80c280b88599062c1d943b9076d0eb41c80371804007fe05fc0b681740eb60fc418d000c⟩,
⟨64,0x3e41e20e006c82a010e018,8,0x106a20e018b85f40bce010018d001b⟩,
⟨18,0x150088,7,0x10001f8022003a00580090005⟩,
⟨22,0xf90788364110018,33,0x4500dba026024880040ea611b83a8858d10500eac1ff817f030005d02fa033510561d6c32a866707ea00144228841107a20e041a83170cb2004818d001b⟩,
⟨29,0x1f20f104c022010e018,33,0x4500ef6026003183330b1a14301ff817f02e81d6c12c06550cce10fc1fa8005108820d83c08845108220f441c0835062e196400900160008003018d001b⟩,
⟨29,0xf9078822010e018,36,0x666026027184500fb41dec27b80630b1a0ed02b986080c2c13e000e80040eb60960333843f07ea001442208360f022114420883d107020d418b86590024005818d001b⟩,
⟨22,0x7c83c4110018,32,0xb9814c432f87510b7a18e01d5853e03000ed83e087d9103c20a0231046808d811b800e801610561d6c00286550cce20e041a83170cb2004818d001b⟩,
⟨1,0xf90788360110086,46,0x130001032a031c0ab8158057e06b01c382d008a014fc16f03b60dd41dec3ec882803e21198236846c08dc1d6c32a86670f021e584228841107a20e041a858d07fe06e400b03f5062e1964002801200220c68016801b⟩,
⟨1,0x7c83c41b0088,45,0x47c070007e4176837703d2024c04c03a306661140271877b08ae1f683eb8063092c001000082580caa199c21f8844106c1e041ce87ae108a210441e8838106a16341ff81b9002c0fd418b8659000a004818d001b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨29,0x448160058024411008704001840b6058,10,0x23e038003f20ddc0f481bc038a07583ad8005⟩,
⟨34,0x1f80f9078822010e05b,48,0x3f2133806585a9057e1ab822b045407fc111c22800ec066a20803ea838c07600b400de01c503ac1d6c16b001d0fae12583338655074e00042c683ff037200583d70845108220f441c083507ea0c5c32c8012000a004418d001b⟩,
⟨34,0xf9078822010e05b,39,0x7e426700cb088a0afc357065200440b400de03b0071807140eb02d60eb61e041d380ec066a00043eb84960cce16341ff81b9002c0fd40028838106a0c5c32c86550024004418d001b⟩,
⟨34,0x7c83c4110087,30,0x36484500ea202601d58022103a1f6024b00040caa199c4228841107a20e041a858d07fe06e400b03f5000a0cd400083170cb2004818d001b⟩,
⟨1,0x3e41e2088,32,0x57e0b4029f82de0dd406283ec882803e211b4236046e00441c8c000858d07fe06e400b078110700fd441a83170cb2199c3ad80050024004418d001b⟩,
⟨22,0xd3703e4110086,20,0x85611600da03ff030017c432b83ed062c20ac3ad800500240004414046e005e00b4006031a⟩,
⟨22,0x3e4110086,16,0x86806d441e8180107017dc1fa8835002c20a0237082b0eb600140090001⟩,
⟨34,0x1a6f07c8364110061,60,0xd140db4260827d06de0840191041305a010143c4870c004802400118450067c0d3c0738345012c172c3a90716066a0e9c12c00040f4a2114420816d070e12443a883ab02e820443ea84d802fe1d6c32a84390f0210fc00b0170037010d041e8838106a0ffc00905f7000a0004006031a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<17 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then 0xe001bc036806c00d40090034806700ca00c4031006000c8015c02f805e00ba017002c805600a8014401f0050009a0130025804a009001180220045008e010c0210041007a00ec01d0037006c00d401a0032005800ac0140026003e007800e002500300054007800e001a002800400070008000c0010000 else 0x1c4038006f80db01b2036006b80d60100016006a801a01a4033806680cc00b4032406380c40186030405f80bd017800a805c80b7016602a405300a5013e027804e809c0092026804c0097012a02a004a009301240244048008e011a02300458027010e0214041807e00f801e403c007700c201d40100072) else (if page<3 then 0x2da05ac0b4816802ce05940b2016302c405840af815d02b8056c0ad015902b0055c0a8014e029605240a40147028c05140a20143028405040a0013f027c04f009d813a027204e009b8135026804c409781290250049c091011d0238046408c01120212041008100fc01ec03cc07880ef01d803a407280e4 else 0x3c407840ee01db03b207580e981d0039e07280e401c6038a07100e181c0037a06e80dc81b8036e02180da81b4036600cc0d881b0035806a80d481a7018c00240d201a2033c06700cc8198032a06500c901910308060c0c10181030005fc0bf017d02f805e80bc804002ee05d80ba0173007005c80b88170)) else (if page<6 then (if page<5 then 0x5201ac13e827c04ee09c0137026604ca098412f025d04b6022812d025804ac094c128024d0498092012180130484090011f807f047808ec11c8235046808c0117022d044e089811182210436086410b821404200834106020a0410081c1020203040208000ff01f903ee07cc0f901f103e007a80f301e4 else 0x62c0c5418a0310061c0c34186030b06140c18182830406060c0017f82f905ee0bd417a02f305e00bb417602eb05d20b9417182e205bc0b6816b02d405a40b4416802cf059c0b3416602c805860b0415f82be05760ae415b82b505560aa415302a505480a8c14f805505320a5800b8066051c0a341458053) else (if page<7 then 0x7140e201c38386070a0e0c1c1038006fe0df81bd037806e600641b8837006de0db81b6804f06d40d9c1b1836006be0d781ae835b06b40d581aa835401120d401a78052069c0d341a58349068e0d181a2034206800cfc19f033d06740ce0199833206620cac192032306440c8018f031d06380c6818c0317 else 0x7f60fe81fb83f607ea0fd01f903f107e00fb41f603eb07d20fa01f383e607ca0f801ef83dc07b00f5802703cf07940f101e18068077e0ef81dd83ba076c0ed41da03b3076001f41d683ac07560ea81d383a607460e881d083a0003a0e741ce039b07340e641cc039607280e4c1c9039107200e381c6838b))) else (if page<12 then (if page<10 then (if page<9 then 0x161194231046108c0117c22f045c08b6116822c801608b0115c22a045008961124223844508881108220043f087410e421a0432086210c0217842e085810ac214842808481084210041f083a106c20b841308241040207840e081a10282048408080e101820284040804100420003ff00440ff81fe83fc else 0xa24144404d85100a1e143428485050a08140c28104fd010801c427e04f609ea13bc27684e809ce139426d84d909b0135c26b04d309a4132c26500390986130425f04bd097412e425c04b4096612c825884b0095e12b825684ac095612a8253849509241244050047d08f811b8236846c08d611a82348468) else (if page<11 then 0xb4c16902d185a20b3816642cb05940b2416442c7058b000c16242c385860b0a16102bf857e0afa15f02bd05790ae815cc2b905710ad415a02b285640ac615882af855e0ab815682ab85550aa615442a8054f0a9c15342a6054b0a9415242a405470a8c000400280120a7a14ec29685220a32145c28a8513 else 0xc34186030a86140c261848308860f0c1c183030586040c0017f82fe85fc0bf217dc2fb05f40be217bc2f605eb0bd417a02f385e60bc8178c2ee85dc0bb617682ec85d80baa17502e985d20ba217402e605cb0b9417242e285c40b8417042df05bd0b7816ec2dd05b60b6816c82d785ae0b5a16a82d485a7)) else (if page<14 then (if page<13 then 0x201a5434a06920d201a38346868c0d161a2834486810cfc19e433c06740ce419c4335866a0cd0199033186620cc2197c32f065c0cb0195c32a86540ca6194403b064f0c9c192c32386460c8a18f831e863c0c7618e831c86380c6a18c0317862e0c5818ac31506290c4e189831286240c3e187801e061b else 0xe121c2038387060e0a1c1038187000dfa1bf037c86f80dee1bd837a06eb0dd41b9437106e00db41b5c36b06d50da81b4c36906d10d9e1b3836606ca0d921b1c36306c50d881b0c36106c00d7e1af835e86bb0d741ae035b86b50d681acc35906b00d5c1aa835206a30d441a8434f069d0d381a6834c0697) else (if page<15 then 0xef21ddc3ba87730ee21dc03b607690ece1d943b087600ebe1d783ae075b0eb41d643ac07570eac1d543aa07530ea41d443a7874e0e981d2c3a487480e7e1cf439d87380e6e1cc4397072d0e581cac39507280e4e1c9839207220e3e1c7838e071a0e301c5838a87140e241c44387870e0e1a1c30385870a else (if page<16 then 0xfd01f9c3f287e30fc41f843f007df0fbc1f743ed87da0fb21f603eb87d60faa1f3c3e687cc0f961f283e487c80f8e1f183e107c10f801efc3df07bc0f761ee03db87b60f6a1ed03d987b20f621ebc3d707a90f4a1e843d0079f0f321e5c3cb07900f1e1e343c507890f0e1e183c287830f041e043c0077b else 0x2114422084300602104420002f005c20f40168838004220d841a8014003620c8008800c105820ac4148828104e209441188221040207c40f081d1038206c40d0816102a20504098811102020344050809100e201440208030ffc1ff43fe07f80fee1fd83fa07f30fda1fb03f587ea))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 59, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<1083) : wantedMask i=outRhs i := by
  by_cases hh8 : i<512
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
        · by_cases hh16 : i<1024
          · have h := outPg960 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := outPg1024 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<2118, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84178) j)) : ∀ i<1083, Replay.Sat f (wantedMask i) := by
  have g0 := seedInit f h
  have g1 := Q7RupNew.run_good 6 s0 g0 p1 ok1
  have g2 := Q7RupNew.run_good 6 s1 g1 p2 ok2
  have g3 := Q7RupNew.run_good 6 s2 g2 p3 ok3
  have g4 := Q7RupNew.run_good 6 s3 g3 p4 ok4
  have g5 := Q7RupNew.run_good 6 s4 g4 p5 ok5
  have g6 := Q7RupNew.run_good 6 s5 g5 p6 ok6
  have g7 := Q7RupNew.run_good 6 s6 g6 p7 ok7
  have g8 := Q7RupNew.run_good 6 s7 g7 p8 ok8
  have g9 := Q7RupNew.run_good 6 s8 g8 p9 ok9
  have g10 := Q7RupNew.run_good 6 s9 g9 p10 ok10
  have g11 := Q7RupNew.run_good 6 s10 g10 p11 ok11
  have g12 := Q7RupNew.run_good 6 s11 g11 p12 ok12
  have g13 := Q7RupNew.run_good 6 s12 g12 p13 ok13
  have g14 := Q7RupNew.run_good 6 s13 g13 p14 ok14
  have g15 := Q7RupNew.run_good 6 s14 g14 p15 ok15
  have g16 := Q7RupNew.run_good 6 s15 g15 p16 ok16
  have g17 := Q7RupNew.run_good 6 s16 g16 p17 ok17
  have g18 := Q7RupNew.run_good 6 s17 g17 p18 ok18
  have g19 := Q7RupNew.run_good 6 s18 g18 p19 ok19
  have g20 := Q7RupNew.run_good 6 s19 g19 p20 ok20
  have g21 := Q7RupNew.run_good 6 s20 g20 p21 ok21
  intro i hi
  rw [outEq i hi]
  exact g21 (outRef i)
end U25CarryPilot
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
