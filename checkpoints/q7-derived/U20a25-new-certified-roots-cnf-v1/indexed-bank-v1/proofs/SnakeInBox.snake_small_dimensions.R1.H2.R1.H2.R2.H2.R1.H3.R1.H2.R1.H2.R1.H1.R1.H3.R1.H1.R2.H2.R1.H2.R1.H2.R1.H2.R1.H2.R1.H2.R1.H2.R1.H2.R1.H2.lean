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
    let pair : Nat × Nat := if page<17 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then (0x1c03008072205012d33f901df120e050330fc019008580807032108014001020420020133d72709030b2016070236da281904060e1f070136da25033503180601028e019d31a90180181f0603028e32c63848221558070201e0130c032d0502019d31a93f20019917060235aa08083164013207035b5a01b432fe730c1b2d08035b33f93801c004042d35ae45030433fb01b60141040401c03807030301c0390610040201b7181217040301c02f0907040237820c2c0414050131c1081908081818373811130b0101c020180712050101c02f1003110501328804018303024001020410020133fe17020f040333ac101075040532fc01807012040433d1700c060138060228580f0731050334e8071120040301892d01b3019d3397030e070302e8019e3291060476060a07180a025a33cf01871c0c30060301e1180608040201b4712d31fd2b041e730803019f28350309030c070101c020100f0309060101e01008073c05023801021801023c01031c0408030101b433fb01b629120e15080709013c04020132a77c046007095007022d592d32d3671069100f09032c5b32ff01e007070a07080334da07194007070b06080301e007090b0441060236ef03211304091c070235910803041805033782082913040336f21c25070c09060237820c251804033793010603c92010080403050700018301015c01010e0223030101892d01b3019d32d2171f0f0306082104040e00,532) else (0x1e010090605050201e0100f030401e0180703023c060101e1170106051b0602019d31a9724e2e0a06032d33f9020632c701c03008040301c03107070402318e01b8281f1808021f016f0a0433f746019a1f1808022f091f12260403210f0101c03807031e05012d33fd09101f1910111f0718250c0201c12f080705050201c0300f030401f0080703021c060133a76707310819060101b401b431a2019225291f070201895b33c9041a60031c090f290b0301c021170711050101c0201807040301b90739030401c020190605050201c0380703020c0601019d5a30e701c0160505019d31c101af12150a100f080232ee081711031309030e0827093f110709100130e6018040201014060201c020110e05040807002d33af423e019305015b33af0180415205015b33af018003045b33d7583e064f060136e6090310040336e31309030848060134aa0401830128050236da0c0c030302ba33d15b09031c060235a908386018050202e833f21c0711050201b52d33d0040194050401e12d34cc1c090f0602018932aa01ff080930203707040d0b02018934a664370705060336da1c09030436e31804030c44060101e010080742050101e010080703410601080802021c01030c01030404400301018901b22e32fe2820182b2b03320b0136f2101904062d060101805b150c03091728080133d7330b1a060e27070131a25d2337092f060201b532c91018200502029059019d31e170030c21070f110b0234970807110f050201c11e120e040234862001801030040a0a07190a0330fc019008292f08060332ff583e2003070707022d33f901df12080624050800,604)) else (if page<3 then (0x32a25d23030133c511081f310f1907013288047c030232a27a02041805000180010104a828020104c00102018010100301400102020802013801030206021704004331c70180403806061c080101c0380601050c10160800084002012401013c0415030036da1c09031130060136e3390314100501028e34cc1c07162b051408000180010134b1612f070148060102ec018902032d3281019a1f271a101f080303ec0920030202ec0199020303e7021c1040050110043c03012c5b32ff01d7090e020f080203ec290203200103100838030101f8329118214d09200701049d31c2200121018d0602049d31e201211d70060233c620205048050202e9019d32ec2b030e060231b7018f0203019d3397020431d8724d0908050232e9018801211d1356071809010102d031d908018f2711090f0901019d5a30e7019f21161a0708110a0031e601025b31b90180030131ad407903013299081376040131c320200185040231f9200183020c050131f9200189030231db40026f0810060008180f03000180010140010204200201240c0f03120c030d08000180700c03030638070136da0c41030918060101c0201c0309080c070001800101301009030001f81731fa18101225095009012c5b32ff01e00e02080741090101e0100807053c080700,480) else (0x180601f05040401807f0302040830070101e01f03021305025b02d0309701e01f09090629090130e60180430419102007003c0101202002013e01021e021f030017328501801e0400018001011c044003013e0101040838030101e01f030608331d07002d31db018003014332d90202019d172ffa01c03f0908106022021c0c000180010133c6380202329118221558050101e24331864947050233c6380203329029020432a910271048050133a3091038480502592f32df59040301b530f602af0819212747080133e90186020334e801045b34e6020433a567020434861848070140060133a40711182047093f08010180601f060b370601253811170402040c020233e620183811060a0730090101e0130507052b06013291186f200401021e020110010232ff01c002033487380710040140040419040002d22eff0297091f1101900701202001890301328a01022d31df020231ff010331bc23020231ae01c03f090810080702329c02040180040131f92010030233ad10190779050108110731216f060133d601030233e609181810126e080132a23d4303015b5932d6423e3e42070131de01af310821172731080133812858030233cd10020332a00811075128180700,456))) else (if page<6 then (if page<5 then (0x8090f0a503e19070131fe7878010e0918160a300a00018001010e024003014008082f04004332cf01802e040001802d02002d32a50180030101f00c0321200501019d3397020332910180060c040271329b018008022c06002001023801ff08100a05023801f80708190101ae07010180010102bf060111062a0568080131d9080187030233a75f020234aa092f19211e060234b37e09030231d901870840040133a767070a27050101b9211f5804022d35b802033486010333d7018720030201b0201110191f0d1220090101c11e020f0f0501020e020131e130305f0402019d32c1352a0402019d32e0370908050133a7019102032d33f901df0304339f3801a7120707290700019d3290020431fa070901890401019d32a90202329301800201348819215f040133c6225e030132911868030201f832a921471805016f2fb402d7300509015906280a00018001012020020102080201380103020836044404360602270a0050010118010108040321019b05023c0425030036e30804032120240700018001017131b1086f0401102802024003151803072607022540020102b13f0908701f2107000180601f03020438070133e960220e040201895b33c608191f690830200a00,457) else (0x19d3291020231fb0180020131b7057b030101c03f0603087006012f309b642601a910310769090101c03f03020405030c0c091b070218070201c03f030e040302a43f09030401ff03020408050302b13f0a030426019a3f0703071007023001c00f09180f11010f600a0102a43f070a170502019d5a31d608590501221d030e100109084e0901019d30a901c02e110918480801019d31d1182e0a07091801470a011f2009082a050240200b46040131d807123821272007010565021440050001803f020001fe010c0530050101fe0105041820060101ff09051012113e0700383d020001fc03090810203c07004332bc02014001012001016a0214050401023b02002d3387018003013381067a0302019d309101c049071060070231e040203b0214063a0800018001013c39020008047c030101fe0118090f110737080004b101014332c70202019d329b0180030101c0380601051c060201c0380711040301c03e01050c0503028011270a0707031060090101c038072e0251060105040105020a060109560a360c004201010833020001804f20090601053208000180010131b718370302338e51091640050133de1f162a040132911837370931060032ee2070030435aa09172050050434a77c010d0109060301f00f0306040301ff0302041820060101d02807090f0a177719300a00,499)) else (if page<7 then (0x4045503002d33f30180030134ef01025b33e64903035b349f103e0605015b34ed020333d710473f040254070001800101028009483f040133a30467100401046810010e160a5108000180601f030204085008001e0210030132f509101820101126070b0a01020e024f040004b1010133cf01022d33cd0180030102af100f0935034007011347394e04000c042003011c0410030101e0031c030609024d080033d101022d33cf0180030132ad1802e50838050232ad1802e5103075060101e0100c03033e060202c408080807053c4008011803866603022d30b502e61f09170a18180d2e4c0c00104b02000280090f0b252a3e0701019d31d9503f040233fe0103313f020335b1010820040132ef31022411271117080133d413483f040234e80104348e070110040101e301f6329019500f06012f03d731b5313f050203e7020c20040202ec0199020303e7021c03031010020220181f160a080601100206030110040449040033a701022f33a5018003015a338440610401338704102b223f4807001001020820020118060247040001800101100c020208040445040044019c100f03061c100f09440b00410100338301022f32ff0180400400,444) else (0x1f0102020e1061040033e901025b33e70202338f010233cf18020233d4130180030179010101e01f03020408700701381849030132ed083803035832f611101719060232ed0830091848060101e01f03020438060201e01f0306040401e01f05030501ff030204083006020196019a0e11090803070446019a1f090902131a40090102b00e1109040430013f090101e01f090b0429033d0801019d31d008510f39060135ba2841030233e71f3a03020711070c0507111819270a0134b1130617210f0b26080118039a4d021d050133c623151104011819201060050001805f02000180010134cc1c045d040043329c020131d92020460401329c0241030131d940083e040120010101b53280112216160601040101025b0200359d01012d359b5a030001800101381850030133a7010401862f01b331f2303708070134ec04020101b533a567070159060001c401b01f0901071f0603580a0034f201015a010101892e34831047050233d7100c3b4205015b349f104104011e02085704002d33f1018003015a2d33cf6b040706015b34ea040356050001800101082002011010020133cb0c573804031c040803011c04550300,435)))) else (if page<12 then (if page<10 then (if page<9 then (0x32fe105b0301028d31ba0711102032070131c94008030202ee071a280403338627040607072307013f0908101a050131ba3f18180b050101c020100f040201c02018030301c030020401e0100807030501710102019d1731d227181809020186090001800181020035ad01807e030035af01807c030035aa060218667b060018039a52030101fe014140040102f52040177a0500018077020034d601015b34d4020133fc730200358d0180020134b109403772050034b3010201e30103018833d7020234a908018003015b34ba7903015a33d707205905015d31f102be0904035a33d7074039050135ba60020235bb3120030134ce0f314f0270060001800101040c046d040001800101019c31d908285f0501019d31d930203f0501329f01b008280e2928690800018001010e02086704002d34bd02022d34bb020233e3018066030001800101026502002d34bf02022d34bd018003012d35bb020234e301023489010231d90192020235b10c02640400018001013019180302082f020132f6205127040102021c030128010202bd3292102710610600,407) else (0x33e820020234b11a17030201ff090f19073a06010711030d080304113109010711070a081830070102a7080601211d060201c0032d08072206013488010333d038020334aa0731030307020f1907192107010e0220030132c2182e019a180714040f1a0a0218190711080819070102ba15090111271807016001980711103806030185019f071c3607120701202002023808100301029e091e0108390f070101d0091e021f050301c0201807050d0601019d30a901c02e020f06035b32f901c030040501b60a2e02080718070201f00807030213060201c106191004036001900f09073106056001900f091820030d0f0902019f241d10030c0602329028080a0401181808100207180908011801023e01031e01030e0208030110030617210504019f1031030501c020100f0505060102a71806014e05023e0102202002021e0102300103101002020e010238010318010308080202060202010401dc040c01060841080201cf0107019f0a30030502912e02080721060201190f08071a180702018d0401cb040d050502d4160a100f09010187080031c2010103ab010103a7010103a30101039f0101039b0101039701860200,436)) else (if page<11 then (0x20023e03012001031004020202023c0301040438030132fd40020201f731b6100302019d3290070920050140021e030140041c03017901e702080e050202a4302004180501028f31c930191705014331964003024331b602032020020201d907191004010196019a0e11090b131a0f090120020e030102c03c03090705022004020201c708111c030c06011018020201e019080801910500303102012b010101c0300f09040201f00f0302041801900700300e02018f04004e02b20e0a080f050418200a0101c0031d030d0f03018e08001010400301042002014001020410020101c020100f0401300c04030101c0300c03018d050002b5300c030918060101bb0c191c0311060101c01b24040d050101c020100f0302018c070008043c0301380820030108041c03012010020238081003010838020220010308180202300103100808030101c020100807018906000869020159010120010101d908010605050201f0080703021c0601018d01c00f070a1f09070101c31d100f030606012c0b05030c03020401880900080802020e0240030101e0100807053d01870700,415) else (0x20838030108083003010208180301019d329002130d05013e02019f030001e01e0111040201e01f090830050101c03f05040810019e07001c0440030101fc030c0c18050204103003013c04019d03004331d9020201e01c02019c040002b00711030231d101f807050c4f060101f80703021348060132ff010333cf081047040133f0010233d7100740040101ff030e030d3f060131f302b00707290502338e1802022010020202af1d07080430060108300202202802014001020820020101b940020201d9071908040102cd1b1d030207031e031d18060201c028171110050202b4100f19070907070102d9010501e9201803040199060001e018020401e5130711040202bf020407030e060201f80703020c300198070020010202400201201e020197040002ba1806011105020703040a0a060407030106070a070901030e300a0102b7031807112d03019608006001011e0101100101400802013c010204040195030002bc0409030839060102ad1804031130060102bd3804060e10060101bb14200d0309060102d0091e021f050202cd17210705050101c020180703020194070002ec0920030210104001910400,434))) else (if page<14 then (if page<13 then (0x18180811040101c10707012105042d01f00f0901170313080232862d01f00e01091b040f0a01b00b0002083803013010020102080803013e01020e0201af030001f00e0109380501019d3290040f01ae050008182003013c0401ad030001f00f0918200501019d329002080b05016f32a30202019d3297020302f70c0201ac040034aa010402b7070903025b34b00840040110023e030110043c030131d101f82803020f04029d0721050201ff03020c102f060131d101f80721012e060133de202003011820020221171803014001020810020102b007070a0709200f08016f31e040030233ad10020202bb010402ac37020302e3070908040101c001300703040601072d01f00f0504012d0e0301a90b0001f00807212001a8060002b6010602a708060121050202a7040406041e06020a0505040118020720090102b30a022e0807060201b709300b040301a6070050010101f80403200401040802013c0102040401a5030002bc010602ad0804032120060102b811380705050101c0300807030201a40700433196020301b9010320202001a1040002ab0830071a050101c33c0306040301ff06030810050130ca02a457030201c31c2011070901a00700,448) else (0x80830030101fb04030e27050133c8200202021e0202041c0202081802021010200301081917030131cd0401fb04111f0801c1080001ff03020c102001c00700101020030101e01e01110f0501023e0201bf0400090718080301be06003c0401bd030001f701024331bc01bb030001f9060a300701ba0600380801b903002501f8070302020139080101f80703021c050202a5070204319902b10608040332a601fd0c0319050201c9010501a90711030301f80705030401ff03020c040331fe02a507070a050331d101f8070a0710060230bf02b00711070920070101f807050c040301fb040809111f060102b00730030202b00707030302b703020229050201f807140418050231e601e107210f050201e331cf01f807180a0e1101b809002501f9060502013a0701021030030102a4021303022501f8030411042d070132ab010631d101f80711102106010801030220020201f80705130a050201ff050c1001200601329601b107210f12060102a60e0901210f0601400201b7030003b101b602004201b3020002023c030101f00e01211d05013010020140020e01b1040001f00f03021c050201f00f0306040301f00f05041820060101f00f03061b1d060101f00f0a18061906012801c80f090304090f031601b00b00,474)) else (if page<15 then (0x5b34aa08030234aa010402ac07010801e905000c01e70200041002010e0101040401e5030034a40d01020b05012d34bb02023389010202b3010302ab0c0201e4040002060202040418030108081001e1040031db01e0020008101001d9040001f807030e1001d8060006022003011c010102101003011801021e020803011e0102060201d703002d33f302015b33ea040301d60500042002011c040803010201d5020033f301025b33f10201d40400020818030102080801cf040003b101ce02000c0420030104081801cd04001802ec2e01cc040001fc03020101fe0101cb030033e0010201895a33de030234aa010402b00709030231e00820030110021e030101ff0305101805015b33ce2010040120020e03011010080301100206030110040401c9040020010202100201100e020208060201c7040001e00711030201e01008070401180404030101f008040301c50500020602020404380301020e0202040c3001c10400,359) else (if page<16 then (0x5f01015b03c102006d01015e03bf02007a01017501016e01016901016603b70200018001016b03b102000188010101830101018001017c01017701017303a9020001940101018401017f039d020001960101018d010101890101018601010182039b0200019801010187010101830399020001a00101019c010101980101018f0101018b0391020001a401010194038d020001a8010101a4010101930389020034d802ff020034da02fd020034e602f10200019c02ed020034f602e10200358a02cd0200358e02c9020001c102c7020035a002b7020035ae02a9020001ea02a7020035ba029d020035be0299020001f90297020035c6010101fb0291020001fc020101fb040002020401f9040034ab0101018934a902015b5b33cf01f80400040401f503005b34b0020133d601015b33d401f3030004040801f10400,316) else (0x2b37ab02002d36d102002d36cf020036cc0100018701012b36a3020036a0010035f201005935c9020035c601002b359d0200359a0100029001012d34ef020034ec010034be01004133ff020033fc010033d0010001b333bb02001533a502002b32f702002d32c9020027048102002f03fd02003501013101012203fb02003701013301012f01012c01012701012303f902003f01013b01013801013303f102002e03ef02003703ed02004303e902004c01014701013b03e102004501014101013e03df02005701015401014c03d902005703cd02005901015203cb02006401016003c902005c03c502007001016b01016703c10200,245)))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691).symm
def seedValue (i : Nat) : Nat := bankIn (if i<1083 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<1083, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨315,0x1a6f07e83e4110061,58,0xd6825e035e0cd80b3013d0276044c0aa83ab05aa0e2c1d5022b04620d3c19303c8078804c01ec843a086c09281d301d7018a105019383ef07e00fd01338321044c0f081140234018008100ae8322040602fc06700ec044a10c8218042d05100bb814503b0051210a02148182⟩,
⟨192,0xd3783e4110061,46,0x1dd818a06c801641d6823006ec04ec19383220406108c1fa03f207e00fbc0e283a60494099c0de81d70180033806280ec087408981128436078410c8102043005dc08a021683b005120c84144028a000608d02140182⟩,
⟨94,0x1a9d07c82200c2018,52,0x57806bc0d401b300bc06d00e201e0037008c41180285070608c81bf03d507de05b8125024b08740ea01338226086c0e980de822a078410c82180321000608d018e81d4019c030410201d7018a0bac191017f01800a2014503b0051206082140431⟩,
⟨87,0x6eac1f20e806b82200e2061,74,0xd6825e035c0cd80c3821400a2081c0cd816800c004f009e805400ae0170089818c05a80e9c1c5038f0260000c0ea01d7018a057805f805e046410500dc024707e205a40bb024807ba0fc01f103f307de0c8420003f202de08c41c18230070405b818e80ce076008d006080e804080bac191028805120a280bf80c007a60f6421d042f086210a02160182⟩,
⟨92,0x3591a9c0c805301a20cf058028012208804381f40e2061,12,0x30606ac0d5004d0318069c13282bc04bc000c216042f⟩,
⟨87,0x37560f907402200e2061,56,0x5ac0aa815d80bd034e03c40d481b3035c01701d3005707aa0f501180231087410980ea01d7018a01781190383070405b81f6840a04900f741f803e207e60fbc0dc024707e205bc06080ce01d00ec018e823404080bac191017f01800a20144828a085e10c42140182⟩,
⟨87,0xf907402200e2061,26,0xc6039000b410d802b816e000608d018e80ce07600304102005e01d00bac191017f01800a20144828a085810c40c10428⟩,
⟨87,0x7c82200e2061,22,0x16c03b508120c041950329075e0c9002b80c101d00810175832202fe03001440289051410c40c10428⟩,
⟨90,0x7c8280110061,39,0x18002a81cf070408c81f8816e04d20c0800181d404080bac144824c07820c7410f0321046806301c8032202fe03001440430086408941ea843a0448015c1450431030410a02160434⟩,
⟨44,0x3e4110061,49,0x3a806fc05400318055017609d00eb006000d2055004181dd004c00b006502ab055a042002d03cd031810c021d03900864089010f022500ae081017581d406440c740bf80c0084c0ec014482880514000c11a0431085010b021a0182⟩,
⟨44,0x1f2088,9,0x17f03d007ec0160234051206082140431⟩,
⟨16,0xe80508244110087,52,0xd60408008008f038202b801c0230070008c80be02af07ce088803083ef01be03a00ee802604d0032815582ad04c202ac21303b003f40a241e283cd07aa10e81e300030210093018e83c1064005fc216843008640f1c0160288030410d02188428⟩,
⟨38,0x120088,14,0xff821c03f40a241e2817f085a10c021903c7005810a00c10431⟩,
⟨16,0x284110087,22,0x10f032b01d0004006503b0051007e814483c504c200980bf842d086010c81e3802c086810c42140182⟩,
⟨56,0x3e017e09f033811c070032,15,0x52c0aa02fd02d20f4421d03c602fe10b42180432078e10a00c10434⟩,
⟨22,0x748270110087,60,0x20a05c001c02fe035c061c1040085038605340ac816500a603c8136825c017a032c21303ce063a004000b005103220f4c0c5821803a40c90062002500c20314074021e06560f1414401fa07600a241e6843a078c0984013017f085a10c021903c70058000c0c1042f085010c421a042c⟩,
⟨56,0x7e837019a0ba050027411c088,19,0xcbc15a028707c00a10141831d064005fc216843008640f1c0160288053600982140182⟩,
⟨56,0x74822010e05d,46,0x1f8026605680c30197825d04be00e00e381e1063a0c800310010019c015403083cd0874000c06280e8043c0cac1e283b004c200980bf842d086010c81e383c603f400b0144818b05100058214042f086210b021a0182⟩,
⟨87,0x74822010e021,66,0x13a028601660fc41808232036803dc05b00f807a20f5418e83200020057806700bf017803d400b0159029a0624104005103220f4c10c030d0418070c0298038031607481920061018a03a010f032b03f40ec014483cd08740f180018261004c05fc2168430086410e01e283c700580a202148431086810a00c1042c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨22,0x3a4110087,75,0x5481a9026e056a09d01ff83f107f202c8059823101980c0407c80b703fc08c807f00ff00ae04440c48208038605340ac8053007002f007a801602bc018406200ce017e031402880e80322074810f032b03160c9010c03b003f40a241e283cd07a20f4c1ea843a078c0c74190028800060984013017f085a10c021903c7005800402148428086210b021a0182⟩,
⟨56,0x44021c0b8058,70,0x10a02080544017c19d0398034e085c11101ad0578099412f0282057e06b80d800630366078803081d60368073c0fd0289079a0f5421d000304c20fc41fa0406046406e0142823106e605d812403dd07e0092c1f78268004c0f140b7030204980f04190031d02fe0040216843008640f1c1440016078c00b0214042f085810d02188182⟩,
⟨87,0x22010e059,69,0x15702a80820137020f05a40934140822b018803140d9816601d00dd00d7022204ca09240e901d5076007e814483cd07b210e813083f408180a14201840507e608c80b4823106e605d812403dd07e0092c1f78268004c0f140b7030204980f04190031d02fe0040216843008640f1c1440016078c00b02140431085e10d02160182⟩,
⟨16,0x110087,47,0xcbc15a025d04600a100e081c700c200e00e78057046405b81f883f0060409a0125824c002c00400310261000607e814483c507820f341ea843a078c0c74190017f085a10c021903c700580a200130428085e10c40c10434⟩,
⟨16,0x88,26,0x6780e805da109010f032b048c08cc008002602fe10b42180432078a07e81e3802c051010981d80289085010c421a0182⟩,
⟨22,0x9,2,0x420010⟩,
⟨38,0x3644118058028013009104301840ba058,50,0x19a01c7076e02d418c82ac061803d8179833105fa05d811d821f04360458034815c01ac0568058015400de01b4122810407e61004122042502c6109012303b0040c089c1e0822901d0031c0bf842d086010c821784340850060800b0431⟩,
⟨38,0x1b22058028013009104301840ba058,22,0x1820224078c10e81e6802601d0031c121036f084809181d8020602fe10b42180432086210d02140182⟩,
⟨44,0x6701b80cd0608274132091,2,0x14d8297⟩,
⟨44,0x1b22058028012208604001840ba058,58,0x18182fc04600a8407a02a301e00bcc01601a7035c06380dc00fc01020f541e9843a024e06580c6011904360b88146828c02e40804013017f085a10c011483c1086410981210104080209101ef83ec04800dbc0ef8424048c0ec010301e1085010bc2188016086810b00080182⟩,
⟨56,0x1b2304c82180c205d,25,0x23006be07801d303bf086010b8216818005ca08941718201083a09100eb81df084809181d80206086c0f1c2158182⟩,
⟨87,0xd91e9bc1fa0b805482180c2019,19,0x8941af80e90658091420e8244078e0f0c21703a6086010b40eb81df084809181d80206⟩,
⟨90,0x3647a6f04301840ba058,34,0x1bb839701b008e002b815a00d808c005881e0037a10c02168104083a108812203da0480077c1e383cd087410d80678038084c0ec01030424048c10a00080016⟩,
⟨90,0x36460a004301840ba058,19,0x88c074030402fe01680678038078e10d4213024206de109012303b0040c10c42140182⟩,
⟨92,0x6c8816009004301840ba058,41,0x2e6034e06f811b80a403840c88080038205d6089011102a702e4024c0ff8204084c090c121010407b409001b781e103ac077c2120246076008180bf842d086010c82178431002010d00c10428⟩,
⟨38,0x1600a004301840ba058,18,0xb90232004c00b002e017f085a10c0219005a04840dbc2120246076008180c10428⟩,
⟨44,0x1b22cbb82440c2059,11,0x33c14680e103a010980ef83b0040c0040218842c⟩,
⟨90,0x36460a004301840ba059,22,0x738223019e07501820038078e10d4213024206de109012303b0040c05fc216843003a210a02188182⟩,
⟨38,0xb005002180c205d,41,0x1aa034e08c01730382044407300b902a703fe033c0df002c01c207400e301d600b405fc2168430037e074401301e1084c090c121036f03be109012303b0040c10bc21a0433030410c42160428⟩,
⟨1,0x364409004301840b8059,62,0x10d0164021604340860385077601c41060001013600740910156034e02980520068079208c01ec03d007960e081c18232013205fc21d02f102320bb811202230444088014900aa03a010c81228104084009100ef8163084808100ff8093084c0ec01030246002c10d0214042f030410c4008042c⟩,
⟨1,0x1600a004802180c2059,41,0x2ce05840d3c169809d022a0b701d3018d044210c00cb842e085a060017282e3087408941e384360002024c0ff8204084c107412203e40480075c0ef8424048c0ec0103002603aa0608214042b⟩,
⟨90,0x364609904881840b4059,11,0x6340cb818005ca08941468201078e10ac0c10010⟩,
⟨1,0xb005002180c2059,22,0x11180e701d40a3c21800e001c6033c02d04350058000421301df084809181d80206086210a0008042c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨44,0xd91828013009104301c00c2058,55,0xc2c1cd830d077606a01068184030a0618056018d04600a3c1af80af01040e980de834c044210e42180155085c10b40ae8180060808941210245083a09101b7816303ae077c1e3806d019e10981d802060848091808203cd087410d80080016085010a40c1042b⟩,
⟨90,0x4c01c40c2019,7,0x60007480e801ce10a00c1042b⟩,
⟨44,0x6c8c14009804882180c2058,8,0xb400b00678426076008182120246⟩,
⟨44,0x36460a004882180c2058,45,0x2d306960b080c902ce046208c01b2036902660d7c17603a6044210c0094818d085c10b408a818005ca0894171828d0518080401603c7086c091420e824407c809000eb81df084809181d80206030410a02158010⟩,
⟨92,0xdd5ed3b64597713f04041e206102f8160092029,30,0x2a0000037404740e48156046008c40d283800702058c0bf842d086010c81e8018e01020f4c21d012703be0ec01030434085000582188182⟩,
⟨0,0xd9102c013209104301840b8058,54,0x2a0000037204700e48156046008c40d303820706088802e01b0031c03f407e008107aa0f4c1e8043a024e065810d8232031804640b9028d05180804121010406de077c0b18424048c0ec010303c1045205fc2168430086410d02140016086210b00c10010⟩,
⟨92,0x36440a804301c00c2019,17,0x3cd00de10e806b0224023203a81d80206084809182168430086400582188428⟩,
⟨94,0x1b2208083c010c0700308160092019,21,0x6e04600f241c10383044808881030104084009100bf842d086010c81190431002c10d02140182⟩,
⟨0,0xb0050024410c061,40,0xdc08c01e3036e07000e04182005e0464063011c828f00b80168067800002fe10b42180432005810981210104084009101b78424048c0ec01030026000210c400b0434085800400c10428⟩,
⟨44,0x6c8816009004301840b8058,55,0xeec1a7820c0390026c0e4834b02ac088008100a5023208dc1ea823004620c8821d03820706040011902eb0448088c1110172054e05fc216843003ac10c81210104083a09101ed024006de077c0b18424040807fc0498426076008181230434086210a00080182⟩,
⟨0,0x58028010c061,53,0x2cf07100b4c1a8818d035e0d2c05001b103c4029407f8102046208c0119036906be0bc417603a6044210c0217042d03000f5417282e3087408941e384360058024c0ff8204000000040130426048a041020e824403ae077c2120246076008182158182⟩,
⟨1,0xd91e6e81620a004c824010c070,37,0x2c2059c0b4c1a78097074c10c01c982e7085a045411b818007aa08f417282e3087408941e38436083a09101ed03e40480075c0ef84240294024c213024608500608008042b⟩,
⟨1,0xa004c824010c061,54,0x1698153013602741a5020c068c10e81ae02ea06bc08801758224044604cc04b023705c40d1c08d831d02fe10b40e4043003ac0f04219000101261098122810407f4107412203da04800dbc0ef8163084809181d80206039a00001008428086810c40080182⟩,
⟨1,0x50026410c061,9,0x18005dc0aa40b60001040c00002158182⟩,
⟨0,0x28010c061,16,0xb8089402d016c051c033c1020001000010981d80206084809180c10010⟩,
⟨1,0x26010c061,47,0xc2c1cd830d077606a01068184030a06180560230031a015c190828f087402080578221044a0f1c21b00e2037a10c821c8430085c10b40c0005a0562033c1020426048a077c2120246076008180000010002c10a02158182⟩,
⟨38,0x2a410c061,47,0x3fc0cc00a5031a08f018e029202080dbc04883c200700f5421d023106d20a4411902f1048a08c01af82e3083a0910110842e04020f1c17703a603ae077c1d80206086c10c8218042d02e200040000424048c00400c10428⟩,
⟨0,0x10c061,72,0xe204880890156062c02941cf810105f40bec0f102cf02140e2410683b605a60ba804e81330134045411b8026046008c8118835f07a00bc41b482e3087408841e38436074c10c821c843005dc10b8216829105c005c415400910402000400001d703be0dbc1f5040d07b410742120104048a090c1208240048809181d80206002c06082140010⟩,
⟨1,0x7882640c205a,54,0x17b02f3076c0bf8189836805a20e701e001af0266071404a0230036c063c02c03a6037a007802c81980252075c1d802060006094812a8257022a063412a03c205d808842170201087410d817183c7086410c02168180040a093c1298000030410ac0080428⟩,
⟨1,0x3c4132061,38,0x9a808c0024005c03a80650140026004a01df02c200041e803cb08740f1c21b0432086004b40c6842d022a060010283b0040c000c127825304a800000830182085000582158010⟩,
⟨23,0x2640c205b,35,0x6880d8015600ce047007d80940240077c0ed81610760093c083011905dc081812983cb07a010e8112018c086010c81128001040209500000428002c10c42160010⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨21,0x4c818406000d,68,0x7ac04dc1e9005400a406f80e582de01140d5c08482110416044403f001505d60b8c01d81d603a00238076807500f6058c04a001f049e0ec00ac807a034c055808e03d00444063800683d3087408900d8000c002e049c08c8253044605fc1770206000606302180432044a00041008254000010c421a0016085800402140182⟩,
⟨21,0x2640c2030,53,0x2c302e40b280e681be0374001800a81a602ac0470153024f04440bac1e8003b03ac06c0006018e001a049c11183d3087408900c6043008640894047001f002e0464129800304a8000010080ed076005fc1770001040c06082188016085000402160434⟩,
⟨30,0x6f5f69da9cd3703c01900a804800e806e005,9,0x20b0088013008c83d0031810d02160428⟩,
⟨1,0x132061,60,0x29c0bcc16682da05860b7c16e8172034c05540ab001e029400540af0163012802380c701b0003e00340060017024e063021803d3023205fc219043a05c60bb811282eb0448088c1110001054c0950129824f040203b41d802060006094812a8000030410a42188016086810b02140010⟩,
⟨21,0x37afb2213301c00d006102480d8052019,44,0x360063c0d1005103b6048c0dd003f000c0f3c04403cc01a601c801400b400560358017002d004e02ac1e683d000760728128000b03a410c0219025104080ec01030001000600001e98431002c06082160010⟩,
⟨13,0x1bd7dd589981e0070030812406c029,46,0x1f0840004b2033004581a6037000180d8000d00c206c806080c5002a0ae01b6800b009005fc0e9042d086010c8112822304440ec0103025004a2081000083cd07a600ec0018000024a00582188182085010b021a0010⟩,
⟨21,0x37afb2203881a00c2049,20,0x10001380e80061000609441020000079a0f4c0c880c500b400041d80206002c10b02188010⟩,
⟨21,0x37ae0f00388184092029,20,0xe80f1c00a817f008e08001d8020604a00810000803b000600000928016030410a02188010⟩,
⟨13,0x37ae2660780184092029,38,0xb101a2026c06c0005007f009e082c0220040023800341e8003b04460890216800b03a410c0219025104080ec01030225002a00040018000024a0f4c2140016086810c42160010⟩,
⟨10,0x1bd70780184092029,38,0x9b00bf0014009c02780b8041600f8022004002380d2c0ab000d03a410b42180432044a088c00a812500760ec0103000304a208100008000079a0f402140016086810c42160010⟩,
⟨13,0xc2028,11,0x10c02168114023209401020001000010a00c10010⟩,
⟨10,0x3c00c2049,24,0x32c07480bf8430008e10c81120436087400281d80206000609401288204000200000068431085010b00c10010⟩,
⟨21,0xc2048,14,0x13c043002fe06300c6825004a208100008000030410a02160010⟩,
⟨23,0x6ea8182061,17,0x1d2032c10d81d8020604a20054218027804a008100008000085810c42140010⟩,
⟨30,0x3040c2059,17,0x27e033207480ea83b0040c094400a843004f009401020001000010c42160010⟩,
⟨31,0x6c8f4dc061,32,0x21005dc01582d701900ef01dd03ac06fe0de01b68276078e0818001825004a2000000682ba001400541020001079a10e800b801e02fe06082140010⟩,
⟨38,0x34dc26707a01f40c2019,55,0x59c101023106b002e81a583d9004e07640ed8056077a0728115836c08360c1002403fe01dc042015d006a01ac0090069802b001a0f3421d001700060ec01b683c1003e0dfc06f0251086009e012802040002000000f0206001400540bf8428030400402188016⟩,
⟨38,0x1a6e07283640c2019,67,0x21c026808b034e0a5819f02c103260098116823002f20e941b003bb049c0f50210810307c4100407702ba06fe01a806b002401a607600d001db00ac0ef41e0836d08360c10084002b00900f3421d000d0760005c06f0251086009e000f017f040c002800a81ca003e09401020001000600002178182086200402140016⟩,
⟨40,0x1a6e0f806402000e80738340140061,22,0x19d832f0688098c15d000a002a0810024001e0006000000083cd0874005c0bf800d076008182140182⟩,
⟨38,0xd3703640c2019,62,0x101023104600d341aa834b01ba08b00dc0028076a00980ed83e200ac106020083fe077a106c08180ee06080dfc1b680d302100378035002b01ac009012b82510574002800a843004f00f54024001e00060f3421d001702fe00341d802060782072800f8250040800000008182085000582188010⟩,
⟨38,0x69b81b2061,39,0x9640dc03e3011602002058006009c067816c81bb0190030406280260760081812802510076003400180000574002800a820400020f4c21d0017003c05fc00f8016085010c40c10010⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨12,0x34dc061,67,0xce817c034502b805e017f0417080209b012c03fc07c40f7c12c839c0700022c0d70055000c06e0099800c0376069c04080c4018202fc062800b087003780cf03c506f0009800f8048003c0f4c1e6843a002e10c013c02ba02fe0ec0103025204a009441020001007600340018000001400542140182002010bc00b0431⟩,
⟨15,0x2c00c2018,27,0xa406403b0040c09401e382be001e0f4c21d0436086410c02168126001a074c128800c000600000050015040800040080016⟩,
⟨3,0xc2019,39,0x6880d801db0172063c0380072008a00ac06c002700760acc128000a076008181e683d000160f4c21d0436086410c0216800303a609441020000000204980060015001a00582140010⟩,
⟨0,0x61,21,0x330056e0ad800780c200060acc218042d0018002800a82500408000400003b0040c10a00c10010⟩,
⟨1,0xd9,2,0xfc0000⟩,
⟨2,0x4,2,0x10000⟩,
⟨3,0xe006402c4150018,15,0x8dc15483da018e09000b5817f03f207e80fd8010085000000c10431⟩,
⟨10,0x1a6e06402c4052018,54,0x18a0348041e0ea41cf004304b004cc0ca843801880f0418b83c5078e09f40928412083a10500c603d307a00f341ed83da086010e8145825704aa09fc0f480c9018e0314067834705c810980bf84270294000c09800020020000421b8431085800000c10428⟩,
⟨11,0x1ac907083201820a8,8,0x7b408e0120027705c80f1c2190010⟩,
⟨12,0x34de09803a01a00ca05a02200e804800d,10,0x450109009210e821b0432086010b40c10002⟩,
⟨13,0x21c07c83d01c20d706402dc1620af054026010e049,8,0x27e0adc1a8028b08320f680a50010⟩,
⟨13,0xc80588260052018,50,0x1fb814f001a0cdc09d03bb021e0834104800c0266001802703a6037a075c0aa80bf018a0308063003b023c10e421703c700ea056403c83d0087410d8219014a024c06340bf000b086010b40050003026000402148016000406082188001⟩,
⟨15,0x43a0f9070835c1800b8058826410e029,17,0x2a50264107813582db05920bc817f8258026604c0153024f05c20f9c0008010⟩,
⟨15,0x6a744cc21d07083001700b104c821c092029,34,0xf700220762008005102a5012809ac0ef81db034007601f302ca03ae09bc1d083a6001e0b841f3813007840f1c219043002fc0a981278000000200080080182⟩,
⟨15,0x353a26607083001700b104c821c092029,19,0xb841f4827006d40ef81d882a508320fd41f2000f049e04c01e103c7086410c00008010⟩,
⟨10,0x6402c4052018,47,0xb34161015105a604cc0aa83a602ba075c170816303be0dbc1f503e407f41090121824004880918007800d02fc002c089015a00ea01e41e8043a086c10c80ab0430023c04980c6842d0014000c0a50130000210a40c10016⟩,
⟨13,0xd648324150099,12,0x3e60b9017402e9078e07f41e10432048a09500000010⟩,
⟨13,0x324150099,16,0x3d40d780fd02e205c805fc2168430001a091412a0428000010c40c10010⟩,
⟨15,0x36460f9064830417e0b1048021c058029,18,0x3b043a025810d80a501cd02600d1c1ad03eb06bc0db41bd01e8002c10c40000001⟩,
⟨4,0x1baad916b233460f907b03c01ae0c905d028012008702a80c0048011,39,0xf28002006400a0004c07b01a705fe09cc168836701500e5810e842704a4095c1ad03eb06bc0db41bd01e802fe10b421803c1038a00940010016085e00042188434085006080000010⟩,
⟨4,0x1ac807c82c4052018,52,0x3d6032c0d3807700100f4021d0004026607200eb01bc001e04e40bd0402065e0cd41af035a04c00db41bd014a039a00ec06800c9018a03381a3808d084c109c06881e8018e0034005013002fe10b42180000000210bc00b0002086206082140010⟩,
⟨4,0xd6402c4052018,54,0xf703e807f60fe00a7833900cc0e300d38133013c002000e81c8013810e821c01d603780f040970222078c0f141e3800401a202340f40347019c02fc0628426018e05fc213842d0860073401d800d001404c00000001002000582178002085010d02188182⟩,
⟨19,0x35920e806082a0130018,8,0x18e09dc0fa03c7086400042188000⟩,
⟨21,0x8002c4052018,66,0xd2029d05e807ac1a4839901960c50204040705fe0a9420c827c06c60b441a7035404f60d681e1025204aa095c12881c50698007006700bf02940f1c09983a603ae0e300d40008011a0318213003b037a03140bf043a086c10c8216818000260e5c006813003fa00100050000000210c40c1042b000400580080428⟩,
⟨4,0x2c4052018,40,0x45e02a40538156028608c4020812b044a0ec81d983b10464005404680bf018a1098063018002fc004c1e38436072e07f41150432000800340050130029400080080431000210ac0c10000⟩,
⟨10,0xc90600260050018,10,0x2120246019e0958213011502fc00400c10428⟩,
⟨19,0x197706082c4130018,5,0x4260234033c0668004⟩,
⟨21,0x6082a010e028,5,0x42d0860046408b8428⟩,
⟨10,0x6482c4130018,8,0x2a09581230424002600280020010⟩,
⟨13,0x192099,3,0xa480068010⟩,
⟨10,0x324162018,2,0x6800a⟩,
⟨19,0x2c4152099,17,0x432044a10c00f2042d03000c6818e02a6048409101460253000010ac0c10010⟩,
⟨19,0x2c4132018,8,0x5c8000c08a8013000800280c10428⟩,
⟨3,0x2c4150018,10,0x218000b085a000c08a8119000800280c10428⟩,
⟨4,0x3041620a9,7,0x10c0219042d078e0c741910001⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨12,0x34df9bacd1837c13008703a01a00b405002480e8060011,25,0x20a001800500c38064035803d81cf02ff03f60e980eb83cb00fa0f4c21d0436086401380de8430085a000800b0000⟩,
⟨3,0x162018,75,0xc281c2021a033405040d78213030e08481db03ab05a200302018231083401f40e002d0064a0f5c1e98023014201740ce813f0874095c129004e044a0f1c21b03a2048c06f41e10432074c025021204390860075c067831e031a07ec2170228085a02fc0628426018406000bf000405260a50147000301a0004c005014a0000000400b0002002010a00c1042b⟩,
⟨10,0xd37835c1620a9,19,0x1064192831b0762088c15300ec051c000c0fd8435078e10c8218042d000210c40080000⟩,
⟨10,0x6b8300162087,51,0x43809d02a402ba0ce01fb02a6062a106420f0251042008280568391025a08600388073026600c006a80d40076036008a800a0294009000181fb087210b81e383d0087410d82190430085a060012a8257085206080080016000410a02158000⟩,
⟨9,0xc005882a0120087,54,0x87031506ae106409c0135042008281a98218001200f4021001c0066035406a00d8022a05280768003084c0f1c1e8043a086c10c812a825703b010a80ae816a038a0e840e681610128077c0eb83a6001410c0216818002fc10a00c10001002c00082158010⟩,
⟨12,0xd37e9001620a9,10,0x111831e01d8000c21a8432086010b42188428⟩,
⟨9,0x300162087,22,0xad80d500120454006015d02d405840e281d707420e98005014a039a000c218042d030010a00c1042b⟩,
⟨9,0x1800b1,17,0x1e4022a089406a823f001210c821801fb085a06000a5000300000608214042b⟩,
⟨10,0x34de0b1,23,0xdb411f0397078e0df400584320230045021800d503f610b40a50003068e00100048001086210a00c10000⟩,
⟨11,0x162086,12,0x46a0ae41ed0424048009180768003000800240050010⟩,
⟨12,0x6c881f00b1,16,0x7a010e801883c6078a05280018347023200280020009086800082188428⟩,
⟨19,0xfc035c1920b1,24,0x7a010e801a0359075c04cc0a5011906f403941b6800c01c80028005800300080024001042808620004000042b⟩,
⟨20,0x870162090,46,0x21d0076072c08601b283a402f40e80183001302720fac197833506ba09801b6837a00180f04072028b0832103c1ff03da02940734076811900080024072800b000600281530016086210d0000818208500000008042b⟩,
⟨19,0x364421d0fc03e41920b1,19,0xd941d2039207400ed0009835b06f40394005800300140db400483c1000210c42158000⟩,
⟨21,0x36440f907403581980c905e02c414008c,29,0x22e06960e7417e81db071a07740eb01e7053007201d001cd084e0fb80bd040206bc0db41bd00e50016000c0050009000010c42158182⟩,
⟨15,0x7c8324162090,69,0x156073405601e482c605ee0b2c0f8029506140eec18a0348073a0be0179039e05fe0b4416801330744005413983940808107020d00130782003c1870333053e04e40bd0402065e0cd41af035a04c00d1c08c800404a4095412b82a607f8105020f830607ce00501bd00e50016000c005036d00120004000001008620608214042b⟩,
⟨15,0x3e4162090,17,0x41d07b609f4145800f01da0d1c002000901ca002c001800a002010ac2188000⟩,
⟨12,0x1f00b1,2,0x603c7⟩,
⟨3,0xb1,22,0xcf83ac04fa09d40c60251001e0030218027f01ca002c0050004068e0024001842c00200000218842b⟩,
⟨4,0xf90708320182091,8,0x2da09c8158036d06f40c8c0c10003⟩,
⟨9,0x36460e10640300122086,49,0x2cd05840544169813302aa044806903a600f001d411c00eb022a05740eb8149033a0790159016303be05f411283e407b410741fd0424047e0900122024607a010e821b017e031a10c02168180000210a400b001008500608000042b⟩,
⟨10,0x37561f807c83d01e00e106b83001700a804c021c0e2049,25,0xd8007202fc0b0014c02be0518118013f07640dac099843a02fc0738218042d030000ec08a842800040608000842b⟩,
⟨10,0x6c8c3f00f907803841800b8054026010e049,22,0x178146018a05840eb83a60014017411283d0087410d80bf0228086010b40c00115000410a00c1042b⟩,
⟨11,0x1b230fc03e41c20c005c024410e049,20,0x68810541b1036a05800ef81d8800a086010b41e1842e0300093c1280003000200400c1042b⟩,
⟨12,0x1b230fc83e41e40f10708280122087,20,0x5380a7815001f00686099012d02c0077c0ec41f183de083c105820e0411083a00040000003⟩,
⟨15,0x1e00c005402600e2054,14,0x6a80c5028c06f40b0017e039c10c02168180022a10a00c1042b⟩,
⟨12,0x36461f907c83841800a0048821c0d0049,42,0x105005b00f80af40dc01ac04b20e78097808b0742001802701c5001e089400603d3087410d8218042d078610b80c0025204ae093c01d811504a010641f1841e00040058001800108500608008042b⟩,
⟨12,0x1b230fc83e41c20c0048821c0d0049,9,0x12800180fac20f011504a010a00c10010⟩,
⟨19,0x1bd706002d80aa04901c00c405c029,20,0x414012c022014c02be04d009a8089000c0f400c08430085a060001d80020850060800b042b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨9,0x1b2307c8384190091,42,0x8802401120554062813502ba05a80de816000260440039007906980568005800c025a00ec08a8250049e00240e70430031a08a0216818002fc00101e8043a086c0008214818208500058008042b⟩,
⟨11,0xd9183e41c0091,19,0x30411d00e606da07d40fb037804fc10c00bf81f903fa07ec0c10003000000042140431⟩,
⟨9,0x6c8c1f2091,20,0x1d6033c1128426047e06000bf0092051e0944006833f0012002c0558428085606080080003⟩,
⟨4,0x7c8384182091,3,0xcfc0020003⟩,
⟨4,0x1f2091,11,0x100bf842d086007f02190009086200002140182⟩,
⟨9,0x3e41c20c1,15,0x10741ed827d051605b419f836d06f40c8c15382e4000800400c10003⟩,
⟨10,0x3e41e00e106402a0130087,24,0x83a0f6c005028b031a056803c8121000804b41e8043a086c10c8218042d030004540048010085006082158016⟩,
⟨11,0x7e41f20e105c026410e029,23,0x96017f813305e409bc16482e105880fac1f30419083c0a9800203c2086010b40c00009002000040c1042b⟩,
⟨12,0xfc03e41e00e106b821c092030,12,0x27e05001e8043a086c10c8218042d030000240c1042b⟩,
⟨17,0xcc83e41ee0e106a833416e094,5,0x35605900f941f20001⟩,
⟨10,0x1f20f00708320150087,49,0x26a03b80044177802002aa051404a015d0320077c0d001d802c20b280eb83a1074c0030005800a02b4017403c811e044a0484153000402fc08a01e8043a086c10c8218042d031a04b408a818000120004001042903040058214042b⟩,
⟨11,0x4001f20e8070826410e029,15,0xb3816202f005e2002c17182a6000810c02168180001200040c1042b⟩,
⟨10,0xf90708320150087,37,0x94013e077c0b0807903ae05681d30361026210741ee03db0516002c1df03b1001400100bf03c207a010e821b0432086010b40968115030000242140016000200400c1042b⟩,
⟨10,0x7c83841900a8,6,0x1ed0237048000280020010⟩,
⟨11,0xd378384152086,7,0x8940f2023f086410c02168000⟩,
⟨12,0x7c83c01c20c8,41,0x30806cc006409f8094085400940e283a6019e03080de81d7029003b00ed0225054c0010213017e031a0cb421903c2086010b4190825504a6002c0c000090014000c000800208500608008042b⟩,
⟨10,0x3e41c20c8,47,0xe8c16383a106640c3c1d5834204f40cec18c03b6065c0b30188040304f20c44184841a083210542098366063e0ca01b503b10018095c12a800b06420cb400502a6000810c81e10430085a06000048001000600400c1042b⟩,
⟨12,0xf90788384170087,43,0xbec17c83a203ee07c01c3038708060cf420d041906820ee01b103b606880d001400415081c0d9c1b5035a054c00101ca8432078410c021681800012095c1d8838e001400000008003086200400c1042b⟩,
⟨17,0xf907082d810e05b,23,0x7004c009203be0584153000402fc10e821b0432086010b40c0011504ac0028004800208500608008042b⟩,
⟨12,0x7c83c41c2087,40,0x70c0cf01a00280082c1010201841c083410641c88133038a0e980de81d700220d30006038e07620a98002039508640f08218042d0300095c08a825600140024001800108500608008042b⟩,
⟨8,0x3e41c2087,53,0x230010c00481d9013504f8043c1c6020d041206a001d000802b402fc062808d00f2003c03a80d502560894090800c0076045412b0004084c05f81140439085c0f4021d0436001a0e540050432078410c02168180001200080c1042800020058008042b⟩,
⟨8,0x1f20e1,13,0x3da046a002c1200008001a00280c00009000800402158182⟩,
⟨4,0xf9,23,0x31c0b900e6048407d40fb02a704fc10c00bf81f903fa07f00fd8008054c00100018182000000042140431⟩,
⟨8,0x1b23,2,0x1e38004⟩,
⟨9,0xe0,4,0x3f400002188004⟩,
⟨10,0x1b7d,4,0x78a10c40040004⟩,
⟨11,0x1baa,3,0xf1821a0004⟩,
⟨12,0x1ac9,2,0x2190008⟩,
⟨13,0xf3,3,0xf042188008⟩,
⟨15,0x1b4f,2,0x21c000a⟩,
⟨17,0x1bd6,2,0x21d000b⟩,
⟨18,0x1a9d,2,0x218000c⟩,
⟨19,0x111,2,0x1e58011⟩,
⟨20,0x119,2,0x1e68011⟩,
⟨21,0x11d,2,0x1e70011⟩,
⟨23,0x129,2,0x1e80011⟩,
⟨25,0x149,2,0x1e98011⟩,
⟨28,0x14d,2,0x1ea0011⟩,
⟨29,0x171,2,0x1eb8011⟩,
⟨30,0x1a6f,2,0x2168012⟩,
⟨31,0x19bb,2,0x213801e⟩,
⟨32,0xc0,4,0x2fe10a00c1001e⟩,
⟨34,0x19a5,2,0x213001f⟩,
⟨35,0x99,3,0xb900048020⟩,
⟨37,0x57,6,0x310431001000500010023⟩,
⟨38,0x67f815802c,2,0x9c0428⟩,
⟨39,0x690015c02e,2,0x9d0429⟩,
⟨40,0x35e80d6,3,0x7200128431⟩,
⟨41,0x1c8064,3,0x8300078434⟩,
⟨43,0x270038018,3,0x2f40110023⟩,
⟨44,0x3400c0052026,3,0x1d400b0017⟩,
⟨47,0x2020ff,3,0xdf00048020⟩,
⟨48,0x1fa0bd,2,0x1b88020⟩,
⟨49,0x2020fd,3,0xdec0100009⟩,
⟨51,0x3f41ba09d,2,0x17b8009⟩,
⟨52,0x19804c,3,0x69c217800c⟩,
⟨56,0x1f807c,2,0x118000b⟩,
⟨36,0x32015,2,0x120002⟩,
⟨57,0x10007103701a00a0030,2,0xa1001d⟩,
⟨58,0x1fc07e,2,0x118800b⟩,
⟨61,0x1720a9,2,0x1900020⟩,
⟨62,0x142091,3,0xac00048020⟩,
⟨63,0x2a4122087,2,0x1280010⟩,
⟨64,0x3e010007883b81d00d0,2,0x1a20003⟩,
⟨65,0x324152087,2,0x12b0010⟩,
⟨66,0x324152091,2,0x1478010⟩,
⟨67,0x324122087,2,0x1288010⟩,
⟨18,0x190048,3,0x6302160012⟩,
⟨69,0x1e008003781a00a0,4,0x3e200000048001⟩,
⟨71,0x1e006f03701a00a0,4,0x3de00240008000⟩,
⟨72,0x78033410006783341740a0,4,0x3da00240008000⟩,
⟨73,0x37419a09d,2,0x17a8009⟩,
⟨5,0x22009002800c,4,0xa00580010011⟩,
⟨76,0x68028012408c044,3,0x1f400c8016⟩,
⟨80,0x1e008003701a00a0,4,0x3e000000048001⟩,
⟨81,0x1e008003781b80a0,4,0x3e400240000001⟩,
⟨82,0xe806c0340194088024,2,0x848011⟩,
⟨84,0x2fc16e0af,2,0x19c8020⟩,
⟨85,0x37c1ae0cf,2,0x1cf0009⟩,
⟨86,0x3fc1be0d7,2,0x1d48009⟩,
⟨60,0xca025,2,0x1e0002⟩,
⟨87,0x2020f1,3,0xde40100009⟩,
⟨88,0x3c41a2091,2,0x1600009⟩,
⟨89,0x2020a1,3,0xc140048020⟩,
⟨77,0x134092045,2,0x268002⟩,
⟨90,0x32ee018,3,0x33c0110023⟩,
⟨91,0x19c04e,3,0x6b8006042f⟩,
⟨92,0xc40320150086,3,0x8e00118010⟩,
⟨93,0x12e087,2,0x1290010⟩,
⟨94,0x14e087,2,0x12a8010⟩,
⟨96,0x18e087,2,0x12b8010⟩,
⟨97,0xc40320120086,3,0x8d80080023⟩,
⟨98,0xc402a0120086,3,0x8d40080023⟩,
⟨99,0x344192091,2,0x1480010⟩,
⟨59,0x52025,2,0x1d8002⟩,
⟨78,0x154092045,2,0x270002⟩,
⟨79,0x194092045,2,0x278002⟩,
⟨100,0xe206e03601a00a0030,2,0xa0801d⟩,
⟨101,0xe805c02c,3,0x4d8214001e⟩,
⟨102,0x690417403a,2,0xaf001e⟩,
⟨103,0x150028,3,0x464214001e⟩,
⟨104,0x4420ec05e02b414808c,2,0x14c8003⟩,
⟨53,0x6802a812408c019,3,0xd400c8002⟩,
⟨105,0x35ea05a,2,0xeb0008⟩,
⟨107,0x65dc03c01c,2,0x77801f⟩,
⟨108,0x1e0070,3,0x8880020434⟩,
⟨109,0xcc064,3,0x8202140004⟩,
⟨110,0x284038010,4,0x12000880100009⟩,
⟨111,0x1ac0d4,3,0xe802188008⟩,
⟨112,0x6802c013c092044,3,0x1fc00b0019⟩,
⟨113,0x4600f606b831813e087,3,0x9c40008009⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨106,0x5801c007c032014,3,0x1a800b0014⟩,
⟨114,0x3380cd056828013a094,2,0x1628009⟩,
⟨115,0x76018,3,0x2fc011801f⟩,
⟨116,0x6401e20cd0500274122087,2,0x1310003⟩,
⟨75,0x6502a80f0070032,3,0x12c0088002⟩,
⟨117,0xb6018,3,0x314011801f⟩,
⟨118,0x16c036,3,0x550214001e⟩,
⟨119,0x44a0e807302e01520a6,3,0xc480068003⟩,
⟨121,0x32ee05b,2,0xef801f⟩,
⟨124,0x38019a08002e816e0a0,4,0x2e806080100003⟩,
⟨125,0x278138018,3,0x32c011801f⟩,
⟨126,0x1c40d2029,3,0x4a80020428⟩,
⟨127,0x3880e8062029,3,0x47c214001e⟩,
⟨123,0xb603400e8060029,5,0x7b002c00782140017⟩,
⟨128,0x4801c40b6031,2,0xa3801e⟩,
⟨46,0x3400c0052019,3,0xb800b8002⟩,
⟨129,0x27813805b,2,0xee801f⟩,
⟨130,0xba059,4,0x38c00942188008⟩,
⟨131,0x67024811c070029,2,0x918017⟩,
⟨132,0xe003f41520a0,4,0x60000800018009⟩,
⟨133,0x6524120021,3,0x41c011801f⟩,
⟨134,0x32ee0a1,4,0x60e007c0048020⟩,
⟨45,0x3400bc052019,3,0xb40010017⟩,
⟨74,0x3300e205c028013408802d,3,0x12800e0002⟩,
⟨135,0xf002480dc060029,3,0x47000b8431⟩,
⟨120,0x3400dc060029,3,0x1e000b8016⟩,
⟨136,0xa904801c4062018,4,0x17c0608011801e⟩,
⟨138,0x11204001700a0,4,0x2ee000c0c10020⟩,
⟨140,0x320150069,4,0x42c10a000f0004⟩,
⟨142,0x1c008002dc14003a,5,0x15c003c06082140003⟩,
⟨143,0x118840016e0a0,4,0x2ea06080100003⟩,
⟨122,0x3400e0060029,5,0x7a002e00580078434⟩,
⟨144,0x10c018,3,0x31c011801e⟩,
⟨26,0x1b807c032011,3,0x6800a0002⟩,
⟨68,0x33812406e029,3,0x11000b8002⟩,
⟨145,0xd00550280124088019,2,0x6c8019⟩,
⟨83,0x7402e01600aa049,3,0x14c0088002⟩,
⟨146,0x176018,3,0x338011801f⟩,
⟨42,0x2a812403a019,3,0xa80088002⟩,
⟨150,0x32ee03b,2,0xb1801f⟩,
⟨151,0x27e13303300fe07d,2,0xf28000⟩,
⟨152,0x9982000b704f821c0f404c,6,0xd0800c085e00240008020⟩,
⟨147,0x6524120010,2,0x498022⟩,
⟨153,0x46010006a034014009f,5,0x1ec000200000068009⟩,
⟨20,0x3580b4018,6,0x620014001010c400f0023⟩,
⟨154,0x14205b,4,0x3bc008000f8009⟩,
⟨34,0x64821c030010,3,0x2340080022⟩,
⟨95,0x7103401940aa04d,3,0x17c0010011⟩,
⟨7,0x65024809003a011,4,0xe004400b0002⟩,
⟨141,0x32ee0bb,2,0x1b8001e⟩,
⟨19,0x65dc0e205001d0080032011,4,0x12a10a000f0013⟩,
⟨149,0x3c41d20c9,2,0x1c98428⟩,
⟨155,0x38010005c028003c01c,7,0x3b800f001f004006082140003⟩,
⟨70,0x7802000fa0710280124074029,6,0x2304310850004400f0002⟩,
⟨157,0xe206802d0160092011,5,0xa30032003c2188008⟩,
⟨6,0x2a812404800c,4,0xc000800b0011⟩,
⟨158,0x1c008002e0140018,5,0xcc0006008000f0023⟩,
⟨159,0x2240e006681e20a9,6,0xbd801e00120608001842b⟩,
⟨160,0xf807002000f1074034015e0a0,4,0x2e606080100003⟩,
⟨161,0x1e20de0500244118087,4,0x4b600240100001⟩,
⟨162,0xf106f0280122086,5,0x1e6001000000100001⟩,
⟨55,0x5402400e2019,6,0x1b8428002e0028001001e⟩,
⟨14,0x6881a00b0049,9,0xe00320024007842f002c003021a0002⟩,
⟨15,0x3500f006402e8122069,3,0x8540020431⟩,
⟨22,0x2fc16e0ac,4,0x66210a000f0020⟩,
⟨25,0x120070,3,0x870010000a⟩,
⟨163,0xcbb02400a2049,4,0x32a10dc010000a⟩,
⟨164,0x3f012008003f81c40b6051,2,0xda8004⟩,
⟨31,0x8002a4122086,3,0x8e4010001f⟩,
⟨165,0x784120051,3,0x6dc0008009⟩,
⟨35,0xb4054,5,0x1bc004610c40040009⟩,
⟨166,0x142018,3,0x3440048020⟩,
⟨156,0x8081c4052011,4,0x13800800048431⟩,
⟨167,0x7883a01920be,3,0xdc80048020⟩,
⟨168,0x15207102d0140092019,5,0xda001200800000431⟩,
⟨170,0xce05481c4092019,2,0x6e0000⟩,
⟨16,0x21d07b03781ae087,3,0x9600008010⟩,
⟨0,0x2a4120070,3,0x78c0100000⟩,
⟨21,0xfa0550100074028011,3,0x600010015⟩,
⟨24,0x7102a8124032011,5,0x1b000410d00020431⟩,
⟨1,0x8c033410006682e8140091,4,0x55c0024000800d⟩,
⟨13,0x1c40d2049,3,0x6700048003⟩,
⟨12,0xcc02e0128092011,4,0x42000800e000c⟩,
⟨11,0x10103881a00a0030,5,0x1440012002c0020020⟩,
⟨4,0x2000fe0710340140074030,4,0x27c007400f0004⟩,
⟨27,0x3200a804381c0092018,4,0x1860024001801e⟩,
⟨3,0x644140087034016c092029,4,0x24800240018020⟩,
⟨8,0xf003e81c4052019,7,0xc800f0008002200280010025⟩,
⟨2,0xf005402180e2019,5,0x36002e00780050002⟩,
⟨9,0x11204001520a0,2,0x180801e⟩,
⟨10,0x190086,36,0x2ac035c0ca003a00d400e0036002f012201ac0078084013e007c06d804e0054018402e001204840fcc200824407b409001f50243004802400468086004601e42120246⟩,
⟨15,0x152086,28,0x34055803580a9002a004c1e48038005e0214049808400000024021024208021080122002401200258043002300f21090123000a⟩,
⟨2,0x1e0086,4,0x401b0048000f⟩,
⟨2,0x86,30,0x17c03750132023802000a20140029c04a80570004018c031000f001407140118086012c01e404683da082e10041fe8424048a09001220246⟩,
⟨10,0x97,2,0x2e8002⟩,
⟨15,0xa7,2,0x2f0002⟩,
⟨17,0xc7,2,0x300002⟩,
⟨19,0x1e20910340154048019,14,0x2a80a100b6022c038006f000c036c02701c5007c00480218002⟩,
⟨3,0x2000f104881a0052019,26,0x4c007602ac0204022007400da00d0027804d000a0224032800303b605840118013005a00b8012003b007c00480218002⟩,
⟨1,0x400150070,38,0x1c0097006600e81ce834b00fa014002b0055000201f004c8410080200401f38133038a0f8c1f083e207be0050011801b00ea0248001808c0024010c01f0058003201b00338002⟩,
⟨3,0x8001c4052018,38,0x2f806d0068043c0390027002c0150166815202a20fb403e83f907fe01c4045008e011e056803c002c00f601e8099807f0028008c033007300ea0248053007e001e00280088002⟩,
⟨1,0x2000a8,19,0x20c03680350096008c009014c02be0584021807f006e00b806b000300fc00040338002⟩,
⟨1,0xa8,20,0x2ac0650043804600fe004803980220010027001d003800d800bc0188057046400040338002⟩,
⟨3,0xb9,2,0x1e8001⟩,
⟨5,0xc9,3,0x1040010001⟩,
⟨2,0x91,3,0xfc0010001⟩,
⟨0,0x70,3,0x10001⟩,
⟨8,0x48,2,0x90005⟩,
⟨10,0xbb,2,0x1530002⟩,
⟨13,0x69,3,0x340040000⟩,
⟨9,0xce018,55,0x1a0013029a009400cc018003400a200e0024005504320ee4186805b00c800e403b8029030e062010a020e002810a80330073009801380118082013a025003a800907ce0ff81ee83ff0822100404f000b0146016804400a6000400000050001001a003c0018008⟩,
⟨5,0x18,35,0x68c024808b043400ac01a000600a4001c02f803c041e01b40048402013c0700005809d009c071405180940046022002d0075014c0014004000d0000000c0010001⟩,
⟨6,0xce,5,0xaa000000200008005⟩,
⟨7,0x200055,18,0x228055014a01b8007006f0122013800c002a01b607140030002001000340028000⟩,
⟨3,0x100,21,0x4808220f9c006040107fc025004d80790134068007980fa03b0008c003800a000c00200010003⟩,
⟨7,0x81,2,0x1190003⟩,
⟨9,0xfd,2,0x188003⟩,
⟨10,0xff,2,0x178003⟩,
⟨3,0xa1,2,0x2c8003⟩,
⟨11,0x7c,2,0x1c0009⟩,
⟨10,0x7e,2,0x1d000a⟩,
⟨4,0x5b,10,0x200a4010005840038000001400340048002⟩,
⟨7,0x54,2,0x118004⟩,
⟨9,0x1af5,2,0x348004⟩,
⟨0,0x50,6,0x540005001000000008004⟩,
⟨1,0x59,4,0x1b600200028007⟩,
⟨4,0x75,3,0x7100058007⟩,
⟨5,0xd6,2,0x140009⟩,
⟨9,0xd1,2,0xdc0000⟩,
⟨0,0x1e1,3,0x2940010000⟩,
⟨1,0x5c,5,0x53001000040038004⟩,
⟨2,0xdf,3,0x1540030005⟩,
⟨1,0xdd,2,0xf08001⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨0,0x0,6,0x238009000600000008002⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<1083, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank84691) j)) : False := by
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
  have fin : get4 s9 0 = 0 := by rfl
  have done := g9 0
  rw [fin] at done
  exact Replay.refute done
end U25CarryPilot
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
