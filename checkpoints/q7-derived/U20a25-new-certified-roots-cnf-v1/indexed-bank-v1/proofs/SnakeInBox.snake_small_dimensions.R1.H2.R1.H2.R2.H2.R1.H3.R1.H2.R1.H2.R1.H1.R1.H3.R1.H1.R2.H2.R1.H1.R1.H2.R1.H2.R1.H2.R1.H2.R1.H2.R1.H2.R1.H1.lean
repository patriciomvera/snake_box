import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<100 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x32dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060304b332880454200c070703018902d02d2fd501fc0309180f0c780b06378a042510030906025b33a10401a4040c030306090201ff030c0210010e050c2c0a0336ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010102b30180082f090153070103da2f86039a1809390e45080101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,534) else (if page<2 then (0x2e9019d329b45090324070a071f0b02318a018008391f1816070202a101a916320107100313090230a102a30180372830060301b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c046007095007022d33d901cf020f050601bd01cf020d0210010e080301872f34bb0264071110080501cf140d030501b55a32a550018707100706018732ff01e0030732a701de020801a708020e0208060401e333ae2901861205062d33d901e003071b028301ce12040735b902100107074107022f8602f033101f0f131639090236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c0300f031e050230a102bb01801f10410603318a018040200404318a0180411f1805032d02a530e61f200801990704019c2f8502bb018004062eea1b02bb166a402010080302bc33a2090f0702172809061a190e190c04181102070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0903050f00,579) else (0x19d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b06032f8502b308019f100a271007090301e118060303338d03d8380319010408080231881f1c044557290703019d2f8602bb783718191008070a0201872d02a52d32a8045c35080303c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106050200,557))) else (if page<4 then (0x2e9019d3291280817030e100f080a170d03029030e11b02d9025808170f0210010e0811100813120101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070335b207120305018732ff01d709040632ce018901860210010e070301e0100b030401e001100a0405032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f050432cf018870070f0210010e08300b022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040434b37721010e050432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03002052c5b34c7071107072208090401c1300707040336f22d08030418060236ff01080604052ed41b02bb35018f05062ed41b02bb556f0319100f0c050b00,610) else (if page<5 then (0x32d458680f04033001cf12120c30060201e0130c032d05022008781f040333845020470917060301b302a530ae57101079010e08280b0201f92f8503ea0921050301c0010e12040301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f050336d7071110012e06033001a7190107072007032d33fb01b73018050302d232e01a030531d02020480f12011d080433ac097603020211070301c0011f010e050301c137020433cf781602100127070436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e190704338c02eb26090829280116090402d001072d02a5318a01cf04052f8602b23938300e12010e080a04019c2f8501fb10220e0180171908010f07210e0301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a120503048731f0602801161110080302ff30f9310197380504018e322f03042d02d032e019011d11070432f004b7020504a80f07090403048731f02018371009012f080a0301e32d01f72f850494120507080201c0011622040301c0011f18040401c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff2018030301140701019d31a9303818104f070402d2329118102e130e082909022f9002f8041f14240f1a0802019d2f8602bb78082f18070402fd2f8603b3081f1009010e191813050d00,624) else (0x348512080711050331b80180400116090603019d5b2eab02a3019008282e020f0a022e33e776060417060401ef010801bd2001b608120807120e090202a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050432b81f0f0a080116070433f8300801a7040501c01f020535b9130e0811050302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a022eef02b33d43412e060303d92f8602d31838100e2009090116180d03318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050201b730a102a30180371a3e070231b8019f18030431e740300e0a1806030189018734c802060617113014050b00,594)))) else (if page<9 then (if page<7 then (0x8040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f05032f8602a336011007200918053d0b045d2c02d131e118031d18070f1119090e083c1001432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e070202bc019d31a901803e21080735090101895b30e11b01d3304b0b0270070f0210010e11110232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf0180103137060201b5019d2f8602d3505f06033192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f08071907023193602067040333c6280f06220811070231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022eef02b35d2308392e070232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a064017050301b728081824050600,642) else (if page<8 then (0x1e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306010291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b0107051c060233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f07022f8602eb052a182919070302d22f86039a2117081907042d03ab30ae5710106910080432d3481f0504201807050a220808010e0f0201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e13384404321050210100202180840050400,620) else (0xe0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a050306010181060b00,348))) else (if page<10 then (0x31bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e0240070400,594) else (if page<11 then (0x30fe03d20f32040430a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a261804035b01b532f608305632070401b1102f030435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e090333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c1421060234ae021c20100102090315130554050a0a17201202318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f11020734ce0f021001200e10080201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d080700,579) else (0x400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d0701083802026201032018020230010310100202300103100808030140010320010304040220581e0206080120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d05022e2d01b3019d2f8602a30180223d0809300c0136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040301af1435030330df039b2908110503019d31a9724e2e0a0721080900,449))))) else (if page<18 then (if page<15 then (if page<13 then (0x22010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a102b2019d0c06290a0e080330a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c0301380820090400,479) else (if page<14 then (0x1e0100c03030638070134b024036410080102040517210c0102e9019d2fb0042501fb04050c01210c11030f03230903150f0716170203d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202e9019d31d97b05072d0a0a070203180d0133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b844230b0400,513) else (0x36e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c03050180700c030306380c0800,409))) else (if page<16 then (0x2eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b0e0700,410) else (if page<17 then (0x33af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018008100700,539) else (0x32914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e190602019d5a2eac02bb01802f1807042f8502eb204718090f081109024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e08110700,490)))) else (if page<21 then (if page<19 then (0x3903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca370920110500,498) else (if page<20 then (0x1c03b03011105020180403e0305018078020601c0380601050c1007012d33a901ff030e101a0707090436f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c01060399010603953804060e10140700,418) else (0x40090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806011110160800,442))) else (if page<23 then (if page<22 then (0x1b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101b402d22f86038a1019081f100a3f0b0101e0180703023c060101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a080202bc019d31a96818102e2108290a0133cd1051030232a73831030202ea40092d2b28060102f0435d230401019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a08030a760a1e180a1f1603060107180d0130a303a317086110060130a3028b01a81f083021070230a3028b01a8180f30060430a3028b01a827102009180802019d2f86028b01a8183f090810080a013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a0204180700,572) else (0x30a102d84318081f190f080202010331b958283709010e0702040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f28050132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012f8602b2018040010e11070202e9019e329f0910301018081f0a0134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105022d01e232c906774047010b0d0a2e0c025001a807120f0f06032eeb1b038a10191f0f0210010e200c0201872d31bc03a64838060301b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb4f030320200202201808030101c0010e08210502348859104e21200602338c03f301160404318a018d330f080a17070202be2e32cb437a1606022f8503cb1f0a160a07100709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204190600,523)) else (if page<24 then (0x3c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a0303200103081030190400,404) else (0x39801050394010503900105038d010503883c0311040231b60401830e100501047c60041b03060137040a012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c02021b0400,419)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x1e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c030638070234885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d3c0311101c0600,497) else (if page<27 then (0x1c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f07020960121c12012e070230851c02d85b5718060201c10e3005050e09070130a1039a191829160910080901308501f601f1182711070504200a000180010132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b421e0700,531) else (0x180601f0309053007010180601f03060b06020180601f060b01022d0801018902d12f8602cb261a0609180918210c032d32c31b01eb5f0808117f09010e0c0201b543319742021c1f1108032d33e9601f030e0729080132ac018047083005022d32de01eb203f080811205f09010e08210f010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060232ac0180470835050330a3320381180f07290508030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a110901019d319158101817101207500a0203f031bf3c4749050232e102c908018841050202bd019d2f861b02af0807110903151710091f28100330e60180063d0419060235af3c4738040333ae180f020f21470f120116110c020180403f030401c7041c18030e06020180470830050c0602019d2f86028b651b4048070335aa01072d34e93f081801a0060435aa0808317f050430a1028b01c003052ed7028b655b040535af010735901d3c403f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa0838018005050710200900,642))) else (if page<29 then (0x2eac02f04303032eef0390230303019d2f8602da4019050332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f03032020200301019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018001034008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132bb6f110f08491f0901370a010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa01092d34c95f08191f6009010730200c00,416) else (if page<30 then (0x3990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c8487703012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef02f0435720210600,453) else (0x1fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d0804032120240700,357)))) else (if page<34 then (if page<32 then (0x31ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030332ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020270300,468) else (if page<33 then (0x34a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f07090402300808030130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f0b035b2e01e0019d5b2eab02cb01020504031513050a22110f3e02081602349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c3350a1e60280700,462) else (0x19d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020334d0010433f601045d34b1020533d701050377020401b633a54f0f040333cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09060140060110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f02070731070134af020c640707020612090235a3070708040e2f070132cf01800870070906090a090235a3070f12012e06012d35b8020310010308010301e334dd02043485010433d70186020403970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c170702348901811f0f090a161808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f120e290800,446))) else (if page<35 then (0x1f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800,415) else (if page<36 then (0x1b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf040530e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d592e0a00,514) else (0x34ac3505051748171008012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c31900180470403019d2f86028b0180054218070201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f06220402019d01882dfe02bb01800504019c2f8502db57092f18070204872f8502eb2030171809010e0a0231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f0903180419300800,531))))) else (if page<43 then (if page<40 then (if page<38 then (0x3d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a20937691710310700,441) else (if page<39 then (0x31b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da0403330400,565) else (0x1fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c022011108030560360b00,501))) else (if page<41 then (0x32f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a50185180a160a370700,537) else (if page<42 then (0x32fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080135aa20204811050301f807050c040301fb04080911050234a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f050233d401f8071110010e11080101ff03020c0720060201fb041111040334b377020631ef181808180a0e0f120116090c015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633370800,528) else (0x4c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490406019d309101c03f09010710055b0a0231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d0f20380700,483)))) else (if page<46 then (if page<44 then (0x1ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d01203b0700,498) else (if page<45 then (0x2a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09081f0702019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c02019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c102006017132b417030633a50710380f0112170801039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe01090810203e0700,606) else (0x1e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0202d32f8502da110c140f5009010e0b0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f90859400700,528))) else (if page<48 then (if page<47 then (0x21e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a360703018a34a108170702030d0e02180502090906101102020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060202ea0d04381f0e13070334b3770f120116410700,516) else (0x4a0180201200102080102021002016020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c02020808700301402060410400,315)) else (if page<49 then (0x2d32f8502da40211721070302d22f86039a18200819010e09013680361c0d040120010308040c0301028f30e11b02db6f0503072109021b02cc02018c04031b02d10189030332c51b02ca20205006031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906010f070161081906023393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220470300,462) else (0x31fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b040001800101019d31d9503f04025b01b333c6221d050235d301032d35a8020331e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020335aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e767190601100601019d5a2eac02b3274019400802019e2f8502da11200f211718090f0b0103da2f86039a18092019070201f80712060a050220010308020e490400,383))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x1010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c0500,520) else (if page<52 then (0xe022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016010104d0400,406) else (0x388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f41374f0600,368))) else (if page<54 then (0x180010102f2285a03015b30fc02f101103106021807311041050107010441010310311f03022eef02b33d43081722070106022003011c01012f8602d318051b0f41070233d70f070161050302d22fa102b0260220400819090135aa2020480e140601411f0f130401080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411100502019c2f85038b2827100901570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b0103120601039801050394010503910105038d04031110540600,384) else (if page<55 then (0x2eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070034f2570200,392) else (0x1e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0a09021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032002025d0400,505)))) else (if page<59 then (if page<57 then (0x2060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a053b600c00,460) else (if page<58 then (0x801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c0301200878610400,349) else (0x30a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070001800101019d31d930203f050132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030335aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a908780809670600,391))) else (if page<60 then (0x34d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d70180030132eb0e12204908060133d70a0272040233ce09074037050233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a302416b0500,389) else (if page<61 then (0x384010202ec010202cf0102020202022d35ab02010180050135aa060218040235aa060a1066050135aa060238460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff730200,465) else (0x2b61e122104045602eb0e010910080608027901c02e0208071f0703018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e01090606021810019818101709080705040a0c0101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b00,490))))) else (if page<68 then (if page<65 then (if page<63 then (0x18801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060101870900,525) else (if page<64 then (0x180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0202c9100f11080710070333c907210f110117070f09027901e702080e18060307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f113008025b34a1030903090c0c07050a0a280d0231f3018801b61a0807110f210101870b00,484) else (0x2a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040501913f0a03060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030e0a07050a0a0709050a0a02510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090138010201c03806010523060220200801870400,534))) else (if page<66 then (0xa0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907050d01870700,436) else (if page<67 then (0x33c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c30070401c0032d03042d32fb01df0305338701d002052e2d32f901c01f050501c31c1108040331c401b60a1f120504070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102018071201870a00,497) else (0x1e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e2201870800,521)))) else (if page<71 then (if page<69 then (0x328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f03020c01880700,564) else (if page<70 then (0x150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050302b1071110080729070301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a00080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305074101880900,429) else (0x19d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f018a0900,454))) else (if page<73 then (if page<72 then (0x141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800,383) else (0x1e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a0502030107018e0e00,429)) else (if page<74 then (0x100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f03063801900700,399) else (0x4400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060102a103090319030d270402070b0101c020020501cf111c030306060102d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d129030320083801910400,382)))))) else (if page<87 then (if page<81 then (if page<78 then (if page<76 then (0x1bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb28170321040301960800600101084001950300,443) else (if page<77 then (0x29e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010333ef010401b53393020402af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c0190719060201990700,430) else (0x1e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c02010918019a0700,398))) else (if page<79 then (0x200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01020202019d030001e01c03030638019c0700,418) else (if page<80 then (0x8020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c019f0400,453) else (0x1f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140020201a50400,355)))) else (if page<84 then (if page<82 then (0x8043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e301032d34b8020333e0010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b060102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f03021c2001a80700,460) else (if page<83 then (0xe0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110043c01a90400,403) else (0x2e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa020b0109050301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e010230100201af0400,427))) else (if page<85 then (0x2b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202a5071f04020b110701328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb040301b30400,475) else (if page<86 then (0x1fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b00711030502b007070a0707041e080101f807031e031d060101f80703022b1101b80700,499) else (0x180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc030306083001bc0700,409))))) else (if page<93 then (if page<90 then (if page<88 then (0x2af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080401c50400,313) else (if page<89 then (0x208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e807011001c90500,338) else (0x80103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c030120080801cf0400,316))) else (if page<91 then (0x2d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c01d70200,373) else (if page<92 then (0x35b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a802030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b10c0201e40400,304) else (0x1eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f50400,290)))) else (if page<96 then (if page<94 then (0x1cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef02a10200,278) else (if page<95 then (0x1a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd0200,278) else (0x189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e602f10200,280))) else (if page<98 then (if page<97 then (0x5f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e03970200,252) else (0x4f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016303c10200,216)) else (if page<99 then (0x2b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e90200,228) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f90200,185)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6376 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6376, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6376,0x6eaf3a224b11804041e40e106c03541800a904c82400e205702480c0040010,51,0x243061c0ca82e085ae095416762d7c5b54a8509c8138a60ccc02180320aa42a437090411ec010c82178d7f31806308c6291ab269a4c5495a989c162a1b684ed09d40d863d50bb418e716d0317036f0ec631a0634c6c00d7631aa6348c6718c8⟩,
⟨1758,0x3757b22ce8892c1b40c005d02c413209003c015c092020,44,0x110e022c130825705c063a062e06de0c341b687aa06fc251e4ad4b2f0e202dee25c86bb0d7f069417cc9a68d7e1d8c6354c6918ce31905c6cbb417c01c5e4c5440b018016d0310c00c174f31ce6340c698d80⟩,
⟨1788,0x1babd91e7442000f907003681b00c005d02a413208a038815c060020,43,0x509cb6c94ce291a5b00a04940b223e3d3882d9059175a44003708fdd313a4ad47af98082a9e4c687598d4628f052287788da31c3a35d86b48d491d8c6348c6718c82ed0639c7178b6831a0634c6c01315⟩,
⟨6376,0x6c8c2000f907083681b00d505d02a4136099,6,0x947947829144ad4b381315⟩,
⟨6377,0x1ac711804001b40d806b0350170078,3,0x3c64b2e98a2⟩,
⟨6378,0xdd5ec8f3a210006d03601800ba054826c132078038815c060020,15,0x3e687ee93011ebe6038c7498e80df835fc8d598d2319c632098a8f21⟩,
⟨6379,0x1bd7d91e9bb3a224b07c83801b00c005482641200800388124060020,22,0x131049605c062f82100f600dc2522870e834a23564d34c6918ce31905c6c717861a0db42da0bb405f3⟩,
⟨1758,0x1babce8892c1b40c005d02c413209003c015c092020,34,0x73f09181c9c30d80e68f4e1e925adcb5b18eb13b41b0c7aa18ea1e42317836f09721aec4d346bf0ec62ed05f0040b018016d0310c00c174f31ce6340c698d80⟩,
⟨6379,0x6a6c3c014808003f41c20d806a82e0140099045021c0d006002b8124010005,9,0x2d11a522ff05f60e13038c41f8b3692b5⟩,
⟨6380,0xd646a6c46019a08003c81c20da06c02e814009b03881800a2049,4,0x195038046168d29⟩,
⟨6381,0xdd5e9bb3a20fc07c02000f00710340140074030,10,0x46c08871caa22cc4890f49122e2460be018e7⟩,
⟨6382,0x6eaf5919d112584001f00f207083681b00d505d02a413209003c01c40d004902080c0042010,41,0x90f278633b439a963b271e384c70b157b2cda59c8c768ed1122e63b0c04980320822eb856a03fb08606314c6818d331aa6348c6718c80bc05f00c738c711c5e1dbcc3f98ae251e4ad498a934d⟩,
⟨6382,0x3757b22ce8892c2000da06c02e813209003c01c40ae04902080c0042005,48,0x255059bc6540e5f300806ec0de904105a23d805fe18be092c038822d82e031dc3ac87570c5c28c035d8c62834a23563b18c6a97790ede5bdc94792b52cbc35fc7100e2f31a46338c641315102c0600ba798e731a0634c6c0134d⟩,
⟨6383,0x1a6e12583601520940430104042018,8,0x8b662f81fd8f60318a46ac9a6876f⟩,
⟨6384,0x3757a6ece888c043a1a808083e41e40e106c03541800b8054822010e030,10,0x4ea0fbe11c6552cb5b96b6291259c45b418a2⟩,
⟨6385,0x37afb4ed6467fb3a397711087803380fd07083601aa09403881800a204902080c0042005,27,0xdd044e83ad02c84a4c8e4138f1cbe1d0895413bb19da32a07090c2f185a34a4c6298d031a66354c6918ce31901dbcb39166d⟩,
⟨6385,0xdd5ed3b5919fece8e5dc4421e00ce04041fa0e106c0354128071034018009204101d00c0042005,19,0x22bc4438e5a11b639f848c091731e23d38b5c18d031a66354c6918ce31905f00c738f54⟩,
⟨6385,0x1babd6467472ee24b11088003c019c08083e01c20d806a830017409403c01c40d006002480c0042005,24,0x2c5a32a07090c2d1a525aa4c76959d31e263285598ad4318a6338c640eea16d01dbc7aa0eb21d5c3b18c6818d3⟩,
⟨6382,0x1babd9167444960da06c030017409904801e00e205702480c0042005,55,0x4aa0b378ca81cbe06ec0de82d117f8125807102e0086063c47590eae18b863c0c02180320e841047ee98ef31dc62e0c3f916a251e4ad4b2f0e202dee35d86bf834a23564d3476318d531a46338c6405e02ef238bc98a881603002da0ba798e731a0634c6c0076f⟩,
⟨6385,0xdd5ec8f3a224b07c83801b40d806002e8152099030015c060021,50,0xc65089d156650244538ab6223e23a085509f413c654384ea0f4e1f7c5c0cc018f542a9641d08208fdd28f06288c4e18ef22d859c495a8d462914368c70e8d691a9235fc8d5934d31a46338c6405e02ed0639c5b418d031a6360098a876f⟩,
⟨6376,0xdd5ec8f4dd9d112583e41c20da06c03541800ba0548264060021,15,0x63c0c01907420823f74c77928f31d04ad4b38134d0bc02da098a876f⟩,
⟨6383,0x11883681b00ba0548280136099,5,0xfdd1f343d7c8d59315⟩,
⟨1758,0xdd5e7444960da06002e816209904801e00ae049,41,0x911186c27684718f4e1e925adcb5b0f542dea63a4b2e98ef31d063c47908c5e31dc1dbc36f09721aec35fc9a68d7e1d8c6348c6718c81c5e4c5440b018016d0310c00c174f31ce6340c698d80⟩,
⟨420,0x6eaf3a224b05882640f207102b8124082005,22,0x7a481a42dee29944ed0bab187c2a5862089f818d83b18c6818d31b006348c6718c82ef25f34c738eea⟩,
⟨3134,0x69bb3a224b08802ec1200710248104060005,19,0xf3844386370116022804d0257092c0b8039a84300c5e4e34ab78ad2318a0d282f9934d⟩,
⟨1758,0x1babce8892c1800b104c82400ae049,31,0xf3844385f80116022804d0257092c0b80218073515a65a689ce93c20dbc30f80d20b6812e463141a518d031a636002f9934d2e36639c00c0c43⟩,
⟨6376,0xdd5899849623007c83c81c20da06c03541820ba05c02dc1280710340180092030,18,0x4888c362ac03b9c7a4966d25485744b5f0f4e2daa54c0aa096712a4656acc5118a8⟩,
⟨6382,0x6eaf3a224b08003e01e40e106d03601aa0ba05c028013209004381c40ae04901800a4040005,45,0x7aa110e2b5072a837704b606f404a82d117f80170c7618091e92600cc759041318a46acc6a971b2ef238bc14e815e05c80d2842918d2319c6320775187f251e4ad49a68eb21d5c05e4ba798e71d8c6340c698d80⟩,
⟨3939,0x3c01b00c805882a014009904a0240114086,5,0xf63305a600cbf30f5a⟩,
⟨6382,0xdd5ec8b3a224b06d02e8162099048015c092020,44,0x1222558061b95ad2b583d50c770f6331d062a094792b52618597871016f71afe46ac9a68d7e18e20060717931b28a021484ed09d40644206836f09721d8c6348c6718c806943ba8621974f31ce6340c698d80⟩,
⟨6386,0x11883681b00c105d026c132094,5,0x130022d860388d5931b⟩,
⟨6387,0x1bd7d3767444960c1050826412007102480c0052020,15,0x113c24b0acf0af84c082189307318a178042918d2319c63207750ec6⟩,
⟨6388,0x6eaf591a9b133092c4420f407283601aa09403f81c40a2049,5,0x12a91e9232a061b0c2d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6388,0x1babda86c8f536266125888443a1f808003f81f20d806a82e016e09403881a00ae049018009c010005,20,0x19504aa40dd8ee705a22460c7a07c217e639d8a9a16d52a8254c86c017792f80639cb388f4e⟩,
⟨6389,0xdd5e7444960e006d02e8162099048015c092020,61,0x911186c55807a495b11ea863d07a709c930666010c01904120aa3d8cc5418a231e44ad47598d461de2368c70e8d761ad235248d5934d1afc31c4717931b13b4275019107c5053a0578ba782e406942148c6918ce31903ba8763019531dc514000c18f310341b7862198e731a0634c6c00972⟩,
⟨6376,0xdd589984960f907083681b00d506082e816e09903881a0092030,7,0x63a094792b52ce04d34717931b⟩,
⟨6382,0x6eaf3a224b06d02e8162099048015c092020,48,0x276427149a712bb20aa45bc9478f5f301c60e0c7498e82b5663d4c79819531dc35fc8d5934d1afc4c6ca28017913b4275019107c5053a057800c09722e9e639c172034a10a4206836f18d2319c63207750c431d8c6340c698d80⟩,
⟨6387,0xdd5ed4353624b11088741f20da06c03541820ba05b826412c071034015c092036018009c010005,22,0x4888c362ac03d24ad88f5431e83d3871009c931d06348717931b13b41f14c5118a831e44ad49a69833⟩,
⟨6389,0x6d3b591a9b11083841b00d504a012408a005,8,0x255059bc6540e5f037606f4c6a98d2⟩,
⟨6390,0x369db210a401a00ae0500248110010005,3,0x2ff0168805c⟩,
⟨3939,0x6eaf3a224b06d03541740b104c82400ae049,55,0x63b061b98f631ea3ac87570de231e66024c021803208241547598f6331e43bc495a96701aec46ac9a68d7e31aa5de46388e2f263651400bc829d02bc0060172085213b42750191081a0dbc25c876318d2319c63201a50eea18865d3cc7398d031a636003b798ee⟩,
⟨3939,0x37579d112583681740b104c82400ae049,51,0x4ec84e2934e257641548b7928f1ebe6038c1c18e92b56368c0ca96612cbc3d8c3b798ee0f8a275014e832210a40b900bc815e103451404b90d691afe0d288d5934d1afc3b18c6818d31b006348c6718c82e9e639c00c0eea1c5e310c98d86de⟩,
⟨6382,0x6f5f64797607c83541780b805902c415c0ac04c824010e071035015c092005,33,0x123a281660c094b1806300842083b78e6004b606f404a82d117f8038c62f09722e365de477502e006946340c698d80092c10c095a8eb31de259c06bb1671⟩,
⟨6382,0x37af9d112583e41aa0c105d82c4132090038815c092005,26,0x9ea916b2b564c3071018ee235635f876318d2319c6320717931b26c655bc9b1134d1ee852a4a6398c531a0634c6c012b5⟩,
⟨456,0x36479d112582c4120079038815c092005,2,0x62081c8⟩,
⟨6391,0x67444960f807002c4120071030015c092005,6,0xe40de21c406348c6718c8⟩,
⟨6382,0x37579d112583541760b104c82400ae049,41,0xd6518823d38c7695ad1ea84f589ea916b261863dc62e18ee256a59c04b90d76235635f876318d531a46338c6417cd31ce0060717931b0dbc2b489b2134d092c10c0ab798c531a0634c6c00c43⟩,
⟨456,0x1babce8892c1b40b104c82400ae049,23,0x610cc7493d52b564c307908da303905984b2f18ee1ec635a46bf8d7e31a46338c6400181c5e310c98d86de⟩,
⟨24,0xdd5e7444960b104c82400ae049,66,0xc2198ae16b04dd4ac18f491da23d50a5f80d2122c2460461088707de0f7c128009505a22fbcb1d0cf019561dbc01b044f09c8276824b016a018c0c8842902e402bc2acc218081a26ec2b4cb4d156d03904c6c5e506de1dd4310c00c0972318a0d289a698c71d8c6340c698d8031a46338c64171b2e9e5de4be018e7⟩,
⟨456,0x3757a6ece8892c46210007c83681b00d506483001740b105082640c2005,52,0x2db25aecaa0913c313e6140c55836b0116101034f86c9114e2274c650f4e156650303cb8ba01742184894d06c313c64d4c9aa06752a0627509a7105520a8416c8800fde1ebe6038c040972318a17cc8d5934d2ed0639c5b41670256a4c70b38876f⟩,
⟨456,0x1babd37674449610007c83681b00d506483001740b105082640c2005,7,0x5530b0898a2039059c098e1671⟩,
⟨1758,0x11883601920b805b826412808a,5,0x110020aa3f787af9808⟩,
⟨456,0xdd5e7444960f907003681aa0c906002e81620a104c81840ae005,42,0x89b91541a521bd438108a71b9a221cae1132411a25af87a715352e0654ecb0898530dbc275030d06c30db43d500e409720be646ac9a68d7e2ed05ea4c738b6831a0634c6c01670256a4c70b38876f⟩,
⟨456,0xdd5e7444960f907003681aa0c906002e81620a104c81c00ae005,57,0x16d911c65098b601355269c44f0a7a14f320a8416c82c8fce220061444ea0fde3140627436f0f5f301c602078c154f1ae61b50422881628a43b786eb8da31c4007203b789721ad246ac9a68d7e31a46338c640b68256a3acc77896701aec3b18c6818d31b003ca098e1671⟩,
⟨3139,0x1a6ece888c02800f907b83801b00d506483001740b104c81fc04001b,28,0x2d48566ca3494552b844c9037a96be114e54d44438ab313a8234430d06c30db425c85b418b82e063d50aa618a22ce25844b38131c⟩,
⟨456,0x6eaf3a224b07c83801b40d506002e816209904801c00ae005,40,0x8b610bcc5f0f6020fe53d476f0e200e4a310c7a717032a9854ecb0898a222d80720c6018c2318a17cc8d5934d1afc6348c67176831ce309800c18c816d06340c698d802ce04ad498e1671⟩,
⟨456,0x37579d112583e41b40d506002e816209904801c00ae005,40,0x247660b48aa0f5a226e4334ae116be2a6a57dc4ea09da2ac0238cb5b16b32e065530a9d961131506288c29928f039059c498e097223564d346bf0c26003063205b418d031a63600b3812b5⟩,
⟨3939,0x1babce888c41f00dc06c03541920c605e02e81700b2058825011008103801840ae041,23,0x613c89b14182b845014a06129a2ce45840a290f491ddc3b605d00b9f1aec6340c698d8031aa6348c6718c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3939,0xdd5e74449623107c03681aa0c906002e81700b104c81c00ae005,50,0x202069f01941b2440b050e28a428a076f0de21c403d8c9a993540cea4d3882a105b0a701b0c4f191002a0627503b78fde0dbc45b09478f5f301c60204b90d76318a46ac9a68d7e1d8c6348c6718c82eb85da0c738b6831a0634c6c012b5⟩,
⟨6382,0x1babce8892c46010007c03681aa0c905d02c4142090044021c102070030815c082005,35,0x10c032680bd029232a09aa95f129e63f3040b16722c1851487a48ed817402e7c4b90d7631846314c6818d31b004d346bf18d2319c6320b8d973531ce59c0c57076f⟩,
⟨6391,0x6f5f4dd9d106002a014209904000e8060005,15,0x1ed018688870836229c422815e0dea20581a5174f0db41dbc5b41768⟩,
⟨6382,0x37579d112588c02000da06a83001740b1050826412008703801840ae005,28,0xdc23a7cc7b861a0db463b87ef09720be635f876318d531a46338bb418e7184c0060c640b6831a0634c6c00ef12ce035d80e4076f⟩,
⟨6392,0x1babd64674449622806c03541920c0054028413206101d00c0022005,15,0x4c847a48ca8174002f4c7b8816319c6320b8d98e716d06340c69876f⟩,
⟨6382,0x1babce8892c2000da06a83001740b8058828413209003801840ae005,42,0x345868e25c82a585cf91001d3c4550a2a98f815662b50c5f98be300610a47b00f5d1eb463b84b918c523564d346bf0ec631aa6348c67176831ce2da0c6812b51ec6072061300183190634c6c0076f⟩,
⟨6392,0x37579d112588c02000f807003681aa0c906002c4142090044021c102070030015c052005,51,0x1ef4364951213b4199470d864d2c744d54b390f4e086057c4af994f302d621b036e0bb301963f3874d8ede1bc4368c71009721ad26308c62934d1afc6348c6718c82e9e5da0c738eb31de259c06bb0ec630a662b83b7884516d06340c698d80⟩,
⟨6392,0x6eaf3a224b11804001f00da06a83001620a8050826412008703801800ae005,38,0x7e6004e10da3a649bc02df018c4c0c984043231f063dc3090845102c25c86bb18c5069417cc6bf0ec631a46338b8d974f2ed0639c5b418d02ce01dbc7ef0c2600306320c698d80⟩,
⟨6393,0x37579d112588c02000da06a83001740b1050826412008703801800ae005,38,0xa890fad1c30602c7a713010db82ecc7100fcc0dc23a7876f0e9f28a463e07ef0972269a35f876318d531a46338bb418e7184c0060c640b6831a0634c6c00ef12ce035d80e4076f⟩,
⟨6382,0xdd5e74449610006d03541800ba05c02c414209904801c00ae005,27,0x2058a2900cb1dbc3880980980c08523d74c7c98ee12e435d8c6291ab269a3b18c6818d2319c3d8c0e40c2600306320c698d80⟩,
⟨6393,0xdd5eb233a224b11804001b40d806a83241800b805882a0140099048021c0c2005,41,0x157b27304e3cb390f4917401a382fc864d086002f40a48ca82be253cc83f960c108a48ec40b0972318417cc9a698ce31905c6cb9a976831ce59c0c57072516d06314c6818d33060601882092b5⟩,
⟨6393,0x6eaf6fdac8ce8892c46010007c03681b00d506483001740b8058828013209004381c00c2005,19,0x2e7c3708e9e1d3e5148c7c89721d8c6354c6918ce31905da0c73872516d06314c6818d3⟩,
⟨6393,0x3757b7ed64674449623008003e01b40d806a83241800ba05c02c414009904801c00c2005,36,0x17401b447a493211950211424d881604be45501840ad4220210bcc5f18031ec03d747ad18f90e4a25c8c6018c2318a17cc8d5934d319c6320b8d98e716d06340c6992b5⟩,
⟨6394,0x34dd9d1133850018003a01800a404e020,9,0x8a70d92221c3de87a92a2427684228b68⟩,
⟨6395,0xdd5e7444962300d803e01e40da06002e01620a80500264120087030015c040005,40,0x15d829d437a8bb31e9c386cc7d016b10d81b70b1d0de21c4057c4af995f620fe1848b060845247620584b90d760be635f876318d2319c5d3cbb417cd31ce309800c18c816d06340c698d80⟩,
⟨6395,0x1babce8892c2000da06a83001740b80588264120087038015c040005,62,0x8e41413269c447c9e190aa1c2c5af88ef0f4e2b9e5708af80bb30db8388089b107f0dc23a7876f0fbf1d3e5148c7d983030545fb4c0498063008600c8208fde12e43b18c6a98d2319c5da0c738b6831a0614cc3f916a23564d3495a98f931dc3d8c0e40ef12ce035d861300183190634c6bf0d80⟩,
⟨6395,0xdd5e74449610006d03541800ba05c02c4132090038015c040005,51,0x4d389cb92e61c26385071000cb1a52205812f915406102b509471101085e62f8c0618031ec03d747ad18fb12e46300c6118c50be646ac9a68ec631a06348c67171b31ce4ad4c3f98f931dc3d8c0e40ef12ce035d861300183190634c6bf0d80⟩,
⟨6396,0xdd5ec8c4fc24b07e833010207903501040600290138090042014,12,0x1ce213143bb07bb13b458947a70bb30e345d3cc738845⟩,
⟨6397,0x6eaf3a224b11803e01b40d506002e01620a80500264120087030015c042005,69,0x9ce2bd45894a08113613a827689fd15c2162a209873008e81ce239b45760a7531f859c87a4806b0f8a2994155016b10d858e86f10e202be257ccafb14f320fe583091d983030666018c02180320823f784b90d7e31a46338ba797682f9a639c613001831904ad47598ef12ce035d8763185331380578422881616d06340c698d80⟩,
⟨6398,0x33759491258240082021,5,0x45b085e62f8c6018c2⟩,
⟨6382,0x6eaf3a224b08003681aa0c005d02e016209904801c00ae005,56,0x1f3c4d38a4691cd2818504c88f90aa2d7c4778ae795c22be0388089b107f1dbc5fb4c048fbf20e83a7ca291804300663f48208fde1ec063f8c7d98f922d463b8c6291ab269a35f876318d531a463385b418d0256a3bc4b380d7630a63d8c0e40c2600306320c698d80⟩,
⟨6393,0x1bd7dbf69bb3a20f806c03241800ba058828413609904001c0036005,28,0xbf2199434706ca317c2a587b00e9e1346455074f945231ee186836186da11f81dbc4b918c523563b18c6a98d2319c6320bb40b68⟩,
⟨6395,0x6f5f4dd9d1125830015009004000c0040005,21,0x30d08601ed02fc88870d1c1994453884502bc1bd440b18c506944d34ba7861a0db42da0bb405f3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨6399,0x37afb7ed3767444960d806483001700a004c825012008003800c0040005,19,0x60187ae91011346455074f98fb162a1b0c36d11ab269a3b18c6a98d2319c6320bb40b68⟩,
⟨3939,0x37579d112583681aa0c005d02e016209904801c00ae005,61,0xf9e269c52348e6940c2826447c85516be23bc5708af8164c1c4044d883f8ede2fda60247df8e9f28a46010c01907431fa41047ef0f6031fc1c94c7f916a31f23d50c7718531ec625c8c6285f323564d346bf0ec631aa6348c6718e7184c0060c640b6831a0634c6c012b51de259c06bb01c8⟩,
⟨6382,0x2000fd07a03c41b00d50668324178094,5,0x157b315a58b8b1b92a7⟩,
⟨6393,0x37579d1133092c1f00f406c03541920c005e0284132070030815c07003701800a4040005,38,0x45388870d9213c8290869f080833c005e81492c4a32a0c770f491e9c3b605d00ba1173e35d8c6298d2319c6320b8d97352e784ad430905f31ea81b0cbb418e716d06340c698d80⟩,
⟨6397,0x37579d112588c41f00f406d03541800bc05d02d81620a8050826412006002b80e0040005,44,0x115806e43d38072195039387388167055463b83bb086c0db83788710123b260260c8c070d76269a35f876318d2319c5d3c613001831904ad40af08160c2417cc7aa06c312e45da0c738b6813a86340c698d80⟩,
⟨6392,0x6eaf3a224b06d03541800ba0588284132090038015c040005,39,0x388098080cb301810a47ae98f831fa63e46bb18c523564d346bf0ec631a4633861300183190072055195562ab8544840b13151ea81b0c4b9176831ce2da04ea13171ec66340c698d80⟩,
⟨6397,0x37579d1133092c1f00f406c03541920c005e0250120070030815c07003701800a4040005,39,0x229c44386c909e4148434f85f9086033c005e81492c4a32a0c770f491e9c3b605d00ba1173e35d8c62934d31a46338c64171b2e6a5cf030905f31ea81b0cbb418e716d06340c698d80⟩,
⟨6399,0x6b1c49619c0c603e01e80f106c03541920bc058828013a09004381e00e4060,9,0x11de239a42589cb95f62c20378877718d5⟩,
⟨6400,0xdd5eb1c49623108003e01e80da06c03541920c005e02e81620a805002641200870390180082020,18,0x8e691de273063b836e18ff269c48ec7cf98322fe26050c07180812e44d3495a8fde⟩,
⟨6401,0x6eaf58e26612588c01f00f207883681b00c9060022010e0810300104060020,11,0x3d38b128bb30db858e86f115f12be657d87e6160c⟩,
⟨6392,0x6eaf3a224b06d03541800ba0588264120087038015c040005,52,0x6d61e9c033966d02ce0aa85d906dc1c4021b474f0ede320262b8c800fde1aec3b18c6a98d2319c5d3cb38015e0c2417cc7aa06c32ed0639c5b418f831fa205898a89d431a0544898b955c2aac2a8c7b181c8256a309800c18c831a636006bf0972⟩,
⟨6392,0x37579d112583681aa0c005d02c4132090038015c040005,45,0x171003d21a7c724824e04a81b24061808b114e1ea43d380c405be0c342178f6031f018484b90d7606946300c6118c50be646ac9a68ec62e365d3cbb418e716d0007855189d4262e057840b13151ec66340c698d80⟩,
⟨6397,0x67031810007e83d01e20d806a83241780b10500274128090,4,0x239a47789cc18ee⟩,
⟨6402,0x1babce8892c46210007c03d01b40d506002f01740b1054026412005701c00dc048021,52,0x2e5617d4725060b13d0218c4740a6517642b9c7a498fd0eec63fc33a934e24763e7cc1917f130286038c0409721aec35a42f98d7e1d8c6348c67174f2ed05f34c7392b5102c1dbc3928fde1ec063f85b418c531a046ac9a68c2600306320c698d80⟩,
⟨6396,0x1babce8892c4600f807903c41b40d8064822010e06002b810407003701800a4042005,30,0xc7e0a751e9201ac7388a6502ce0aa83bb086c2c74378871015f12be657d87e6160c1aec3b18c6818d31b006348c6718c82e9e5f34c73815e⟩,
⟨6403,0x6f5f3a224b07c03d01e00d506483001620a804a02400e006002b80e006e005,39,0x22b04438ad4195006e473687a900e410c09530e5a02ce0aa8063982e0eec3880436923b1d3c3a9076f09721aec63146bf0ec631aa6348c6718c82e9e2da0b38015e102c6340c698d80⟩,
⟨456,0x1babce8892c1b40d506002e816209904801c00ae005,57,0x86c152238809cc1397239a28a08ef18ff212c4d38a7a94f81ea83e7cc8117f130286038c0418fc32063f787b018fe0e4a1dbcc7c015e102c275098a93172ab855585518f6303904ad4b3809721aec63148d5934d1afc3b18c6918ce31ce309800c18c816d06340c698d80⟩,
⟨3939,0x37579d112583e41b40d406482e816209904081c00ae041,45,0x158a29824d749b0948d269c3d149ab16f42cb06274aa617011e923d385d00ba11b464c047cd0fde1ebe62c4c55980b1ae654e8b06931c1e5035a4c6818d31b0046ac9a68d7e2cc23b78b2f0d7f31a46338c640f54⟩,
⟨6392,0x6eaf2ee24b11804001fe0e106d03601a80d005001f00c0057,12,0x26f04f0c7a20e142cba62b8c3f8d7f318a6340c698d80⟩,
⟨3939,0x1babce8892c1b40c005d02c4132090038015c040005,60,0xd921a7c453868b0f4e27508311172301063e0afb04321ec062fc7a701671b4610bc2180bb2176621b05cf80cb1e423d8c7aa061231f625c86bb0d6931806308c6285f323564d346bf0ec62e9e5da0c738c2600305984422881628a43b78b2f01c81afe6348c6718c816d06340c698d80⟩,
⟨6396,0x36479d108003e41b40d805d0280136099044021c0e0057,4,0x1f3435cc98e0f28⟩,
⟨6392,0xdd5e7472ee24b11804001e20da06c03501920ba04c82400f206802b8104070021,47,0x2768b12050f2c7414cc54810631aca35dc5d98735291a3750b198f4e1e883d14b7a8e141c2663e0b2e98ae30fe59783b78f6031fc46ac9a695f61b461c94c6298d031a636006b496611afe6348c6718c81e922994be698e7⟩,
⟨6392,0x37579d112584001b40d806a032417409904801c00ae04101800a4042005,57,0x18aa30f655ec7098ed1273e0dcc453934e0f4e5558831117222ec3e68c07180831f03d240338ad414ca059c155043010d8032c79098fc1aec3b18ba797cd31ce0578422876f2bec368c3928d692cc23b78b2f0d7f31a46338c640fde1ec063f8c6298d031a636008d5934d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨456,0xdd5e7444960da06002e816209904801c00ae005,35,0x29944360f491e425ad0b5998f81b461c947b18845102c514876f16612cbc07204b90d761ad235fcc628d7e1d8c6348c6717cd31ce309800c18c816d06340c698d80⟩,
⟨3939,0x8c02000f906c0354192099,6,0xaa616112ce24c70c511670⟩,
⟨6392,0x6eaf5919d1cbb88a01b00d5064830013609903080e8060029010006c022007,16,0x17401b447a493211950126c12f8215108a6338c64171b31ce2da0c6818d3⟩,
⟨6392,0x3757ac8ce8892c1f00d806a83241800ba05c02c41320700308080022004,38,0x7868e25c82a585cf910022243a788aa1452102c63e04b905f31d8c6354c6918ce31905da0c738b6800000d287ae98031eb4006856a18be003646ac9a698c531a0634cb3812b5⟩,
⟨6396,0x19ba12584001c20da06c03541a00ba05c02640c0004,19,0x4de09731397251c38507099301317c006cc3f8f5f30063d68c060f5d003446ac9a692b5⟩,
⟨6399,0x6f5f3a224b08003e01b40d806a82e8170099030015c0820300148080022004,30,0x72702bd058421b06f10e2031f834a412f8215108a35d82f98ec631a46338c64171b2e9e00001a50ad4317c006c8d5934d318a6340c698d80⟩,
⟨6399,0x1babce8892c2000da06a83241800ba05c02c413207002b8080022004,32,0x260238808890ede22a8514840b18ff31f025c8c6298d2319c6320c738b6831a0634c6c018be0036600c7ad180c1eba59c07b18f5f003446ac9a68d7e⟩,
⟨6402,0x37afa6ece883001720990180080022007,15,0x225036487890f220a7010a8237102c275098a931715465d3cbb40b68⟩,
⟨6403,0x3757a6ece884041f20da06c03541920c005d02e016209b04c8080036004,29,0x12df251c003c98086a718863d38b81954b2c2259c4c510f5f30063d68c060f5d003446acb3812b50db427503618f5412e45da0c738b68⟩,
⟨6404,0x34dd9d1cbb892c2800c00540200060020,10,0x2fc868e0cca211437a8816318a17cc9a68b68⟩,
⟨6392,0x6eaf3a224b06d03541920c005d02c413207002b8080022004,36,0x260238808890ede22a85148c8218f832063d50c7f9670318a17cc6bf18d2319c6320bb418be0036600c7ad180c1eba00688d5934d320400001a518e731a0634c6c00972⟩,
⟨456,0x6eaf3a224b06d03001740b104c82400e0057,45,0x87931d208487aa0215108a641040b14522db05b3c76f165d2cbc63e0c8118fe085e62f87af801b000000680e40b6812e435fc1a518c031846314c6811ab269a35f8c6918ce2e9e5da0c738c2600306320c698d80⟩,
⟨2169,0x12588743f81c008003f41c20d506082e01620a0,8,0x295055ec9b0966d27ac59c8ac1934d⟩,
⟨6392,0x2300cd04001e40e106d036019a0c905d0280136060,2,0x70095f0⟩,
⟨6399,0x6eaf3a221d0e004001f00f006082e01620a004d81c00c205702000e8052027,23,0x1e9c45a952126c22d60ac18f491e9c38c471908592f9a639c7570ec631a0634c6c00edd31aa6348c6718c8⟩,
⟨6399,0xdd5e74449610006d02e816209904801c00ae005,63,0x1ea84438e5a031407546540f4931f021e471018ff3012600c7d391011ec02b50218842f08600c200b380c6055421184368eae1ec625c86bb18c0318463148d5974f31ce309800c0bca26363b74c6a8ea42dee3b18c5718f2256a597876f14eb1afe6348c6718c81afc4d340af081a03906340c698d80⟩,
⟨6402,0x6a6c2c00f907903a01c00da06c03541920b8050026410e08003e81840ae020,8,0x1950423c65e8dcd0e0434a483f8d80⟩,
⟨6403,0x6eaf645a9b12588c02020f906d03601920c1050026412005701800a4040005,34,0x9c993230c9a32a005900bd085e62f87b00f5d320438807a495ab2b625844c6018c2318a6340c698d8023564d34b8d97352f52639c98d96f72cbc35fcc690f54⟩,
⟨6405,0x1babce884041f00f006081c00ae029,20,0x1c4029d842c884610da3ab86bb0ec631a0634c6c017cd31ce3b7876e98d531a46338c640f54⟩,
⟨6406,0x37afac8cff674444221d0e807201f20f707803801aa0d106603241780ba05c02c4128090044021c0fa005,14,0xa7f12962a68503089e089d21a006289208ca812e46338c641671⟩,
⟨6399,0x6eaf3a224b06d02e816209904801c00ae005,72,0x24104d38801105b2c704e4c89b0fc7211e56f8c83180b302e6010c018fa9319441fc8410fde15663d8030f075c1ad43c387100f4e1e92552cc8195ab2b6456c4b089671320a53b8a7793dc1ea863fc4b918c50be646acbf098e7184c006098d881a2dee614cc341879314463c895a965e1dbc53acc6818d31b0035fcc6918ce319007206bf134d⟩,
⟨6405,0xdbeed3b3a224b09403e01e007203500c0052008,10,0x72d02bd058421184368eae31aa6348c6718c8⟩,
⟨456,0x37579d112583681740b104c82400e0057,66,0x528151213b4128c12f875c1c405580aa595ab2b6456c47b196112ce2641494702150af82b50c01842f317c3d6800d8000003463fcc5418a231e44ad4752165e2dee3b7476f081a29d64c6c0e409721aec35fc1a518c0318463142f991ab269a35f876318d031aa6348c6705e02e365d3cc738c2600306320c698d80⟩,
⟨6399,0x2000f906c03541920c005882b815809e04e0264120087,19,0x6284c29154c2274583482d95f62478440091b9832304060208218f632ce24c707ef12b5⟩,
⟨6406,0x1babd37674446210007d03681b00d5064830017c0bc05d82c413c09c04c8240114087,40,0x2dac591c471949a2aee4a98c5518872d72613cc27140b2836446089d111f2ad2416c82c92372a2444008b60fac1346515098a9239247860c8c10182c301025c8a6394a91fbc2da0b3812b5⟩,
⟨6407,0x6eac46010007d03c41b40d806b03541920c005f02f01760b104f022010e041,18,0xac0167211c6562c9d309da2be655a4afb14f429e63f30b0609722ce061e4c5718b4⟩,
⟨6406,0xdd5e74449610006d03541800b104c82400e0057,41,0x15771c401b704910e9e1dbc641cc57190631fe25c86bf91ab1afc3b18c6a98d2319c5da0c73936326c84d987ef0f742952531c613001831901cd45b418c531a0634c6c0062f269a17cc9c681c8⟩,
⟨6407,0x11883a01b00c70548264110087,4,0x221442bc82d9315⟩,
⟨6408,0xdd5e74446210007d03c41b40d806a03241800be05e02ec162099048021c0ae020,42,0xac694f91e9c56005d986dc1e325bd0b7998a131545960c579852309e613889d19072ad254483708fac28a84c5491c9832305860204b90d7f31a46338c64176831ce531ca548fde16d06340c698d80⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨6406,0x6eaf3a224b08003681800b104c82400e0057,59,0x4334ae38f472bec5150abe0f4c1c3a205836e092201963c9099616fc2de85bccb67965d315c6288c29984932103b78b2f190612e435d86bf8d7e1d8c6348c67176831ce309800c18c826c64d909b304302ade00687ba14a9298e1cd45b418c531a0634c6c0062f269a17cc9c681c8⟩,
⟨6406,0x37579d112583681800b104c82400e0057,33,0xeda28de51b8a3806e131f63d50c83073516d025c86bb0d7e31a46338bb418e7184c0060c64138d0c5e4d342f9801a1ee852a4a6381c8318a6340c698d80⟩,
⟨6408,0x1bd7ce8e5d849623107d03601920c104c825012005701d00c0052005,33,0x4a31c40096c727008b01861e9c18680c4107a4c303b789d42a2445b036f0d7623564d3476318d2319c6320b8d974f26360b7c218034a31a0634c6c0015e⟩,
⟨6409,0x1babce8892c2000f106d03541820bb0588264120057,40,0xeb6388002715f61f98032cb060f6332100b7c409945312e435d81a50d7e1d8c6348c67171b31ce2b489b3134d086055bc00d0fde1ee852a4a6398c531a0309800c18c831a63600b3812b5⟩,
⟨6410,0x1babcdd09984961f908003d01d00d806a832418c0bb044018402200f,22,0x31b80b207a03d2467813652b9a573c89b113a30a262a8c50189e2e6a639c9b3134d00343dd0a5494c7⟩,
⟨6411,0x1c908003f41f40f407803901b00d506482f0158099,7,0x5264ac013213154621cc28984f⟩,
⟨6410,0xdd5e74449623108003681aa0b104c82400e0057,79,0x14541f403f02c7433c0ae691362274642c7a48e31151239b46c60a2813c83a78aa6190a1cbe0268a05941b0946447c7100e9f20b6416429c130c0ede2750a89123a220045b036f1832305860204b90d69235635f8c6a98d2319c5c6cbe698e726c64d989a684302ade00687ef0f742952531cc628c260030632098d92b51dbc3aa4c84990603903bc4b380d761d8c6340c698d80⟩,
⟨6412,0x6df769d9d112584a01f00f002b80c0052011,8,0x320a0b7c6bb034a1d8c6340c698d80⟩,
⟨6413,0x1fc0e807202000fd07d03c01d00e006c03541a20c905e0240110087,7,0x434092091362c5c573cabe1672⟩,
⟨6414,0x1bab12587f03a01c808003e81e00e806c03541a20c905e024011008703c81840ae037,8,0x144a38c47a4990d1ace3910be698e7⟩,
⟨6409,0x6eaf3a224b08003681aa0b104c82400e0057,53,0x13d522d64c30710190e1f98268c74f881632183a787b198ae30d0614cc850ea91dba3b78c848ef1256a59c04b90d76235635f876318d531a46338ba798e726c64d909b3134d086055bc7ef0f742952531c0e418c531a0309800c18c831a6360098d9906⟩,
⟨3443,0x37579d112584001b40b104c82400e0057,68,0x2a2432ac843963a215e3f2889996f430a2596005e98a0313a368c027154c26181dbc96093d5321060e0c200d732c1a54e806500cb05be204ca298ede2cc25978c8489721aec35a46bf834a1afc3b18c6918ce2e36639c569136426c44d989a684302ade00687ef0f742952531c0e418c531a0309800c18c831a6360098d9906⟩,
⟨456,0x1babce8892c1b40b104c82400e0057,86,0x46b89ef19da3d3834910912b5a18dc710066a197a0e203e60cc303143d24abd008c1cbe526465415d02b9e5708adf0bec226c34a47df8fcc13463a7c43f123a306060a8c0318ae3116614c820916c256a3a90778965e2dee3b789ee14f01ea835cc98d99061fbc00682180f7426cc4d90ab793632952531c0e409721aec35fcc6698c523564d346bf0ec631a06354c6918ce2f0c5f84c738c2600306320c698d80⟩,
⟨3443,0x674449623108003a01c00db06803241800b104c82400e0057,9,0x1174246e35d48d5934d1afc4f089ce9820⟩,
⟨6406,0x99849610007d03c81e20e807083781b80d80680324110087,13,0x15bf2c485ae4b1d10d21f9444e8867185030f861e870e0e44⟩,
⟨6406,0x6eaf3a224b08003c41800b104c82400e0057,52,0x21a45af889d15483144614c98e0d731aea6418c7d0e99009c0c34063815e05be211440b145212e40d286bf18ce2e365d3cbb418e72d3055b4569937626e44dcc9a6801a1fbc3de46130018319010c0b4d073516d06314c6818d31b004f089ce81c8⟩,
⟨6409,0x23107403601520a004c8228110087,8,0x223e416495d110822d86020c161315⟩,
⟨6410,0xdbf6c8449623108003e81e00de06e03601920c00588278138099048021c0e006a,18,0xc28187c22743870afb8e44246e6424a890fae320e3a7c91d9832304046ac9a68fde⟩,
⟨6414,0x6eaf3a223008003e41e40f006c032418009904381c00ae020,26,0x7a706e813a85b647a48f991db45c0496095482d085530b08931c1aec6348c6718c82ed0639c7ef0b6831a0634c6c018a2⟩,
⟨6406,0x37579d112584001800b104c82400e0057,57,0x37302be229c1c7889d19da0268a540ed12be434a4b500e1c0db8391074f0d75321c62b8c3f990a320c25c86bf0ec631aa6348c67171b31ce309800c18c826ec4dc89b9934d1de25a606bb001a1ef210c0b4d18ca15662b4cab6873516d06314c6818d31b004f089ce81c8⟩,
⟨6406,0x1babce8892c1800b104c82400e0057,30,0x3708e9f31f63d50c83073516d025c86bf0ec631aa6348c67176831ce309800c18c827844e7477896981aec00687bc81c8318a6340c698d80⟩,
⟨6410,0x6b233a224b0e404401e00e806d83601920900440184060029,21,0x38f04b6026867684a21f8e32a005e8460319c6320569801a1ef20b7c218169a318a0d28c6818d3⟩,
⟨6414,0x1b22d6467444961f908804001e00e806d83601920c104c8240060029,19,0x4c3070b0e20321461f8c2898a131406348c6718c826e44dcc9a68fde1ef26314c6818d3⟩,
⟨6408,0x1bd7d91674449610007c83c01d00db06c0324182099048015c060029,25,0x18533214642071112c126185530840190e1f845c6cb4c169d2d342b4c9bb134d00343f787bc98c531a0634c6c0131b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨456,0xdd5e7444960b104c82400e0057,63,0x10dc67806a0195614e04ea1512221045c8c0418530bf0642805900bd08c038887a70f492b5656c8ad893dc32105850c860ea41dba3b7840d14eb320c10c07ef001a26ec5a68ab68f792d3a5a600e40972318a17cc8d5934d1afc3b18c6818d531a46338b8d97352e785d3cc738c2600306320c698d80⟩,
⟨6378,0x1babce8892c46210007003681800b104c824010e057,41,0xbab31d41b0c9c689d4246e1dbc82a06de22d8440098a923b30646080c04097223564d346bf176831ce3ba85b418d01fbc309800c18d31b00388095a8d461b4635a471781c81a926348c6718c8⟩,
⟨6378,0xdd5e74449610007003681800b104c824010e057,57,0xfbf226c51b898a923b306060a8c030f9f0e6a4e60ae113240ede398036c0f491cda3c305760a7417082a587440f211ec6614cc750eb31de2351870e8e201b4625c86bb0d691a9263146bf0ec631a46338bb417cd31ce3ba871781c816d063407ef0c2600306320c698d80⟩,
⟨6406,0x3600f006002ec162090,3,0x48f0a5494c7⟩,
⟨6408,0x4620f007083681b00c0058826c132090,6,0x98098ef320c48ecc19180e⟩,
⟨6410,0x6eaf4dd9d113f092c1d00e106d03601800ba0588284132090044021c0e204f,36,0x19140de40370bad17585448443825b0dc23eb01e9038f24760268c181829300a4de0567849e3018602c981930808644c043b78972318a4d34b8d976831ce3ba85b4001a⟩,
⟨6414,0x7803901c40d884001d00e106d03601ac0c905d02c414009b04c824010e060,23,0x55588e691de2202573cb2e0e06256644d889e934e20b63e7c88418102fda6014c049831305c60bcc168fde⟩,
⟨6415,0xce8892c4600f207403841b40c905d02c41520a004c824010e057,35,0x3e789a7148d239a5030a09911f21545af8ae795c223bc44d8bf6980922d43efcc0218032be04ad483a10731f9859746bf98d031a636008d5934d1afc3f78c299315⟩,
⟨6410,0x1babce8892c2000e806d03001740b104c824010e057,65,0x13c30a1e48204d19815162a600c474073522103d106b40d660a662bb0370900220b629d05c00b8417562a5860e0f192dee3a48c879543262a48ecc87190a19da58e884889721afe631476318d2319c5da0be698e71c5e2da0c680fde184c0060c6418d31b006124c29987f314462b8c8418ea1dd407206bf134d⟩,
⟨6414,0xce8892c3f01780a004a02000e907083681b00c906002e8142099038815c060005,22,0x57606d817083c64a391315102c031cc06843226021dbcc62934d31a46338c640b6831a0634c6c00e99⟩,
⟨6416,0x6f5f5919d112584001c20da06c03241800ba05882a0140099048021c0e2068,36,0x195038181bc934e0f4e3e7c83e0ad4300a60240338430305e60b40b382aa018e0578422923b102c25c8c6298ce31905d3c7178b6831a0634c00d0fde30fe6420775134d⟩,
⟨6410,0xdd5e74449610006d03001740b104c824010e057,63,0x4f0c70a050f2bee2750a8912cf30063e7c82a0735162a1b604740f441ad035982998aec14e82e005c20bab152c5bd479096be184851bca37143128e64c54c88190e1d3264284b918c51d8c5d3cbb417cd31ce38bc5b418d000343f7861300183190634c6c0187f314462b8c8418ea1dd407206bf134d⟩,
⟨6414,0x3757a6ece8892c3f810005d81c409e0410180080022005,23,0x5a807a48dcd1da203481ae00870cca03d0443863707a40e3c1e8009a093c6314b8d973531ce2b489b3134d⟩,
⟨6378,0x6eaf3a224b08003681800b104c824010e057,45,0x6dc292e3c84a388c2428e620580638e99212233b4c87182e305a1cd421819060c5e4e34ab7936329526428c571853321063a800d0972318a17cc9a68d7e319c5d3cc738c260030632077501c816d06340c698d80⟩,
⟨1788,0x6eaf3a210007003681b00c005d02a413208a038815c060020,20,0x15d81b605c20e881e421bf07100d761d8c6348c6718c82ed05f34c738e2f16d06340c698d80⟩,
⟨1788,0x37579d112584001b40c00588264120057,43,0x199436c064d1e324acc888910126021bf08aa1315320c48ecc7f18be301860b4c0198a21ec03d747ad0f5f31d425c8c6118c523564d346bf18d2319c5da0c738c260030632077501c816d06340c698d80⟩,
⟨6378,0xd37674446214007803681b00c906002e816209b04c8250120080,11,0x1b0c4ea076f0dbc63bc98a923b306425c88d58b68⟩,
⟨6410,0x6f5f4dd9d112584041e40f007003681b00d506483001740b10540264120087,30,0x8ef11cd254e4e609a715562b323e7c82098102fda3ea4c0298090ede60c4c17182f305a63ec91d897200343f78c5c18ea256a3d50bb4134d⟩,
⟨6414,0x23007903a41920a9,3,0x5af8a37946e⟩,
⟨6378,0xdd5e7444960e006d03001740b104c824010e057,49,0xe602b8439b489b0b841d103efc6f1107431e21dbc370990e262a6428c2998ea12e44d346bf17682f9a639c7750b681ea81bf07ef0c260030388095a8d461b4635a46a48eb31de2387471781c831a46338c640d761d8c6340c698d80⟩,
⟨6378,0x6eaf3a224b07003681800b104c824010e057,32,0x28e21b84c7d982d0e6a6418317938d31d438744b918c50be64d346bf18d2319c5da0c738c26003063207750e2f03902da0c6818d31b003d5037e001a⟩,
⟨6385,0xdd5e7444960da06002e81620a804c824010e057,53,0x69f11d017e4453843010fe031c0b68867263844049598675269c27507cf907c300a60243b7982f305a2114c7d923b102c25c86bb18c50be64d346bf0ec631aa6348c67174f2ed0639c77501c816d063407aa06fc00343f7861300183190634c6c018ea⟩,
⟨6410,0x67444601780a003601800a904c821c10007102b8120060020,14,0x57606d817083c8461214731d321b8461318c816d06340c698d80⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6416,0xdd5e7444960e806d03001740b104c824010e057,47,0x268c2878b152d7023a07a48d681acc14cc5760a7417002e1054b0e921d5c51e8b7b96fe321e3b18c6918ce16d063407ef0c263190634c6c018a20ede6428c78990831d43ba89a68f540df8072000c17cd2ed0639c6bf0972⟩,
⟨6385,0x6eaf3a224b06d03001740b104c824010e057,50,0xc03983720f826e84ea050f162a5ae04740f491ad035982998aec14e82e005c20a962a125bd0790990e184851cc74c99100ede642898a98f112e43b18bb417cd31ce309800c18c816d06340c698d801ea81bf0c8418ea1dd407206bf134d⟩,
⟨6378,0x37579d112583681800b104c824010e057,26,0xc8518fb0e6a18bc9c698f1321063a800d0972318a17cc9a68d7e2ed05f34c7380181dd407205b418d031a636007aa06fc⟩,
⟨6385,0x6eaf3a397712588c045019808083801b40d80648300152099030015c060020,36,0x2e06552cb388de2152c3d3834706a70d164b9088012b5321c44446a30e1d1b4635a46a498c5269a6348c6718c8314462fc36d0f5416d06340c698d802ed0639c98a9154⟩,
⟨1788,0x1babce8892c1b40c00588264120057,45,0x134e25664b7c8809108260263c44ea1154262a11d8c83123b31fc10bcc5f180c305a600c7b00f5d1eb43d7cc750f540df825c8c6018c2318a46ac9a68d7e2ed0639c613001831903ba871781c816d06340c698d80⟩,
⟨6378,0x364612803901c40d404101800a4022005,2,0x43400c7⟩,
⟨6385,0x1b2307903a41920a9,3,0x5b00a37946e⟩,
⟨6410,0x23107403801b00c005482781380990480228110087,3,0x48dcc849820⟩,
⟨6416,0x3757af5ce8892c1e40e006c032418009e04e0264120087038815c060011,34,0xc51147c1ea864287a48de217582eac37098f1102c63a871111ab269a6348c6718c82e9e5da0c738e2f00343f7839a98c516d03acc7788d761d8c6340c698d80⟩,
⟨6417,0xdebe9bb3a224b07d03c01c20de06e03601920c005882a012006001d0080022005,17,0x15f71c3861f8c7d0f5430620c340af084531f648ec40b097206945d3cbb40b68⟩,
⟨6418,0x49623108003e81d00e106f03701b00c9054826410e060,9,0x187d30a2387089d15f72a243eb8c838fde⟩,
⟨6419,0x34dd9d112585001b60c003c81c4060020,4,0xdae2eac54b0b68⟩,
⟨6420,0x33a20e906482a40f006a,8,0x1d643ab8a3a947331aa6348c6718c8⟩,
⟨6421,0x1bd7cff67441da0b10388104022005,5,0xd0114e2274a540ed1⟩,
⟨1788,0xdd5e7444960c00588264120057,46,0xc57191226ea3d50c8a8f4917581b84c8a191332226440c650ab308601cd400d137326e44dd8569969a273a55b49e10f792d3a5a6037e0b6812e463149a68d7e1d8c6340bb418e7184c0060c6418d31b003ba871781c8⟩,
⟨6416,0x11884001e00da06c030415009b04c8250120040,5,0xb3631e4610cc19131b⟩,
⟨6416,0xdd5e74449610007003681620a804c824010e057,60,0x27644de03d39385116a4d845ac18032ce4560c8b50fa720822b507a48431086005ac53a0846019637887b198ae322025c8c6291ab269a35f8ba797cd31ce3ba85e5131b0df800687ef0c26003038744340e201d8c2058c6818d31b0035d895a8d461b4635a471781c81a926348c6718c8⟩,
⟨6422,0x6f5f64608003c81bc0d406802b80c0052005,7,0x39c43e10a7502d62118ba797cd⟩,
⟨6423,0x1babce8892c2020e006081c40c005702800c0052005,22,0x73f0e4e1e9c2448ad915b11bc4645848c17c031ce21a071018d2319c632076318d031a636006bb0f54⟩,
⟨6416,0x6eaf3a224b07003681620a804c824010e057,58,0x65412a9196839804920e6d1e183d24c8b0a7514e821186f116111f9c34a4c8b980430a641048b613dc1ea8644075992b51de221a06a30e1d1c40368c4b90d761ad235248d5934d1afc3b18c6918ce2f805f34c738e2f03904c6c37e001a1fbc309800c18c8102c6340c698d80⟩,
⟨6424,0x46210007803681b00c10540280136099048022010e040,5,0xb361f34610cc19131b⟩,
⟨6425,0x1babce8892c46010007903a01c20da064830416209904381c40d0057,35,0x33f472a89161dc40754766890c1e9221e4c018ca8208257c069492b51f983e9cb2e89722f80639c00d0fde261862b8aa1931b1afe33b48488d7e30a63600c6718c8⟩,
⟨6425,0xdd5e74449623008003a01c20da064830416209904381c40ae029,38,0xa5414982b00560cc020f49221029d082d8846227a3c64b7a96f33232219caa18d761afe35f876318d031a63600c6a98d2319c6320be698e71dd44c6c7ef130c3092614cc5118ae⟩,
⟨6426,0x67444961c009404001f00e106d03541920c1058826410e07803881900ae029,43,0x50cca4689c52954541c5ac13b2269c4e5c95010552cde57084ea0e5f0eea3ac872a8eee12e435d89a68ec631a0634c6c018d531a46338c640bca02bc00689ea980430666024c019041256a35f8986131b⟩,
⟨6426,0xdd5e74449623008003c81c20da064830416209904381c40ae029,33,0xa74108c64680ea8ca81e9263e043c9809300641049ea92b52c223e9cb2e8d7f1b004d346bf18ce31905d3cbe698e71c5e4c6c00d0fde261862b874c9919⟩,
⟨6424,0x6eaf3a224b08003681620a804c824010e057,26,0xa2195502db05b3cc8d191931446214c8c134d1afc3ba80e40bca26363f78613001831902058c6818d31b004c30c8806fc⟩,
⟨6425,0x23107803681b00b805882a014009b04c8240110087,5,0x123a2952531c7cd1832⟩,
⟨6426,0x24b0f0077839019c07083601aa0d0064830416209d04c824010e060,15,0x44d0adf10d023bc38208e4939727043f78bf6980420824ad4986131b⟩,
⟨876,0x1bd7d3767441f007d03c01c40d003a01c00c0052005,7,0xdb0033807202ce0aa8ba7815e⟩,
⟨6427,0x2210fb06d81fc0f807083601aa0d0066832417c0b805b826412c087,8,0x210e5428af510af254c442c7ef12b5⟩,
⟨6428,0x35919d112588843ec1b607f03e01c20d806a832417c0b804c825810e07f03e81c40a2036,12,0x19e032b87a58ca8323627504ed18d031a66338c640d29⟩,
⟨876,0x1babce8892c1e40da05d02c4150099048021c0f0057,65,0xad408600db0063083d323841509a7191a1a5224687590eee12e46314ba797c031ce38bc00d0f5429de219cad598d531a463386bb08161d8c63407a715ad1e9256b0c8c185330f261fcc4e116d23566010c1998093006410495a965d32323f7861300183190634c6c00eea03904d346bf8d7e2618644098d86fc⟩,
⟨6429,0xdd584041c20c103c81a00ae029,2,0x53b0846⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨876,0x6eaf3a224b07903681620a804c824010e057,36,0x247452a4a63836c3060601882092b52cba35fcc8c930c1fbc309800c131b1dd435f89a6991d10ce56acc6a98d2319c63206bb0ec603906460c88081631a0634c6c006fc⟩,
⟨876,0x37579d112583681620a804c824010e057,20,0x2dee0db0790991d10ce56acc8c1910102c35d876318d031a63600c6a98d2319c63200e406fc⟩,
⟨6416,0x6eaf6a1b23d7a690b3a226612587e42000fa07403801b00d506483181820bc058824011008703880a002200f,20,0xf980f480690cf01e925734c8691361f9c6198c2898aa31406278c6918ce3190639c775001a⟩,
⟨6411,0x1babd7a674449623108003801620a904c824010e057,76,0x2c743f1cc858c8a19503d240ae8a741cda28e04f20e881bc4553cc880e841cc05b00a0587972836026888f84a520b254483b791001f5c641c8b6182c301025c8c6691ab2e365f34c738eea2636006843f144526c64d98218156f318a4ad46a30d49134663c4710136428a01bf09a68fde184c00606bf0eb31de2387471781c831a46338c640d761d8c6340c698d80⟩,
⟨6411,0x6eaf3a224b08003801b40b104c824010e057,44,0x14e827907440f491bc464347b18fcc315c61a0c29990b1aec3b18be698e71dd44d8c9b30d461b4635a46a489a331e2388070e8e2f03906348c67136428a01bf09a698d006d83f7861300183190634c6c00d7e⟩,
⟨6411,0x37579d112583801b40b104c824010e057,73,0x16242a2433c08660c781dac37881c0891d1d103308046090a1cc05af865415c217d857bc89b10f6300661a0c298d291f7e4104c84907f20e84f707aa190b1d664ad477898f11a8c38747100da312e435d86b48d49235635f876318d2319c5e18be018e71dd438bc0e4131b00343f78613001831904d989a684302ade51401b606fc318a6340c698d80⟩,
⟨6413,0xdd5e7442000e106d03601820be05e02b015209904381c40ae040,25,0xa741e92279074909d429303c64aa80b5b313e41d4c1f984016b06340c698d8031a46338c6417cd31ce3ba898d930c⟩,
⟨6416,0x1ac711883c81b40d806b03241700a90500264114087,6,0xb2f18f1256a64248b60fde⟩,
⟨6424,0x67442fc0f207083681b00c905f02e01520a004c822810e08003f81b80ae02f,16,0x13de233867689a321226438c2999101afe6340c698d8031a46338c640fde⟩,
⟨876,0x1babce8892c1b40b104c824010e057,48,0x147c27507570e9216b65bf8c8c08db0f9803487a48f4e2b5856b4ad58f54321a4c30c85843026c855bc9b1944528a021f81b6001a319a63148d5934d1afc3b18c6818d2319c5f84c738c2600306320c698d8003902f2898d86fc⟩,
⟨2705,0x37579d112584001c00d5064830416e0b104c82180e2057,47,0x2a4477193111aee21187a7140c1bc44bb8a908ab11ec62d605e50f5f1ebc60f856a08681c4038bcc6918ce31903b1840d156f1aec4e389bc12df251c4ad4c018f5a0af817806bf131b318a6340c698d80317c3d808d5934d⟩,
⟨6411,0x1babda86c8c49623008083e41e40da06a83241820ba05c02dc12e0710340180060011,12,0x122212944ed156014a056c8ad8953b2c2a59c4c540f54⟩,
⟨2705,0x1babce8892c1c00da064830416209904301c40ae011,48,0x1c9c0af416108461bc4642c548928e1d660b0095a8ef110d0351870e8e201b4625c86bb0d691a9235f876318d2319c6320ba798e71c5e4c6c7af98031eb42b502be05e005be2068ab798be1ec046ac9a698c506946340c698d80⟩,
⟨6411,0x37579d112584001e40da0588264120057,55,0x47249cb937825be0b0043391de1ec64b0cc7c165d12e435d86bf8d7e1d8c6354c6918ce2e9e639c717931b1ebe5fb0c01980f1eb460307ae8ad40af8178016f881a2ade62f81a50a91085e3d808d5934d31806308c6298d006d81bf00e40c2600306320c698d80⟩,
⟨6411,0x1babce8892c2000da0588264120057,41,0x212000021180658e921e325540b7b96d82d9e642c4b90d761afc3b18c6918ce31905d3cc7381c8263662887af82df103455bcc5f06fc085e3d801b611ab269a6300c6118c506946340c698d80⟩,
⟨876,0xdd5e7444960da0588264120057,46,0x124083d13b41294c76991d2ac0219cad615ad2b563d50c858a9105be2068ab78ad4085e62f8c540f601ebe0db04b90d7606946300c6118c523564d3476318d031aa6348c67174f31ce309800c18c831a636000e406fc⟩,
⟨2705,0x6eaf5eb9d1cbb092c1f40f207003601920c104c824010e07102b80e8060029,29,0x76f220c113cc8b84a513b420f482a9615018c0b0006588681c445d3cc738e2f00343f787598ef11aec3b1816f843006946340c698d80⟩,
⟨5653,0x1a6ece8892c2500fa07083781b80c905b028013208801d00c0052008,4,0x1d3244541601512⟩,
⟨24,0x6eaf3a224b0588264120057,51,0x63b4c8e8d2910ce380cad615ab1ea861fc6f6117220aa58549860a9105be10c040d0fde26e64dc89bb0ad32d3455b47bc969d2d300db037e0e2f0390309800c174f31ce25c86bb18c5069446ac9a68d7e1d8c6340c698d8031aa6348c6718c8⟩,
⟨456,0x34dd9d112588c41e20e807003601800b10548264120087,8,0x321418bc9c68fdd28a417cc8d5934d⟩,
⟨876,0x33a224b08003e41e20e006a8300162099048021c0ae049,57,0x16472c6e59187a40f4d17402e846768ca8083630b861604951a520170bb217772e965d34ba7817110ae2114172081603906250c5018a22a984110b701671263825c81a50d7e31aa3bc86bb0eb231ac3b1895a8b6831a0634c6c0001a18923880c6918ce319035a4c700018⟩,
⟨876,0x19d112584001e20e006a8300162099048021c0ae049,32,0x28a4205849101712ece5d30be617ca14f22e7c6368a961e400db062489721ad2635475918d61d8c3880c70001831a46338c640b6831a0634c6c0001a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1788,0xdd56b1c2000f907883801b40d806a83241800b104d8264120087,38,0xb6c956028484d54afc956929e853ccb611237227444f082a105b20b26144c5518a32a244400c50189e313a60807cc8fc22a9841107b1967126385bdcc7012b52c206358c6a8fde⟩,
⟨1802,0x19d112584001e20e006d03001620a904c824010e057,35,0x5e9c38517661f981b840e409722dee1c94c62961031ac3f785cf8b6831a038806c60f200df830981b618d31b0059786bf8d7e269a6354c6918ce319035a4c700018⟩,
⟨876,0xce8892c2000e006d0300162099048021c0e0057,39,0x6410bb384302f9803145470866102c1c285cf8a961e401bf0613036c12e435a49a68d7e31aa3ac8c6b0ec62cbc35fc76e072516d03880c70001831a46338c6418c531a0634c6c0001a⟩,
⟨1802,0x69bb3a224b07883a01b00c005882a413209004382000c2049,17,0x1718017e5d94317938d2ade2b48370843528a425c82f9934d0e4a2da0c62801a⟩,
⟨1802,0x19d112583c41d00c0058826412008704001840ae049,36,0xcca17d4365068e0c245d90b94974b2e920aa80af0857108a0b9040b070a12e435a41a505f31afc635475918d600306348c6718c81d8c1c945b418c531a0634c6c0001a⟩,
⟨2705,0x12583e41e40e807003681b00d506803241800b10540264120087,26,0xa02140c2b844a60951150226a64d509c6985130a43e0889d105420b6440036f10822ce24c708d5934d256a60207e60fde⟩,
⟨456,0x67444960e006d0300162099048021c0e0057,44,0x32085d9c21817cc018a2a384330f201522211440b01c81f983f78613070a29ea53e07aa036c003425c86b48d7e31aa5bdc75918d61d8c59786bf8edc0e4a2da071018e000306348c6718c8318a6340c698d80⟩,
⟨876,0x6df34dd9d112582a01200860308124082030,21,0x174b2e2e0b3048318d531a46338c640eb21d8c211416f8816085e3d808d5934d31806308c62834a⟩,
⟨1802,0x6eab69dac707c02180c205702080c0052011,16,0x2f985d385470242173e21f07900d6931aa638042282df06946340c698d80⟩,
⟨456,0x33a224b07003681800b104c82400e0057,70,0x73a8e7a2a6a27fc121951213b4128c13117182e965f6c7a697652ec85d88bb419042ac03d50aa596f02dde3d8cb38931c0e145840613036c05be2058a29156f15a810bcc5f18a831443d807af81c80e4a2da04b9034a31806308c6291ab269a35f8c6a8ef21aec3ac8c6b0ec631a0634c6c0165e1afe3b7071018e000306348c6718c8⟩,
⟨876,0x37559d1cbb0278138090030815c09203a01800a4040005,22,0xbba971700b802fc42b8495189235a4c6a98e01d646358c6918ce31903b1816f843006946340c698d80⟩,
⟨1802,0xf907903c41d00d806a83241820bc05902c4132087,16,0x2278416cc28940f22006280c4f129a1f84567c7b19671256a4c6ca780fde⟩,
⟨456,0x19d112583801b40b104c82400e0057,61,0xca8017a63b8b3917191e905d34ba78e310192031443308461e401c28b080c2606d800682180f740eb64d88317938d2ade4d8c569081328a653c0a5214c029d6072071009721ad263142f9934d1afc63547790d762dee3ac8c6b0ec631a0634c6c012b52cbc35fcc700edc31a46338c640018⟩,
⟨192,0x66e84cc24b08802ec1200490180080022005,5,0xc00dba46ac9a6956f⟩,
⟨1802,0x19d112584001b40c0058826412008703801a40ae049,67,0x1a7c364863715ce5d9801f0f482e325c58b8d80c02aec63d4c5509e30f2e5448c4f09a30ede4a687d7154c05c04d989b1136426c64110a3016711fba10d4a2913151e40205863688541d3225c8c62834a269a35f8c6a8ef21aec5bdc75918d61d8c4ad4b2f0d7f31c03b70c6918ce319000600e40b6831a0634c6c0001a⟩,
⟨2310,0xda76c842000f907883841b40d806b03001620a804d8264128090,8,0x247252a4a63928f3064550cb70131c⟩,
⟨5653,0x33a224b08003681800b104c82400e006802b8124052005,57,0x130126ca602cc568e0f25424a8c5f602d22d9a2fcc72f8e5a1a5229a0b36967200b801905c60c4e1e402418be517772e985d34ba4974f02e20b90422887e12e435a41a5134d1afc635475918d61d8c4ad4b2f0d7f31c03b70c6918ce3190006072201c816d06340c698d80⟩,
⟨6410,0x6d3b53624b08003e41e40e807083681b00d506002ec152099048021c0ae04902080dc060011,45,0x69f0d9218dc5739766007c3d20b8c97162e3655d806018f531541e5ca89189e25343eb8aa614602ce235fc77918d21aec4ad400d13151fba4d8c9b1136605c00d2839a862f269a17ccc6298d031a636009c689e3⟩,
⟨6411,0x1b4ed90e6e849623107403601760a904c825012008703c81d80b004901c00c0040011,16,0x14d0397cbe4940b2e2e447c06010592a2444007d7182c3010006898a8fdd⟩,
⟨6413,0xdebed3b5379760f804001f80f1074038412008a03c81d80d005802b81240820380180080022005,20,0x2c8e58d4b230e5f171032a06768a681714071c36e80c22f9a5de4b8d8d8031aa3bc8c690d76⟩,
⟨1802,0xce8892c2000da06002c413209004381c00ae049,57,0x17672f981b0c5c60bb9321a55dcc571896321628a06270f203214278c39a89a326cc18bc9b2138d2ade4d8c7ee9454086a514840b16150e1425c86b498c50be646ac9a68d7e31aa5bdc75918d61d8c4ad4b2f0d7f31c03b70c6918ce319000600e40b6831a0634c6c0001a⟩,
⟨427,0x67444960da06002c413209004381c00ae049,48,0xe6a18bc9c686ca03562b9cbb3974c1e905f30be517cd14f231b454b0c4e1e405ad0b598f540e1425c86b498c50be64d34c6a8ef21aec5bdc75918d61d8c4ad4b2f0d7f31c03b70c6918ce319000600e40b6831a0634c6c0001a⟩,
⟨1802,0x369db2108003e41e20e807083681b00d606a83241800b104d8264120087,8,0x31fe5118a2413032610241882212b5⟩,
⟨5653,0x4620e807083681b00d506803241740b104d8264120087,16,0x23bc473484b1397269c3e7caae155626024a3c95a8fde30106038c0a17f1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨427,0x33a224b06d0300162099048021c0e0057,64,0x2a1e1c28b2193ec284c484cb22163a2c305890b6112a62816506cc4b985f30a8447cc27984e20b23ff0a89113a22003eb8c839909262a48e49b314a9298e5854c19182c30103f30afb0fde2c2030980d591ab269a35f8c6a96f71d64635876318d031a6360095a965e1afe638076e18d2319c632000c01c8⟩,
⟨1802,0x37559d112583601900a80500264128090043015c082030,49,0xaad092e2e285328262189c3c80a8917ca2e325f3898e13172e985d34ba49101059831bc7ac0c261ad2635475918d631a46338c640ec62fcc600c7ad18fe15a862f842282df102c10bc7b011ab269a6300c6118c506946340c698d80⟩,
⟨2310,0x6eab69db2112584001e20e106d03541a00c005882a0132090043015c082029,40,0xd945d905dc86652e965d3c32682422cda4e5c43e0f201c2624184b90d7f1afc4ad4722187f1ebe63f8980956f317c60307ae884505be10bc7b011ab269a6300c6118c506946340c698d80⟩,
⟨427,0x19d112583681800b104c82400e0057,49,0x174b04845d9043e0f2032085acc7aa09062bec1c2816f881626025148ab798fe085e62f8c060f601eba06ac5b4097206946300c6118c523564d346bf18d51d64635876318d031a6360095a965e1afe638076e18d2319c632000c01c8⟩,
⟨427,0xce8892c1b40b104c82400e0057,23,0x45ac9ea930c29e053ac98d81ab03903b70c6818d31b0046ac9a68d7e256a59786bf98d2319c6320c700018⟩,
⟨456,0x8003e41e40f007083681b00d606002e816209b04c8250120087,10,0x8209301300a6024c17982d2476518098e1908⟩,
⟨1802,0x37559d112584001f00d806a82640e20570248104060005,43,0x2de86540f482c5a59b46e681c6262a20580b884322eec5d30bea80e12f945f20be68b7f177031387900d69318a46ac9a698d51de435d8b7b92b51c4038bcc700c661d8c6340c698d801dd46348c6718c8⟩,
⟨456,0x674449610006d0300162099048021c0ae049,35,0x5d2cb8b8325187c20580e4146026381c284b9034a2dee3ac8c6b0ec6256a59786bf8b6831a0634c6c019081c4038bcc70001831a46338c640eea035635f89a6801a⟩,
⟨2310,0x3620e106d03601740b804d8264128087,6,0x8209301300a6024c17982d⟩,
⟨6399,0xdd4ed3b4dd9d112583f81f80e807083601800a9050826410e08003881a0092030,15,0x2468bde8f4d1e905d94bb404960dc210c83b798c531aa6348c6718c8⟩,
⟨2175,0xce8892c1f20da06002e8162099048021c0ae049,66,0x457887f122e2370be01768291a3d20a060190223e397c85516c9187054384ea15121f7c600c83b108231fe51eca448fdd24762418ab016b72d6c59c498e097231aa3bc86bb16f71d64635895a965e1afe6270c5118a83210388071798e01afc4d3400d0c661d8c6340c698d8000303ba80d598d2319c63207aa01c8⟩,
⟨6399,0x67fb3a219c0a004681fa0dc06a83001620a004e82000fe05a02080e807001b,10,0x45388e8113a1a9c8f985f5239a4e3c33a8972⟩,
⟨6410,0xdeb67fb3a3977125850023410107e83a01c20d506002c41520a004c821c0ae038,33,0x9a313e82c5447406650c9a63fc7a696b82cda25c86b498c20be63bc8c6918ce319035d85b40f5415a86314c6818d31b003f748b5131523564d3495a8d7e⟩,
⟨6410,0x1bd6cff67472ee24b108850023410107403841aa0c005882a414009904381c40ae038,31,0x22cc1b8015f073422502fc89a30c162c544740ae71e9064283708972318a17cc9a68d7e1de46348c6718c81aec2da0c6818d31b0000687aa0fdd⟩,
⟨6399,0xdeb6d3b3fd9d1cbb882433814008d04041fa0e907083541800b8058828013208703c815c07401b,32,0x13e823a026300f40cca39b40b2064d1cbe63fcae88f4d20fc5ae0b3689721ad26308c6298d51de46348c6718c81aec00687aa0a9616d06340c698d80⟩,
⟨456,0x67444960da06002e8162099048021c0ae049,76,0x255059bc72f8ca815b62de830105f90c1623a036c0ae71e9063fcc85180422d4632883993151566205856a0171086410c0bb3974c2faa5ca407097cc2f945f20be397cd16fe2a586270f2010fe25c86b498c50be646acc6a8ef21aec5bdc75918d6256a59786bf8b683210388071798e01afc4d3400d0c661d8c6340c698d8000303ba80d598d2319c63207aa01c8⟩,
⟨456,0x33a224b06d0300162099048021c0ae049,38,0xc7b18f52eea0b8024b182e2e2e10c0c830c3e2ade07206330972318a0d286bf18d51d64635876312b52cbc35fc7750e201c5e06acc70001831a46338c640b6831a0634c6c0001a⟩,
⟨2175,0x11806c42000f207083681b00d506482e816209b04c824010e060,18,0x8e69397269c47787cf98f826025558c0817ed300a6024483182e305e60b495a8fde⟩,
⟨2175,0x674449610006d03001740b104c824010e057,49,0xe5a19fa242848c17bd2eca32a03708ced2be034a43b790911f98643cc87123b10fe2ee07448f6312e46354b7b8eb231ac3b18b2f0d7f16d06340c2999081c4038bcc70001831a4633877501ab1afc4d347ef0c2603906320c698d80⟩,
⟨3134,0xd883841b40d806a83241740b104d8264120087,19,0x47349cb91de269c4a987cf93012ab85558c0817ed300a6024483182e305e60b495a8fde⟩,
⟨2175,0x33a224b06d03001740b104c824010e057,27,0x4f987e6190f321c48ec61f087f2dee59786bf99081c4038bcc70001831a4633877501ab1afc4d347ef0c2603906320c698d80⟩,
⟨6399,0x3755ac711803c01b00d50648264102041,3,0x3d8c5dc0f54⟩,
⟨6410,0x33a224b07e030015009004001e40d00570180080022005,17,0x17ca14ca5d307a400c731f6205877918d2319c63206bb0a9616d06340c698d80⟩,
⟨6411,0x12588c044a0fa07903841b40d806482a4132087,6,0xafb95121f983eb4c870fde⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨456,0x19d112583681800b104c824010e057,55,0x18dc34700482ec85c64b87974b2e9a5d2416f80c710f0211440b190b31fe60bc39a8430320c4d98317938d2ade21fc61301c8003425c8c62834a0be66354b7b8eb231ac3b18b2f0d7f16d06340c698d803210388071798e000306348c6718c81dd406ac6bf134d⟩,
⟨2175,0xdd567442f00f8078015c092041,14,0x5bf8c4e1e4035a476318d031a63600c6a96f731c06348c6718c8⟩,
⟨456,0xce8892c1b40c00588264120057,67,0x24687a68f481ea85adcb5b146010fe5ef8be497192e2e5c6c12f849618cc30988aa030822024c5456a1301320c48ecc7f042f317c6030c1698031ec03d747ad01c832102da04b918c0318463142f991ab269a35f8c6a8ef21aec5bdc75918d61d8c6340c698d80256a59786bf8eea1c4038bc0d598e000306348c6718c8⟩,
⟨6399,0x6d3b53623011086682000fc07903841b40d806a82e814009b04a01c40c005702480c0052005,21,0xecd122c2460bdf0f4802f05ddcbbc98f631d80b90c7a834a31a0634c6c00ef21aec21e0c6a98d2⟩,
⟨6411,0x6701c20d5060827413208c,3,0x47249cb930c⟩,
⟨6413,0x1ba9d3767444961c00cf04001f80e106082e8138099048021c10207903881a0060029,20,0x291a52a88250b5827864ed482a137808600324ba78f411e903b8c77118c517944c6c986001a⟩,
⟨6415,0x6f5f69db2104001e40e205702680c0052005,13,0xcb4124824603e10e5a1cda29d40b597cd2f805d3c43c0846⟩,
⟨6413,0x33a224b08003681740b104c824010e057,71,0x7e8492016b0eec5ef4ba617431cb45f28be3816f198829d07850f48321e6434c85884623bc32a079018f81ec63098c7f887912e43bc86bb0eb02dee45a88b598ae22d846ac9a6801e302a6024c0197ed3008410498d8d7e256a59786bf930c1c4038bcc70087831aa3ac8c6b001831a46338c640ec60356057840d01c831a0634c6c0001a⟩,
⟨6424,0x1baad63892c1fc0fc07c02000d005a02480c0052005,9,0x17cc2e9c29e00bc8c4e31c0211879018d5⟩,
⟨6426,0x12583841b00d5064830416209d04c824010e060,17,0x11de2be0642cc8d116a30a661e4c3f916c23564d34bf6980420824c6c95a930c⟩,
⟨6430,0xdebed3b53622107083601aa0c904a02000f207102b80c0052005,11,0x4a987860ca814ea643cbe68d8010f06354c690846⟩,
⟨6413,0x19d112583681740b104c824010e057,68,0x1cd205bc72d077632382468bde974c2f9429d07850f4d1e90647882a134e32343098c8c08461e4056b0ad695ab29de3d50c86815e10f020684b90d691de435d875818d52dee3ac8c6b0ec631a0634c6c0189c22d846ac9a6801a300860ccc04980320824c6c6bf12b52cbc35fc98601c81c4038bc0d598e000306348c6718c8⟩,
⟨6428,0x6eab3a222107f03e01c20d806a825010007102b8124022005,23,0x5de47a680dd1aca038462718f51ad23bc86bb0eb231ac3ba879018d51d126348c6718c81d8c6340c698d80⟩,
⟨6413,0xce8892c1b40b104c824010e057,59,0x820a8912182bee3efc8488fcc18483098c8e0fdd2b5a56ac7aa043024744f549b3062f2ade52a4a63990d306060a8bf918063008600c00f104100346314c6818d31b0017ccb7b8eea22d6614c8b6130c1c4038bc0d58d7e2636072095a965e1afe6348c6718c831c000608d5934d⟩,
⟨6428,0x6ea75919d1cbb892c33418c08003c81c20da06c03541920c1058826412e09003881a0022008,40,0x6de22cc3c48f48112e2bbcba5974f16b04f58160039325ca4b7c326934e3216477865418f812e46308c6718c81c5e2f288b5116b22d84c3098d92b523564d3456a081a2ade6314c6818d3⟩,
⟨6431,0xdd484a41f807903881a00ae038,5,0xa742f943d20ba6174f⟩,
⟨427,0x67444960da0588264120057,58,0x72d02c2057a647c4230f202b5856acc8e08781eb02068a2803082ade4a38880842f317c6030c0197ec2fcc3d807ae8f5a321a4c3098d81c81c4038bc0d592b52cbc25c86bf98c0318463148d5934d1afc63547790d762dee638075918d600306348c6718c81d8c6340c698d80⟩,
⟨456,0x6eab58e1a108003e81f20f106c0324132087,17,0x15f92274544886915342d845520996189f30a06074c0d961031ac63547ef131c⟩,
⟨456,0xce8892c2000e00588264120057,41,0x15f91ae65448c51107a210848dc0e40fc21afc5bdc9e1139d26ec4d34b0818d631aa3f7861301c900343de4c62931c1aea53ac76e18d2319c6320c6818d31b0055b47180e2231c00060b4e81ab⟩,
⟨456,0x67444960e00588264120057,69,0x8bc05402c003e209da0d4e128c24e868b01740aa414e01da2e305d2cb9817b62fb635a8bb297642ec65d887a68f480dae63ecb7816ef1ea807200af02df108a20586ba8b6828a453ac76e04601c6038884b9034a1d8c3bc8c6918ce319035d8c7000182d3a4f08ab6939d15a64dd89a6801a1ef210c0b4d01ab318a6340c698d80⟩,
⟨193,0xdd4ed3b591a9b12584001e20e106d83601800900248104060029,46,0x7a4163215ce62a8364987b0d3e38704ed162b018232a02fc06dd00905d90b8c970f2e965d34ba4974f02e2215c2f991ab31aa63489bb137226e64d3400d0f791c881cd49e1139d108a0b7c218169a318a0d28c6818d3⟩,
⟨193,0x37559d112584001e20e106d8360180099048015c060029,50,0x24d00bc054c329c73816c221a433b489d109130b46140c3d987c1c3857d87ef1610184c0304c6a8ef21aec3ac8c6b18d2319c6320763136e26e44dcc9a68e440e6a4f089ce884516d00b7c218169a0694057800d0f79318a6340c698d80⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨193,0xce8892c1800b104c82400e0057,33,0x190a10cc3c80b5a16b31ea8030440b14521db825c86bf0ec631aa6348c6718c8003055b400d0f7908605a680e4073516d06314c6818d31b004f089ce81ab⟩,
⟨457,0x6d3b64221503881a00ae0490208080022005,11,0x25412b98f62e325ddc24b02e006946340c698d80⟩,
⟨3443,0x10007e83e41d00e106d83601740b805882a4136088,14,0x88f917e282652949b398aa30586278c4e98a22a985c048d59372⟩,
⟨3445,0x6f5f69db2103881a00ae0490208080022005,11,0x254c7b02572ef25c6c24b02e006946340c698d80⟩,
⟨5625,0x37559d112584001c20db06002c413207102b8124040011,40,0x1e902eb06b986e11e284c5443f99131aea3f740d2974d2f965d980e48c6612e44d346bf18d51de435d8b7b98e01d646358c6918ce31903b18ab68ad300343de4c628b6831a0634c6c00eea⟩,
⟨6410,0x49610007d03e41e40e807083781b80d806482a4132087,7,0x57dca890e1c28bc61fcc890e44⟩,
⟨6410,0xdd56ea74dd9d112584001f20e106d83601920c00588264120071,45,0xee62e021b5caa6954c2ec8627cba5982f305a031c43c0845322248ec40b190a2c264c704b918d52dee638075918d631a46338c640ec615a64dd89b91373269a00687bc84302d34391039a8b68318a4f089ce8eea⟩,
⟨5625,0xce8892c2000c00588264120057,60,0x123033f46948ced1c384244c3f985332243968a3a8e6d102c2e1006497bd2f925d2cbb2976432262ee07448f2032143098afc89721afc63547790d761d64635800c18d2319c6320763137626e44dcc9a6801a1ef210c0b4d0e4403901cd45b418c531a0634c6c013c2273a06ac77500c1⟩,
⟨6410,0x37559d1125836c1b00c004c82000e205702480c0040011,26,0x3708f14034a644cba6976603923198c6a96f731c03ac8c6b18d2319c63207630ad300343de4c628b6831a0634c6c00eea⟩,
⟨6413,0x24c069014009c01e006,3,0xf7c0fa07c1⟩,
⟨6417,0xda767444962310bf04d824c11007d03a01b00b804c822010e08003f81c40d205702080c0040011,27,0x39d48550a14221414d029c0500321a026851489f413c612944ea15121f5c007800d081610f06354c6918ce31906340c698d80⟩,
⟨6417,0x369d9d112583f81f80fa07403841b00c906002e013208704001c40d205701d00c0040011,36,0x110e22cc1e9091d013433fc24f0ced2122614cc8897182f7a5d58bed97431e9a3d20bb297622ed01b8440b087831aa3bc8c6918ce319035d800d0b6831a0634c6c00fde⟩,
⟨6428,0x3753b4ed6467444960fe07e03e81d00e106c03241800a904c821c10007103400c0040011,21,0x185321223eb86769512093c129448d17bd1e9a3d20bb297680dc26340c6998d531a46338c640fde⟩,
⟨6410,0x6eab3a224b08083e41c20db06c030013207102b80c0040011,33,0x17652e981b5c0638845102c6470c8896b72d6c584c98e0ef21aec3ac8c6b18d2319c3b185699376269a00687bc98c516d06340613190a1ea86320c698d80⟩,
⟨193,0x67444960c00588264120057,58,0x73f0dce1e9a5ae072d0f48155c39b46b40d6614ca2e105bf97c92f9c5f6cbb217622ed0644c54b0e891e4064287aa15f91dd4030439a8b6812e435a46bf18d51de435d8b7b98e01d64635800c18d2319c632076313c2273a2b4c9bb134d08605a680d598c531a0634c6c001c8⟩,
⟨5625,0x6eab58e10107083040e206802b80a4022005,9,0x191f019e211879015ac2b5663547790d76⟩,
⟨6410,0x3755b4ed3687842000f9070836014009904501c40ae03001780a4048008,23,0x5d383d1029d11b01ea85f98e75184c5b547871613267a45d4c698d8010f06354c6918ce22ec61fcc4f987c⟩,
⟨24,0x33a224b0588264120057,60,0x323e033c4230f2032142308a5f957c16b04af4c55117622d8610cc3d987f1c0857e40af02df10f03b7440d130c29d64c6c5e500c11c880720559843000344dc89bb0ad32d3455b47bc81ab1d64635800c0972318a0d288d5934d1afc631c76318d031a63600c6a8ef231a46338c640d76⟩,
⟨193,0x6eab5399d108003f41f20e106d83601740b104d821c0e2069,17,0xd731fc2519440b0c2610f0319874c98d51d646358c6918ce31903b18c680eea⟩,
⟨193,0x37adba9d4e6744496140094036c1b00c00588260120071,44,0x304048ccc510e042a98552878a1465102c05f406097011e9a3d202dc0bb8175a2eb05cf19131dd44d34c6a98d2319c6320b4c13c22ada4e74b4d0ad300343de4c738f540dae1ccc2d88578318a2da0c680972⟩,
⟨89,0x67444960db06002c4120057,76,0x30b4326ca54187b1950227470e008c01160eb42dc002309462f9c69498fa182002e80b4815e025601dc0d28059102c514876e00c11ea81b5cbb317ad2e305d30c7397262e4a5c8cb91172804e663280340ab3086003dc2d8801a26e64dc89bb136e15a65a689ce956d0af03de44b9034a31844d346bf0ec61de46348c6718c81aec1ccc5b418c531a0634c6c00018⟩,
⟨193,0x8c015c07002000c8050022005,2,0x1398068⟩,
⟨361,0xfe07c83c81d00e106d03601ac0d50668324152087,20,0x2a1c42a87df111f28f64ae8c5092a6312e6148c27984e305843347e615be2be059c47f09465⟩,
⟨381,0x33a224b07e0300138098040015c09a0380180080022005,21,0xb02e603d20bb197680a8c151c06086d01de46348c6718c81aec2da007b98c2318a6340c698d80⟩,
⟨427,0x10007d03a01c409a04101e0074022005,6,0xbec973415bc19a80580cc4⟩,
⟨427,0x67444960fe07e030013809804001c40ae04d0180080022005,29,0x8d1110e1b681bc97681e823d200d585460a7a16c45500790152805f4c6118c50be64d3477918d2319c63206bb0b6831a0634c6c0008c⟩,
⟨456,0x375214107e033013c09804801c40ae04d0180080022005,20,0x70c0f6003902de0134095466217181e905d94bb197681ad263141a518d031a6360024e008c⟩,
⟨3443,0x19d10a003f018009e04c024010005701c00c0040005,15,0x1a2c03f068e0da063141a50ef231a46338c640d7616d06340c698d80⟩,
⟨427,0x33a224b07f03f01980c004c024010007102b80c0022005,28,0x2e3602687a683da0d4e14e82d88d730db407209c10675035612702f9934d1de463486bb073316d06314c6818d319506338c640d80⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6417,0xdd483f0180080026810406002000e806402800c,8,0x6b819a8b980f482ec65da02c20665⟩,
⟨6419,0x6eab3a224b08083841b40d8060026012008703881a40ae030,62,0xf40af207662bd4353970f2e6c5f6c7a68d681acc5d88bb4010c0a301a382fc991100ce09cc36800f30b6215e421801ab195005a4b5b96b6102c3098744887818cc3a64c6105f3269a63547790d760e662da0c628eea2dee5978c700d7f1d646358c6918ce31903b18c6818d31b003d5000f001a⟩,
⟨6428,0x6eab58e0fe07c83c01c20da06c035819a0c906002c4120087,11,0x60c8c29923b219a05a4adf15f02c265bdcb2f18e0⟩,
⟨6432,0xdd567444960fe07e03e41c20c0058824010e08003881a00ae011,32,0x12343d347a417be1aea072424b0c26323806ac4b90d7f1afc63547790d760e662da0c62801800b23ba875918d631a46338c640ec631a0634c6c0001a⟩,
⟨6433,0xdd5674449610107c83841800b1048021c0e2057,64,0x3d02bc81d98af50d4e5c3cb9b17db1e9a35a06b317622ed0043028c068e0bf264446540169184c3c5003382e2102c09cc18786d001e616c42bc843032405adcb5b0f28069463082f9934d31aa3bc86bb073316d06314c6818d31b005bdcb2f18e01afe6348c6718c81ea8007800d191300b200606bf0972⟩,
⟨1773,0x92c13008003e81e40e206a034015c082020,8,0x2f981bb45328ae731a0634c6c00a96⟩,
⟨6434,0x6f5f755af4ce8892c130079038815c082020,15,0x17545bf854a2f9a5da076318d031a6360077516f731c06348c6718c8⟩,
⟨6435,0xdd5674428208003f81e40e206802b8104050006,31,0x1ed00f98b000f3e285073f0e5a1cda2ff06b30b8416fe5f24bed97432ec85d88c6a8eea2dee638075918d631a46338c640ec631a0634c6c00d77⟩,
⟨6436,0x35e99d108083c81e00e106001e40ae0300100064022005,14,0x13a06db00d003cc2ea8ec631a46338c640a9616d06340c698d80⟩,
⟨6436,0xdd56bd33a224b080838418009803c81c40d00570180080022005,27,0x31cba599232ec8151cc920eea2dee638000f0a961e9a5ae07a406ed1ea83b18c910b6831a0634c6c00ef231a46338c640d76⟩,
⟨6419,0x6eab3a224b08083841800b1048021c0e2057,47,0x16102fc992302161b6c09505d50af210c0c920f4d2d703d20c9106ed152c3c80c909913003c00684b918c20be64d346bf0ec631aa3bc86bb073316d06314c6818d31b00006077516f731a46338c640daa31c035a402c8f54⟩,
⟨6433,0x1ba9cbb892c2020f907083000ae0410180080032011,30,0x35383b32e6c3d3410f17622ed017e400006ca1acc136426d00f309ca091c13986d02d6e5ad8c6285f3269a3d502d882de06946340c698d80⟩,
⟨1755,0x37559d112584041c20c005882400e2057,37,0x28e0db61754790192105bc10bcc5f0f600ad4644c4b9034a318063088d5934d1d8c63547790d760e662da0c6298d031a6360000c0eea2dee6348c6718c81b5463806b48059⟩,
⟨6419,0xdd567444960fe07e03e41c20c906002c412008704001c40ae011,12,0x35664704b90d7f1afc6348c6718c800300164775001a⟩,
⟨456,0x674449614107e033018009804802000e205701c00c0022005,15,0x4e080e4017d19503bc8c6918ce319035d83998b68318a6340c698d80⟩,
⟨6433,0xe403a01c20d806a8334192087,3,0x4334adf15f0⟩,
⟨381,0x33a224b07e033018009804802000e205701c00c0022005,13,0x13821ae605f40e4073316d06314c6818d319506338c640d80⟩,
⟨456,0x6eab3a224b07e03e41c20c0058824010e08003881a40ae011,50,0x9b089ce2818504088f9538215227504f1817d322625c89a6801816d000687f095522dee6274c1c154332426144c50154c28ca205843c18d51d64635836d9671184c319876318d01dd4634c6c00e992cbc63806bf98d2319c632002c8d7e⟩,
⟨456,0x37559d112583e41c20c0058824010e08003881a40ae011,49,0x14992af0502ca09911f22fc5294b3681c832426418c2898aa310e60c8c50189e313a5548aa1954c28ca3f8440b0c2610f0319874c91ab269a35f8c6a8eea2dee3ac8c6b0ec631a0634c6c006db2ce25978c700d7f31a46338c640059⟩,
⟨3443,0x6eab58e10007c83841b40d806a8334192087,10,0xaa392bc31424a98c29184f309c6484b099671⟩,
⟨6419,0xdd5674449610007e03e41c20da06c030013009004382000e206802b80e0060011,28,0x15ce1b287a417661aea07246130d7302fa63547790d760e662da0c62965e31c035fc75918d631a46338c640ec631a0634c6c0001a⟩,
⟨6435,0x43a1b607b02e016e0b10530294136036,4,0x26c22738a061410⟩,
⟨6419,0x37559d112583f01f20e106002c412008704001c40ae011,51,0x5d9836d01c9162a30984d38fe1223e648cc4e98382aa454e0a9810a928c03c504ea081613c621145519913324025c89a68d7e31aa1ccc5b418c500305bdc75918d61d8c6340c698d800db6006879416712cbc63806bf98d2319c632002c81c8⟩,
⟨6432,0x1a6ece8892c42209804001c40d004d0180080022005,17,0x53d110e0b781f188ad04aa026848c09172e305ef4c62834a0be64d3424e008c⟩,
⟨6436,0x33a224b108030013008002b80e0060020,15,0x17d4332868e0d941850b9617651ad263142f9934d16d06340c698d80⟩,
⟨6437,0x6eab3a224b10884001f20e106d036013008704001c40d005702080c0040011,26,0x4a825731ec0b8024b0c261ae632a0c9017182eec0d28c6a965e31c035fc75918d631a46338c640ec631a0634c6c0001a⟩,
⟨6438,0x3755ac710e86a01f20ee06482dc152087,9,0x16c21f7a43307f08f1431aa3ca0b7b98e0⟩,
⟨456,0x1baace8892c1f20e106002c412008704001c40ae011,69,0x12bd31ea55ec0118ed12e2c0dc412b81c905c03098c93008b29822274a4694a531546278c4e954c319460b078a0ab328bc1bd447989d415461e4054a04e40c281b0cc921765324a59b4c8981c812e40d282f9934d1afc63543998b68318a0060b7b8eb231ac3b18c6818d31b001b6c00d0f282ce25978c700d7f31a46338c640059⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6419,0x6eab3a397712588843500fc07a03a01c20d506483001700b1054821c10007102b8134040019,46,0xa06089d223e0db88550cc415ce5b087a415c22ec65da0950068e25724e5c2fc864d3222019c03702730da025c8c6105f3269a35f877918d2319c63206bb05b116d003cc00d18ca156655bc56a18c531a0634c6c00fe1⟩,
⟨6437,0x37559d1cbb892c42210007c83841b40c0058821c100071034815c040019,46,0x1b808ad02be0250453889d294a59b4c8998aa313c5548aa60ca828ca35cc40b0c2610f0319874c89721afc63545b40eea2dee3ac8c6b0ec6003459c4b2f18e01afe6348c6718c831942accab78ad4318a6340c698d80⟩,
⟨6419,0x6eab3a397712588442000f907083681920c005882a410e080038815c040019,39,0xdc0456815f0128229c44e94a52cda644c6540d7312e42da000d18ca156655bc56a18c531a0634c6c0155231546278aa614651afc3c50c6a8f282dee59c4b2f18e01afe6348c6718c8⟩,
⟨456,0xdd567444960f9070830016209004382000e2057,57,0x8a7113a1b28a52966d2ecc1b40b93027305c43098c8998aa313c553078a1465102c105cc92974c3194649055980f30b6255bc56a0579086007204b9034a318435f8c6a8ef21aec1ccc5b418c531a0634c6c000182dee1b6c00d0f282ce25978c700d7f31a46338c640059⟩,
⟨746,0x6f5f4dd9d10d403a01800ba05c02c415208804381c40a004d01c0080036011,18,0x88f82ea2812227444398ca06f22acc037061204aa0268bb4171b12e42da0046001a⟩,
⟨6419,0x10e87f03d81a807e83e41e00e807083541980ba05882a4114088,9,0x14992af0502ca09911f22fc5294b369465⟩,
⟨6437,0x1baace8892c1f20e106002c412008703881a40ae011,59,0x648c88f8fbe215227504f182ea1e90644cc551887320c6278c4e983230705548aa60ca828c051947f08d73102c3098692087818cc3a642f991ab269a35f8c6a8ef21aec1cccc6280181dd45bdc75918d61d8c1b6cb38965e31c035fcc6918ce319001645d601c816d06340c698d80⟩,
⟨6438,0xdebe9bb3a224b08003e41e40e807083681800b104c021c0e206802680e0040011,18,0x17515520aec519416f0308102c0954186171b12e463141a505f316d01270046001a⟩,
⟨6419,0x4001fa0f907903c01d00e106d03601ac0d506603241800b10548240114087,13,0x19133154621cc83189e313a60c8aa9154c1fc25180a329671⟩,
⟨6438,0x37559d112583e41c20c906002c4120087038815c070011,39,0x5c64ba680bc018e2058c898f48324c12706540d732c2625c88d5934d1afc3bc86bb0733318a006077516f72cbc63806bf98d2319c632002c86db00342eb00e40b6831a0634c6c01925⟩,
⟨457,0x1baace8892c1f20e106002c4120087038815c070011,66,0x95412bd1cbe32a0abd88af115a3b441b8815f0116229c44e98ca294a2accc551906313c60c8aa614601e285194b3681a50c243d20ba697661aea0724613192612e417cc6bf18d51de435d839998c500303ba8b7b8eb231ac3b1836d801a1e5059c4b2f18e01afe6348c6718c800b22eb00e40b6831a0634c6c01925⟩,
⟨6438,0x21d0db06a01f20e805c02dc1620a904d822010e036,4,0x32463ef888f90a9⟩,
⟨457,0xdd567444960f9070830016209004381c40ae011,57,0x148d134c5294b368f4d1e9035d46130fe1324c62a8c4f189d30705548aa614601e2827502bb081613c616c44228aa3039264949a68d7e31aa3bc86bb0733318a0060b7b8eb231ac3b1836d801a1e5059c4b2f18e01afe6348c6718c800b22eb05d681c816d06340c698d80⟩,
⟨6437,0x1baace8892c1f20e106483001620a9048021c0e2057,59,0x5b0889e10aa215e447ca04889d06f2019c037027330a25ca0c500f482aa45530c898fe128ca46ac9a68ef21aec1ccc77516f72ce22eb00e405b116d003cc2bc98c200300068c650ab32ade2b5021801c9318a6340c699613195035cc36d965e31c035fc02c98d21afc6338c640d80⟩,
⟨6439,0x6d3b58e24b04c02400e205702080a4032005,15,0xadc187815e10f001c01a518c231aa1cccc6298d031a6360077500f3⟩,
⟨456,0x6eab3a224b07c83841800b1048021c0e2057,60,0x2c8633b470e166d185e34a47a68f4800ba5ca0139987e0b7c0b88c508c262a98649478a1465102c649c07985b10af210c00e48bad17580720b388f28069463086bf18d51de435d83998b68318a006077516f72cbc63806bf80591d646358c6918ce31903b18c6818d31b00391036d801a⟩,
⟨457,0xda76b233a224b10884001e80f207083701b40d806a83241800b104c024010e08003c81c40d0011,35,0x4d749a70e131c386418c3e9832301c61447e61096219a3f84a3a95be2be0205865400cf324025c89a698d531a46338c64073316d06314c6818d31dd4391000d174c⟩,
⟨6432,0x3755af4ce8e5dc4960f0060026010007902b80c0040005,28,0xbea161008597672e4c5ca4be617cb2f8e2dfc2ea8ad40af235a4c6118c50be63b18b7b98e031a46338c640a9616d06340c698d80⟩,
⟨456,0x37559d112583841800b1048021c0e2057,46,0x710c4e184c072421819202cda59c8bbb0f48324864883768a9617703a2479001c8003425c86bf18d51de435d83998b68318a006077516f71b5435a4b2f18e01afe016475918d631a46338c640ec631a0634c6c006db⟩,
⟨457,0x11804001f20f207083681ac0a9,2,0xa301465⟩,
⟨456,0x1baace8892c1c20c005882400e2057,41,0x17272f980a385bf85d51e40072416f123b085e62f8c168f601eb43d7c2b501c80db635fc1a518c0318463148d5934d1d8c635400c0b6831a0634c6c00eea2dee6348c6718c81b5463806b48059⟩,
⟨1755,0xd646a6c1e80e806c035419a0c904d826010e01c00d806002200f,10,0x67695ef07a0425829d054631846314c6818d3⟩,
⟨6437,0x4600ae0380100064022005,2,0x6080f3⟩,
⟨381,0x33a224b07e03d01d00d806a8324180098048021c0e206102b80e0060011,31,0xd78b980f4801e80228bb197680db61520c92817d0da017cc9a68ef231a46338c640d7601345c60c920b9e0034127c3998b68318a6340c698d80⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6440,0x1a9b12584401fc0e006602600e2069030815c0820380180080022005,36,0x1d1a0e1835283d007b435a029d0707029235a8bd397301e9a5d98bb197680a9001c816f0255011832a06b498c506946340c698d800be64d3477918d21aec2e7804d049f⟩,
⟨1755,0x674449611007c83a01b00d5066832413008703f81f00e2069030815c0820380180080030011,33,0x88706dc0f8c74689ff098c01b812a8d452fb603d004506652ec65d8836d85480a7a3524c6298d031a636002f9934d319c63205cf0f282ce2026800d049f⟩,
⟨1755,0xd916bd33a224b08803e41d00e006c035419a0c904c021c0fe07c03881a40ae04101c00c0040011,14,0xbd417270e0e64942ec06db1ad42e7800d049f1c406348c6718c8⟩,
⟨6441,0x6f5c49609804001c40ae04101c0080022005,7,0x1524c9297682e506340c698d80⟩,
⟨1755,0x6c8b5e99d112584401fc0f907403801b00d5064826010e07c03881a40ae04101c00c0040011,12,0xdb664a07a6992900342e787100ef231a46338c640d76⟩,
⟨1755,0x1b4ed916bd33a224b08083e41d00e006c03541920c004c024010e07102b80e0060011,41,0x887115e183872d01e91cfc33fc1f1891711f21b6c7a699292e0a3d300be809a2e245c60bde99240be64d34c6a8ef21aec1cccc628b9e16d06340c698d80003c0068b38849f1c406348c6718c8⟩,
⟨6440,0x3e41ec0f407903a01b40d806482e016e0b1054826c10e036,7,0x6498c4e982c3070552ca9d8fe1⟩,
⟨1755,0x1baace8892c2020f9064830016209004381c40ae011,50,0xb1d16242c6c4340b74159b226c51a4c5c18532b8460b07de96c22a6a5c0cc940fe113a8276840b09e3108a2a8c36d961312e44d346bf001816d03ba8b7b8daa1ad23ac8c6b0ec631a0634c6c001c82ce25978c700d7f31a46338c640059⟩,
⟨1469,0xdd5674449610107c830016209004381c40ae011,25,0x5bd020003906248c66184c1b6c4b90d761ad200607750eb231ac3b18c6818d31b0038800e418e031a46338c64001a⟩,
⟨1755,0x6f5b75397712583f018008003081600ae0410180080032005,19,0x5cc0bb1835e0d9417e40338ae7021609cc7a406d0318a6340c698d800be64d342d880f3⟩,
⟨6442,0xe004001840bc05802b813408203a010006c032005,12,0xbea042c0a497242e605ca4bd297a42f461bf86b485b1⟩,
⟨1593,0x119070030010007c03081780b005702080c0040019,8,0xb0818e4bd297662f345c90b931723⟩,
⟨6443,0x6eab58e0fd07c83d01b40d8066832416e0b1054826c10e036,11,0x58d886196c22a6a64a0a328f1431aa3ca0b7b98e0⟩,
⟨1469,0x6eab3a224b08083e41800b1048021c0e2057,54,0x613007b3256275008c8639195064a86b50f4d2e0a3d3036d8120102c649c2ec156f15a815e421805bd12e40d28c6105f3269a35f87790d760e66631400c0daa1ad23ac8c6b0ec6173c38800e40b6831a0634c6c0001a2ce25978c700d7f31a46338c640059⟩,
⟨381,0x1baace8892c1f80f9064830016209004381c40ae011,33,0x1926305860e07f0989d3144275040b154c13c62114551817d2c2625c89a68d7e00302da0c6818d31b0038800e416712cbc63806bf98d2319c632002c85bd⟩,
⟨6443,0x1baace8892c13009003881840ae04902080c0022005,19,0x1ec08000e4189231986bb0d6906943ba8c700eb231ac6348c6718c81d8c6340c698d80⟩,
⟨6444,0x1ac8d4d867031811c07e83701aa0cc05882801300900308104030005,10,0x8e6938f0a8c05248ef0ca831846314c6818d3⟩,
⟨381,0x1baace8892c1f20c0058824010e07102b80e0030011,62,0x88f92ba215c4a9cadf192c246a6144c1017f130586050c5098a0314455306e68fe128ca1c0840b17a72e6002e8bb317632ec4152029e85f3269a35f876316712cbc35fc02c85bd093e584c0be8c2632560068ba6171832482e7871001c831c06348c6718c80e662da0c6298d031a6360000c0972⟩,
⟨381,0xdd567444960f906002c4120087038815c070011,38,0x30a05f52ecc5ca404517262e44095405b992505bc17600be9718324825c81a505f3269a1cccc6280181b5435a402c8b9e16d06340c698d800034127c71001c831c06348c6718c8⟩,
⟨381,0x6eab3a224b07c830016209004381c40ae011,37,0xfbe305864a07f0989d3144275040b154c13c62114551817d2c263098c958972269a35f800c0b6831a0634c6c016f71c40072000d16712cbc63806bf98d2319c632002c85bd⟩,
⟨6443,0xcbb892c1c008003081600ae04d0208080032005,17,0x173002925c8c2fc84aa0d5a14d0c9505f3269a2b50c6298d031a636002d880f3⟩,
⟨6445,0x11687203500fd07403601aa0cd06482e0152087,6,0x88f92ba215c4a9cadf0fe1⟩,
⟨381,0x37559d112583e41800b1048021c0e2057,61,0x59500bc30c81710c66184c64b4654192b30a260b0c5098a031441b6caa601201e28519440b19270bb055bc2bc843002fa16f4b388f2812e40d28c610d7e31aa3bc86bb0733318a006077516f71b5435a4b2f0d7f00b23ac8c6b0ec6173c38800e418e031a46338c640b6831a0634c6c0001a⟩,
⟨381,0x1baace8892c1800b1048021c0e2057,38,0x2a500732ece10c0be6192017062a386c60a961d123c800be801a12e40d28c6a8733318a00607750daa1ad2016475918d61d8c2e7871001c831c06348c6718c816d06340c698d80⟩,
⟨381,0xdd567444960c005882400e2057,33,0x25f2e300b7824f8ad4324810bcc5f05b11ec015a80be8b9e1c400720c70097206946300c6105f323564d34c6918ce31901ccc5b418c531a0634c6c00018⟩,
⟨427,0x36459d112583e41c20c906002c412008704001c40ae011,35,0x644cb5b01ab02d254e0c94147323564d346bf0eea28ca63ec00d09d40d8625c8bb418e702fa1cccc62801816d06340c698d802dee59c4b2f0d7f31a46338c640059⟩,
⟨456,0x1a6e1258440130071024810407e0300100060022005,11,0x14e81ed008a0134095c1700496318a0d282f9934d⟩,
⟨1469,0x6eaf3fd9d107c83a01c20da054829811005702080fc07402c,14,0xaa1982c2d6e447c7a7140911a222744438d7f31a0634c6c01465⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨427,0xce8892c1f20e106002c412008704001c40ae011,60,0x2d805bd4861837c28c43a10654009f2e025ad872703791e920dd004580d20b7a06ac7f09473184c0720c8a98ca156623cc85485b10f202a504ea14653252185036d06c331f625c86bb18c20be64d346bf0ec6319c63203998b68318a6340c698d8000300164b8d97352ed0639c0be801a⟩,
⟨456,0x6c8b3a224b07c83a01c20cc064830016209004381c40ae011,32,0x102c02f024e1913195025c88d5934d1afc1cccc6280181dd45c6cc73801a1ea83d245d601ab16d06340c698d8002fa5bdcb2f0d7f31a46338c640059⟩,
⟨456,0x6c8b3a224b07c83a01c20c906002c4120087038815c030011,41,0xe1c30fa4d742ba18511c1e4258c9095be2be007206bf0e441ea85c04b36965e1afe6348c6718c800b23d245d601ab322a632855985760a7a00609a685f3318a639c0be801a16d06340c698d80⟩,
⟨1469,0x34dd9d109403e41d20c902080c0022005,4,0x102c031ca398e99⟩,
⟨1755,0x4600ae0410100064022005,2,0xc9285b1⟩,
⟨427,0xce8892c1f20e1064830016209004381c40ae011,52,0x223e45f8a0994a52af062a8c4f189d30585530aa18fe128ca2058c7501c80b7a25c86bb0d7f235635f876300592e9e6454c650ab30aec14f49a685f31ea85c0404f8f49175806ac36d97280e662da0b9a98e702fa006000d18c2318a6340c698d80⟩,
⟨456,0x1a6ece8892c22009803881240820300100060022005,14,0x1e708870a74022c045009a04ae0b8024b034a0a7a4d342f998c5⟩,
⟨6432,0x6c8b3a224b07c830016209004381c40ae011,69,0x192d309e60a0b5e8c9c218656f86540f49029219d406908b52a6a14e844399281b9a0f681f109d415461c0804d06da0d8663ec2a4049f173c59c4710165e2dee35fc6bf18d2319c0164b9a97682f526454c650ab30aec14f49a685f30b7a5d3c0d58c2603901b6cb94001a2e36639c0be8733318a2da000c18d012e46320c698d80⟩,
⟨6439,0x1babd3767fb3a39a307c83a01800a9044021c0fa07101d00c0040011,26,0xc1989c8304e415ca9c111f0d163d3885494090d28234458a89d4113a221c36d06c301a42eb0c628b682ed0639c00d1465⟩,
⟨6443,0x6f5f6479d113303e41e80ec06c032416e09b04c021c0fe07102b810407e030012006c030011,33,0x189d28f44134b6010c31d0832a0727037906e8415c04508870d1614e846886a7319c63202bd853d318a16f4a32881631d40068ba78ec61aec6340c698d80⟩,
⟨6443,0x3757b23ce8892c1f20c0058826010e080038815c040011,50,0xc93182c30706274c51154c2e0a3d38c95879013a82768c9486da0d8635f8bb4191528ca5c047a499271fc22058c750ec61aec16f461301c82e366320ba798ca156615d829e934d0be663142bd86db00345ca0c738b6831a0634c6c00972⟩,
⟨427,0x33a224b07c830016209004381c40ae011,67,0x64984ea09e305d434a46540fce325a3accc28982c30703bc46a318a131406274c510e1d1b4655305cf0f5432565c047a499271fc2519440b18ea324006ac2de8d761ad235246bf0ec631a4633802c974f0af6632855985760a7a4d342f98c2603901b6cb94001a2e36639c0be8733318a2da000c18d012e46320c698d80⟩,
⟨1469,0xdd5e7444960fc07c03a01b40d80600260120087038815c060011,47,0x3f30c160d29223e0268854940907c42a8c4ea0fe1113a221cc9486da0d8663ec0690bb01e926354c650ab30aec14f49a685f3184c0720b8d96f71e42152836d801a2e501cccc62976831ce2da0c6818d31b006348c6718c8⟩,
⟨6378,0x6f5f69dac8ce883d01d80e806c03241700a904d826010e07f038810407e030012006c030011,19,0x430c6540e5f06f20dd004508870a74234435398d531a46338c64001a0a7a6314c6818d3⟩,
⟨6378,0x1babda767444960fd07903b01d00e106d03601aa0c004c024010e080038815c060011,44,0x282655ec88f98aa3058613c7e60de61c305ae07a718ea21522a8c3c809d413b43f84c9486da0d8663ec2f9934d2ed030980e4171b3190391004f86db2e501ccc5b4173531ce0068c6118c531a0634c6c01672⟩,
⟨746,0x37afa6ecff67442000fd07a03a01b80c005d02e01620a9044021c0e204d01c0080036011,16,0x294655ec44e98aa06f260a003702ea04aa023024e09722e36645400d0b68⟩,
⟨746,0x37afb7cd6467fb3a210007e83c81d00e106e03681b00d506483001740b805882a410e07101c0080036011,25,0x111f257442a8c1612a02d88613c7e615be21866484af80ca805d46354c6918ce3190645400d0b6831a0634cb390fe1⟩,
⟨6432,0x2000ff07e83b01d00e106e03601aa0c905c82a410e060,10,0x6f318501c3062aca89157b28b25558b390fe1⟩,
⟨746,0x37afb7cd6467fb3a210007f83f41e40e807083701b40d806a83241800ba05882a410e0710300080036011,22,0xa09957b223e62a8c16184f1f9837988548e1813a827684f182ea32403f84c8a801a16d06340c699672⟩,
⟨6439,0x1b4ed9084a00e204101800a4022005,2,0x638878⟩,
⟨746,0x33a224b070830016209004381c40ae011,54,0x7a702ea175a3d50c75009f1c886308b9a991531942acc2bb053d269a17ccb7b965e1e4235fc2de9914102c649c7590eee1aec5d3cc6a98d2319c1528bb40c2603901b6cb94001a2e36639c39998c516d0632076318d031a636000d5817d00b200606bf0972⟩,
⟨427,0x19d1125830016209004381c40ae011,65,0x10c31cbe32a01ba0149011614e844383da07c42a8c3c8009a0db4152024f8b9e1bc40ba8b3905bd32282058c938eb22cbc3bb8790854a035630980e4191531942acc29e85760db625c86bb0d7f0be64d346bf0ec631aa6348c6718c80e662da0c6298d031a6360000c00592e365ca0b9a974f2ed0639c0be801a⟩,
⟨456,0xdd583f018007102080e0060020,3,0x2eb03688f49⟩,
⟨746,0x1a6ece8887436c1a807c83a01620a904d822010e036,3,0x64984ea1465⟩,
⟨1469,0x1b22d6384001fa0f907803841b40d806b03241800b10548240114087,10,0xc9099132cbc5bdcc2898a02a985c04a399465⟩,
⟨6378,0x1babcff67473499770fe04001fa0f90798384082030012008002800c,10,0x1ae06651b9a19341be0f442dea5cd4c738f4c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨6378,0x33a224b07c83841800b1048021c0e2057,52,0x3242644cb2c18ea30a262a8c50189e313a553036b0d7f23564d346bf00591dd46328559956f15a801b8033946528e620581878c2605c409cc079801a2e50639c1a518c82e0207202d88579086006acc61017d0e66631400c0b6831a0634c6c00972⟩,
⟨288,0xdeb892c1c00ba05882a410e07102b8104040019,6,0x9005c8173c16e06bf001a⟩,
⟨6419,0x34dd9d1cbb892c2800c004000c0040019,8,0xbf21a382c218c50be64d342d88b68⟩,
⟨6421,0x2000fd07903a01b80d806a83241700b105682a4110087,15,0x5708b5c90ae2154447cc28182c315662a4c57157b294652a0a049672⟩,
⟨6441,0x37afb4ed6467fb3a210007e83c81d00dc06c03541920b805882a4110087038810404800c,16,0x218632a072f8ed106f20dd01b988a7113a64544b918d531a46338c641672⟩,
⟨6443,0x1bd7cff67441da0b1038810404800c,4,0x113a0de8a540ed1⟩,
⟨427,0xce8892c1800b1048021c0e2057,59,0x64a4c901914325659b4759165e2dee3d387770f21175a2eac7aa191331d4391009001c8184c2058033806e05c40c20c65030f04e62acc07985b12ade2b502bc8430035600684b90d761afe0d28c610d7e1d8c6348c6718c80e662da0c6298d031a6360000c00592e505da0c73817d⟩,
⟨381,0x67444960c005882400e2057,38,0x34f89da0bf21b2424804da09ca098813982de32260720309042f317c16c47b0056a03565da0b94171b31ce05f44b9034a318063082f991ab269a1ccc5b418c531a0634c6c00018⟩,
⟨427,0xd37674442207d03c01c009a04802080e80600290100044010005,16,0x6e0221c66183df18200938154829c018e5eb4b8c174c108a0578573808c⟩,
⟨6378,0x1baace883e41c20da06c032418009b04c021c0fa07002b80c005202000d8060022008,37,0x25c054c221c127069407b414e805806c92e645d940d5808c195035cc6388d761d8c5978c700d7f0a7a6314422815e00342b9c5b418d031a6360079416b31db86348c6718c8⟩,
⟨6441,0x1a6ece8892c2520c004c02400780380180060010005,23,0x22c443824e0d280f6829d06c900905d90b8c970f2e965d34ba4873316d014f49a685f3086015e4c6118c5⟩,
⟨6378,0xdd567444960e106d03601800a804c024010e07d038015c060018,28,0x1e4063a84330c26018e156cc948ae70be64d3476318d531a46338c640733086015e4038001a31846314422881616d06340c698d80⟩,
⟨1371,0x1bd7dd56b233a224b07083681b00d506002a013009004381c0060018,42,0x127008c07be32a04438d7301863c8072d0866184c3d50154829c018e156cc7d974f2e3663543998eb231ac6348c6718c81d8c14f49a685f3086015e403818c2318a21145b4015e102c6340c69801a⟩,
⟨6446,0x67444960cc060026010007c03c01c00c005702400c005202000c0044010005,32,0x712192073180f501e8304015480c701025e68bd6977d2f065d30bb217633248151c6bb0d691a923b184228b6831a0634c0af008c19506338c640d80⟩,
⟨6447,0xa083300f807803801a80c005702681200820300148044010005,23,0xe243240e6301ea03d060802a9018e0204bd6174b2f025e68bbd17642ec65d886bb0d691a9221140af008c⟩,
⟨4302,0x1baad3767fb3a39a30fc85001fa0f907883841b00d506483001740b104d821c0c0020,37,0x9d40d3e4330364868b2d84229ca60935d2b842274a468e131c384338a52987e30a262a8c5098a0313c62744b918c52dee6380c6918ce3190211440b145216d05ad0b3695f6⟩,
⟨6448,0x37adba9da769bb3a224b0a003e41ee0c004c024010203c01800a4030005,18,0xb6c8f4d1cea2c2815486c932526354c6918ce31901ccc03818c2318a21145b4015e⟩,
⟨4302,0xdd567444960f907083241800b1048021c0ae018,62,0x12703ce2e2e14e844380810cca229c27299302c0c4338c97992e011832a06b98f280e663ac8c6b0ec60af610c02bc98ca156614f49a685f300e00068c610845102c2da072216b41e90156cb2f18e01afe63a8a290576318a6340c698d8000b200606bf09721de435d876e18d2319c63200be8c71⟩,
⟨4302,0x6eab3a224b07083241800b1048021c0ae018,58,0x46024e19500f3884b053a0a8c1994b8c833432525d34ba500c910cc3c8086715f62c200d282f9934d1d8c635439998d6086015e4038001a3184211440b0b682ce43d202ad98ea28a415d8c628edc31a0634c6c0017d003035f84b90ef21aec5978c700d7f31a46338c640059⟩,
⟨1371,0x37559d112583841800b1048021c0ae018,76,0x1cbe1df8ae5009525420938c5583ce257252c444d0ca80a74151844e86dd0cca229c576171906685ec4c94974d2e94215c0d28c26219c59b4b3916b41e90156cc750972069446ac6bf18d51de435d8399965e31c035fc02c8eb231ac3b18218057931942acc29e934d0be601c0c61084516d0057840b14520aec0060c628edc31a46338c64017d31a0634c6c0001a⟩,
⟨427,0x19d112583e41e20e806c03541920c004c021c0fa070030815c0600290100060022008,29,0x546212c02c8654004e2e6006acb8c17633248151c5d018ce319000682bc98c20a7a4d342f998c5108a2da0c6818d31b0031c47941671⟩,
⟨427,0x369d9d112583f01f20f107403601aa0c9060026010e070030815c0600290100060022008,30,0x1c0be7212c396865402a9018e013805e974f2e363d200d5967131aa3bc8c6918ce319035d82bc98c2318a21145b418d031a636000af001a⟩,
⟨336,0x6eab3a224b07c038015009802b8104040005,17,0xd8c02a03c806b491ab269a3b18c6a881631a0634c6c00e2031c06348c6718c8⟩,
⟨4302,0x19d112583000c205702680e80600290100044010005,22,0x44387b404b81b2414e04e52ecc5d2c04082a62e325c5c04600bd1aec3b184228b6831a0634c6c0015e⟩,
⟨427,0x1baace8892c1f20da06c0324180098048021c0e006102b80c0052018,41,0x14b1193862a8c2790cd212c56f8b1715f12c6e5bbc0d5961031aa3b7075918d61d8c59c4b2f18e01afe634865410ce00e010c02bc98c20a7a4d342f9801a0e662da0c6298d031a66338c640d80⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨427,0x1baace8892c1800b1048021c0ae018,36,0x2e965c5c0d2809e184c06ac0a80e200ab62058a2904300a7a15d82bc8972318417cc9a68d7e1d8c1ccc5b418c531a0634c6c0001800b20068c700edc31a46338c64017d⟩,
⟨1371,0x1baad646a6c49611008003e81f20f107083681b00d506483001520870180080022008,20,0x4a833c00461624195054486b9918923564d3400d0fcc1fc25840c6b18d52bec5bdcc7018d2⟩,
⟨1371,0x6f5b755ac8ce8892c28011008703c41c20da06c03541920c005882a413009004380e0022008,41,0x187e315a384cabb966d1772156c7aa12330d1c6080345864f00903f309b3062f271a55bc9b18fe128a425c82f9934d0e662da0c6298d031a60068b7b98e01c885840c6b18d531a46338c6415f6⟩,
⟨1371,0x6eab3a224b07083241800b1048021c0ae011,50,0x654008c1ae65acc0118f2017ce2198156807702bc20582ad89721aec35f876318d51db805f4b2f18e01afe6348c6718c800b216c407982de06945ca0b91970f2e445d30b8c17252ecc5c9836d801a03561cccc62801816d06340c698d80⟩,
⟨314,0x37559d112583841800b1048021c0ae011,79,0x3870c3f0dd4315a0ed0abb83ce1e900cd0573858c1ea858b434f868e19502768345864f0dba04e802400c026cc18bc9c6956f26c651480d285ce184c156c30917662e305dd8ba6170f2e6c5c98b9297232e445ca016f06db12e435a41a505f323564d346bf0ef21aec1cccc62801800343b700be965e31c035fc02c8eb231ac6348c6718c81d8c16c40d58b6831a0634c6c00e44⟩,
⟨314,0x1baace8892c1c20c0058824010e057,72,0xd5c37641d98ae70a300f7c2c407b40bea221c0490094195035cc0118f541e402f9c613191305840a7020b81a52fca5d98ba617292e6c5c98b9297232e440ab4187815e00e02b5040b0430086a04e872209721aec35a41a518c20be635f876318d50e66631400c0edc02fa5978c700d7f31a46338c6400590b622da0c6818d31b0003cc0d5801a⟩,
⟨1047,0x3755ac8ce8892c28011e08804381e20da06c03541920c005882a41200870308080032011,44,0x19da3f2821e185113a862808c4954c1ea859c4a32868e1f983c80345864f009c0120491062f271a55bc7f0945212e463142f991ab269a0068b7b98e00b622da016f034a31a0634cb0818d631aa6348c6718c8⟩,
⟨1047,0x37559d112583241800b1048021c0ae011,69,0x10cc0f4e6138b22008b219a33b401195be093a34a473a8be7195002e8095829c00ee4338156815e02a0205820b96101aec635476e017d2cbc63806bf8eb231ac3b182dc0d7e2e4609d416f034a027435a402c80f331a46338c6417362e1e5c88b8c17250c245d98b9306db003425c839998c5003017cc2d881ab16d06340c698d80⟩,
⟨1047,0x1baace8892c1800b1048021c0ae011,38,0x5a88870bea022c024025508f0125461304170c245d98b8c17292e1e5c98b92972205bc1b6c4b90d69069417ccc640733318a006000d05b10b7004e85b418d031a636000d58d7e⟩,
⟨314,0xdd567444960c0058824010e057,64,0x314050a8b4216d62db23d345d08f5421a4644c3e28c262d845d9814e011d1ce05c98b9402752dc0211c156830f02bc01c00a80816086010d420b85d80b7004e807985b103563ac86d50edc31ac63804b90d69069463086bf0ec631aa3bc8c6918ce319035d83998b68318a6340c698d80003001640be801a⟩,
⟨427,0x33a224b08003e41e00e106483001620a9048021c0ae038,48,0x31432a044a19210d9261441750ae7314062747a498382aa45530b3885bd039251944b911ab269a35f83998b68318a006000d176831ce04e87f0965e1afe016474f8ef12dee3b786bb18d531a46338c640ec631a0634c6c0017d⟩,
⟨1047,0x3591a9b08804001fe0e807083701b00c9044021c0c00300100044018008,9,0x187d1c386144b218fca19da34a412a0255⟩,
⟨1047,0x1bd7d646a6c2000ff07a03a01c20dc06c0354192098044021c0c00300100060022008,14,0x84b15f0195000e004600950126105cc6118c531a0634c00d171b⟩,
⟨1144,0x37afb4ed20674435010007f83f41d00e106c03541920a9043818009a04101800b404800c,17,0x140b223e397cc9008ac1da21f4c1b988a711406354c6918ce319021f87f0966d⟩,
⟨1371,0x2000ff07e83c81d00e106c03541920b105682a410e060,5,0x1920322a52a07f0966d⟩,
⟨1144,0x1bd7da769033a210007f83f41d00e106c03541920a9043818009a04101800b404800c,15,0x4fe8a0595c21cbe60a0456047831aa6348c6718c82ce43b441b988a7⟩,
⟨1047,0xce8892c1c20c906002c4152090043815c070018,65,0xc9c309e4258adf19212be032a023c0ed106e6229c44e855b00ce01b820b8f4e2cda59c85d986dc1d3c06ac74f8ea41de25978b7b8ede1fc251486bb0d7f1afc3b18c6a98d2319c632002c817d003410c02bc98c231942acc2bb053d269a17cc7220f540a8e1cccc62976831ce04e85b4097200306340c698d80⟩,
⟨1144,0xdd5e7fb3a210007083681a80c906001c00cc05701d00e00600290138080022005,32,0x2cb03d14c4e98ab15ce5818a9d06c92a5054543da07a7113a221c0618e701c9c032c76f165e1aec35fc76318d2319c63205b418d031a63600bb418e7⟩,
⟨1371,0xdebe7442000f207803681b00c005882a0120070033015c09003a01c009c022005,22,0x3d380c32a5c303cc19086d10e048ec6bb0ec631a46338c640e99018e2058ba7897216d06340c698d80⟩,
⟨2119,0xdebe7441f20d806a834019209804381c00d205701d00e00600290100060022008,29,0x8c1950093884b03df0070221c5f380c3181e59c47940d763184631476318d031a63600c6718c82e3631c414e02a902bc0068ba78e99⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1144,0xce8892c1c20c906002c412008702b8130070018,69,0xc3113a303ca540492192c59c88f4909624664d747098e1c30fa6168c101851309e614cadf19212c5a32a06bb0ec61c883a64063804e0ab659c023c18ca156615d8154829c02bc5d3c7aa05472ed031c4218053d269a17cc0be80591afc5c6cc73813a12e401c040b04170af26308c6718c80e662da0c6298d031a6006000d0d80⟩,
⟨1047,0x67444960e10648300162090043815c070018,45,0xf4e1c362c2865a8f490d920dcc0c508a7110e33c01ef8254049c02f0046047831f40a700af0070102c105c2a389720e662da000d171b2e9e5da0c73813a0a7a4d342f984300af26308c6298d031a6360000c0e44⟩,
⟨1047,0x33a224b07083241800b1048021c0ae018,45,0x15602bee5ad8c518fcb2aa4609c7de8eda2a6a54e0c9416712cbc5bdc76c0ede1fc25148c8a09d413b4205854b09e3108a2a8c20b8d761afe4d346bf0ec631a46338c640b6800b205f42bb0018318a6340c698d80⟩,
⟨1144,0x6eaf5360f007403801b40d806483001620a904c024010e081038015c082018,38,0x2a31398029264b0654192d246a6144c1017f130586050c5098a031445518a328ed81e923d385cf8ba017423d506bb18c2318a6340c698d8000345cd4c73965e1afe388076f18d2⟩,
⟨1144,0x33a224b06483001620a9048021c0ae018,63,0x3b449fd0373011660a04438fbd281657084688eda1e9c54d4a9c19282ce23b604ea0a9615461e4054a06da0d86151c23c0e9f1de25978b7b8ede1fc251484b90d761afe35f876318d531a46338c64073316d001640be801a2ed0639c09d05760a7a4d342f984300af26308c6298d031a6360000c0417⟩,
⟨56,0x6eaf3a224b07003681b00d4060026010207002b80c005202000c0044010005,48,0x1e3052c4b8093962a2a3d2465400380f4e22745d010ce17ce030c6d18e4e0194032c76f16612cbc35d86b48d7f31843b18c6918ce3190632855985760a7a4d342f998c5018e0a70154815e108a2da0c6818d31b005d3cc738f54⟩,
⟨56,0x19d112583241800b1048021c0ae018,60,0x10503ac8b39162e2b7c3bb87a48f4e19502e7c5d00ba1219c38800658847009c156cb3800381ea80aa414e00c702bc211403818fb102c11e020b8c7112e435d86bf0ec631a46338c64073316d001640be801a2e365d3cc73813a0aec14f49a685f3086015e4c6118c531a0634c6c00018⟩,
⟨1047,0x6b235361e008804001fe0e106e03600c00300100044018008,6,0xb218e1c19da34a412a0255⟩,
⟨1144,0x1babd6467443c00e106e036018009b04c02040fa06001c00c004001b00c0044010005,21,0x694110e14e8045808a082e3d383648bb515ce6338c640b682e365da0c73853d318a6340c698f54⟩,
⟨1144,0xdd5e7444960f907083701aa0c005882a4130070030015c07002000c0044010005,41,0xf4e1614105c364808b114e2274a528f4908f061f8c5518a1313c553076c967128ca35d86bf18d2319c6320b8d98ca156614f49a685f328a415d8c628f540a8e5da0c738b6812e46340c698d80⟩,
⟨254,0x6f5f69d9d112583c81e00c004c02400f205702480c0030005,23,0x276807f80fe00ca31046360ec631aa6348c6718c80e662da0bbc82e0069410c02bc98c2318a6340c698d80⟩,
⟨255,0x6eaf4dd9d1133092c2020f9070830013004901e00c004802000c0050022005,27,0x125c6e3825506b80dcc045853a110e1a9c4688f4e1e921b68b5b96b61ea82da0b8d97352ed0639c29e934d0be66314170034a⟩,
⟨1170,0x88443a1b607c83841b00d506682f81700b7053022410e036,7,0x4aa095d9534138a269cb388fdc⟩,
⟨254,0x33a224b07083001620a9048021c0ae018,85,0x163a19565914aca14271e9c54d076d0bb52b943d2464b94a523e652a036d1361162a12487f118aa30b46150c93189e313a60e0aa61552039203fc85489d413b4278c3c80a9409c811e076c967128ca3b6007f162d1d485978b7b8ede28a435d86bf8d7e1d8c634802c817d2ed015d8170034a013c10c000d0ca80dba309801c11ab269a5c6cc73813a0af263083998b68318a6340c69801812e46338c640d80⟩,
⟨255,0x4980cc04101f809c03e006,3,0x7dc34f87b4⟩,
⟨254,0x19d112583841800b1048021c0ae018,72,0x313e5530c55951529623d243d3889d15ce229c36480ff0a740120b8817442c5a21484288e992ce23d50b2f02a90538031c0af0845020863ec081881601fc35d86bf8d7e1d8c634802c801e00345d3cbb418ca156615d829e85f305c00d282180ca80dba309801c11ab269a5c6cc73813a0af263083998b68318a6340c69801812e46338c640d80⟩,
⟨56,0xce8892c1800b1048021c0ae018,29,0x145202063b7871000fe013c309801c04300aec15e44b918c21d8c6348c6718c80e662da0c6298d031a6360000c017d00345c6cc73813a⟩,
⟨158,0xce8892c1c20c0058824010e057,67,0x61f4c288e1c1bcc4f0c70c068b1e9c2768085966d176604682ea86dc1d3c06ac7220d7e0dde46ac9a683081ea8644cbb409721b5435a4b2f0d7f00b23a7c77896f71dbc5148ab784300db635d861302e204e616c440b030f01e600681a500380e662da0c6280182e50639c09d18d531a46338c640ec631a0634c6c0017d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨56,0x67444960c0058824010e057,57,0x19282ce454e0a2c8ed81e923d384ea0b9f17402e8408c85b8013c3a7c778965e2dee3b78a290c26322655bc40b02e208600c3c13986db01e616c401c17682e50639c09d001a12e435d86bf834a269a35f876318d531a46338c64073316d06314c6818d31b00006002c817d⟩,
⟨158,0x67444960c005882400ae005,62,0xaf49684227421f074c8e75184c01dc0cb0f56059820587aa0d2928a43ac8c8982621db86358bb317182e98639cb9317252e501b6c4b90d7e1d8c6354c6918ce31901ccc0be85b116d0614cc510f5f2fcc3d6856a156f317c0b782178f6023564d34c6018c2318a0d282b5003800306340c698d80⟩,
⟨254,0xdd56b233a39770fc07201e20e106c035419209b04400e8060029010006c022008,28,0x2e965c5c161025f1e401268b030ced2bd2576472f96c219505708adf1137227457d8b0818d51d646358c6918ce31903b18c6818d3⟩,
⟨259,0x6df33a224b07882c413008602b8124082008,23,0x5c98ba68c45059816f8c6a98d2319c63202d8856a1d643b18a29156f317c3d808d5934d318a6340c698d80⟩,
⟨25,0x6eab3a224b06002c4120057,60,0x2b7c32a089b849b1a520988b8c1725003238802ec00fe2c2030980818f56102c5148b2f0daa1db86358c7009721ad235fc2f98d7e31aa6348c6718c80e662da002c817d30a662887af97e61eb42b50ab798be05bc10bc7b011ab269a6300c6118c5069415a801c001831a0634c6c0009e⟩,
⟨25,0x33a224b06002c4120057,83,0x325cb1a93932b7c5b107570e9e2cba54d8a9c16f4195027203e28398075a3db04ea0210049c3d3835a869f07b42c2858a864d0bf21b2461304da09ca16f82e48bfc322609cc14702622ed05ca0b8d98e7003208b0000009e05bc2b5021798be2ffe60d0c2f18580b623d807ad8f5f0ad400e00be80590e662da04b90d7f06946300c6118c50be646ac9a68ec631a0634c6c018d531a46338c640018⟩,
⟨56,0x24b08801c409a0300148080022005,2,0x5e049c⟩,
⟨89,0x1baad4d892c1c20da06483041620a004381c40d005701c00a4040011,35,0x21e495e18aa2542610cb39187b30f861e8c3f991f1c263c80b1695be2be035cc65400382e325d3406309721b0035f8c6a8ef21aec5978c700d7f1c8857e400d18d2⟩,
⟨89,0x37559d112583841920b1048015c040018,69,0x91603f4331014e8f482f7c5d2cba188792e325c5cb8a844f315400e024e189e313a610c654154c2a8635ccb0a16711e4020f44230aa300b257e42ba89721afc3bc86bb053d269a17cc2180579003c01c0c61015e003415a8b2f18e01afe15e043c0edc29d6635475918d631a46338c640ec6103415d800c18c500326340c698d80⟩,
⟨158,0xd37674449611004c01840a00300100060022008,12,0x16a221c29d008b0114095429e934d0be6631400d056a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x82010001f803e007a00f001d803a007200dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d18fc002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfc01f403e007b00f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc63ac032806400c60188030806000be017802e805c00b60168c7b005800ae015802a805400a663d0c79805200a20140027804e009a0130025804a009201200238046008a01100218042 else 0x17802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029c05300a50148028c36d992501440284050009f013a0270060809b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c0214042008301040204040007f)) else (if page<4 then 0x1f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006795f9019c033406600cb019403240641927018e031806280c4018635d406000c2017e02f801c00bd else (if page<5 then 0x27c04f409e013b027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c083192a020a0408080810001fa03f007d80fa else 0x321e05e40bc0177323063fc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815002b0055c0ab015502a8054c0a90151029e640c0a7036c029a63e40a6014b029405240a40147028c05140a20143028405040a0013f))) else (if page<9 then (if page<7 then 0x36c06d40da01b3036406c40d801af035c06b40d601a4035406a40d401a7034c06940d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a1c28c7b818c031606280c48188030e06180c28184030606080c0818002fe05f80be017b02f46478c8b1917 else (if page<8 then 0x3ea07d00f981f201fe07c40f801ef03dc07b40f601eb03d464340f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e381c6038a07100e181c2038207000df81be31ea06f40de01bb037406e40dc01b7 else 0x46a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f6)) else (if page<10 then 0x4e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be027812f025d04b8096c12d025904b0095c12b041704aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236 else (if page<11 then 0x5640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150190a053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a8274 else 0x5e60bc817882f005de0bb817682ec05d60ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416582ca05920b2016382c6058a0b10161990505840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b3)))) else (if page<18 then (if page<15 then (if page<13 then 0x6660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f4 else (if page<14 then 0x6e60dc81b8837006de0db81b6836b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa191106a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a8334 else 0x7640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc64ac1be837c06f60de81bc837806ee0dd81ba8374)) else (if page<16 then 0x7e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b3 else (if page<17 then 0x86610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082c105420a041308241044208040f081c1034206040b081410242040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f3 else 0x8e411c4238046f08dc11b4236046b08d411a4234046732181198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434))) else (if page<21 then (if page<19 then 0x96812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c2488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847708ec11d423a0473 else (if page<20 then 0x9e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5 else 0xa6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f5)) else (if page<23 then (if page<22 then 0xae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab815682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9601642a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b0535 else 0xb6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c04802ca85940b2616482c886390b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb0575) else (if page<24 then 0xbe617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de05bb0b7416e42dc05b70b6c16d42da05b3 else 0xc6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c310c30a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f4))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c06370c6c18d431a0633 else (if page<27 then 0xd661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a8674 else 0xde21bc037786ee0dd81bac37506e90dd01b9c37306e50dc81b8c37119040dc21b8036f86dd0db8640436d06d90db01b5cc9206d60daa1b5036986d20da21b400e406cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b731f41ad835a86b4)) else (if page<29 then 0xe5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e16640838487080e0e1c1838287040e061c0838087000dfe1bf837e86fb0df41be437c190032441bb437b86f60dea1bd037986f2 else (if page<30 then 0xedc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c18fe0e6e1cd839a87340e661cc83988730 else 0xf5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f))) else (if page<34 then (if page<32 then 0xfdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af else (if page<33 then 0x105e20b8416882c105620a84148827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b101420244040807100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef else 0x10de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b62168c8e885910b0215c42b085510a8214c429085110a0213c427084d1098212c4250849109021184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830)) else (if page<35 then 0x116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f087d10f821ec43d087810ee21d843a887410e621c84388870 else (if page<36 then 0x11e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2 else 0x125e24b8496892c125624a84948928124e249849298f01248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241cc7409051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47918ed)))) else (if page<43 then (if page<40 then (if page<38 then 0x12de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930 else (if page<39 then 0x135a26b04d589aa135226a04d389a6134a26901751926134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b88970 else 0x13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e2738c9189cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137064a04db89b6136a26d04d989b2136226c04d789ae)) else (if page<41 then 0x145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec else (if page<42 then 0x14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c else 0x15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d4c8f8a7414e629c85388a7014de29b85368a6c))) else (if page<46 then (if page<44 then 0x15d62ba85748ae815ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac else (if page<45 then 0x16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec else 0x16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c)) else (if page<48 then (if page<47 then 0x17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b8087f16de2db85b68b6c else 0x17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab) else (if page<49 then 0x185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb else 0x18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c44188431046200c3f187a30f061d8c3a187230e061b8c36186a30d06198c3231d830c46180c2f185c30b46160c2b)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d else (if page<52 then 0x19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad else 0x1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced)) else (if page<54 then 0x1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d else (if page<55 then 0x1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af8006400c0d7b1af435e46bc0d771aec35d06b90d711ae035bc6b70d6d else 0x322437a86f48de83234379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad))) else (if page<59 then (if page<57 then 0x1c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0063e06ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b0c900deb else (if page<58 then 0x1cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e29 else 0x1d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e69)) else (if page<60 then 0x1dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab8c8a0ead1d583aac7550ea9 else (if page<61 then 0x1e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f1731d23c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee8 else 0x1ed03d9c7b30f651ec83d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f27)))) else (if page<68 then (if page<65 then (if page<63 then 0x1f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f0464647c08f801efe3df87be99091ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f69 else (if page<64 then 0xb7a3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d799071f5c3eb47d60fab1f543ea47d40fa7 else 0x203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c4014802100332382a4437e0c3e2c2a400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce64407f30fe5)) else (if page<66 then 0x20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090646c8239046208a4110821904220824100483103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f else (if page<67 then 0x2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d else 0x21b4436486c10d721ac64846b990d521a8434c86910d121a0433c86690cc2196432886490c8218e05a486310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d))) else (if page<71 then (if page<69 then 0x2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db else (if page<70 then 0x22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b else 0x233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e0dbc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b)) else (if page<73 then (if page<72 then 0x23b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e5190b239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a else 0x2430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d9) else (if page<74 then 0x24aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a641891e123b247448e491c1237246c642091a9234246648c8c7e9231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d1219 else 0x25284a4c9491291252063c8947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b9256))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then 0x25a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e63b894f129d25384a6c94d129925304a5c94b1295 else (if page<77 then 0x26244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498018ef25fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d4 else 0x26a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a3d8c992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a1313)) else (if page<79 then 0x27224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a99352 else (if page<80 then 0x27a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c99392 else 0x2820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d510f24f509e993d2))) else (if page<84 then (if page<82 then 0x28a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca091411 else (if page<83 then 0x291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b81c928ec51d4a3a147331e26438a39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca291451 else 0x299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e)) else (if page<86 then (if page<85 then 0x2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce else 0x2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e) else (if page<87 then 0x2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e else 0x2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e)))) else (if page<94 then (if page<91 then (if page<89 then 0x2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce else (if page<90 then 0x2c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a16132c245844b08160f else 0x2d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b289650)) else (if page<92 then 0x2d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b489690 else (if page<93 then 0x2e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d0 else 0x2e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b889710))) else (if page<97 then (if page<95 then 0x2f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba89750 else (if page<96 then 0x2f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc89790 else 0x301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d0)) else (if page<99 then (if page<98 then 0x309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810 else 0x311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850) else (if page<100 then 0x319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890 else 0x31ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 24, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6424) : wantedMask i=outRhs i := by
  by_cases hh50 : i<3200
  · by_cases hh25 : i<1600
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
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
    · by_cases hh37 : i<2368
      · by_cases hh31 : i<1984
        · by_cases hh28 : i<1792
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
          · by_cases hh29 : i<1856
            · have h := outPg1792 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · by_cases hh30 : i<1920
              · have h := outPg1856 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := outPg1920 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
        · by_cases hh34 : i<2176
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
      · by_cases hh43 : i<2752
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
        · by_cases hh46 : i<2944
          · by_cases hh44 : i<2816
            · have h := outPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · by_cases hh45 : i<2880
              · have h := outPg2816 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := outPg2880 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
          · by_cases hh48 : i<3072
            · by_cases hh47 : i<3008
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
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
  · by_cases hh75 : i<4800
    · by_cases hh62 : i<3968
      · by_cases hh56 : i<3584
        · by_cases hh53 : i<3392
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
          · by_cases hh54 : i<3456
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
        · by_cases hh59 : i<3776
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
      · by_cases hh68 : i<4352
        · by_cases hh65 : i<4160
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
        · by_cases hh71 : i<4544
          · by_cases hh69 : i<4416
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · by_cases hh70 : i<4480
              · have h := outPg4416 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg4480 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
          · by_cases hh73 : i<4672
            · by_cases hh72 : i<4608
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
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
    · by_cases hh88 : i<5632
      · by_cases hh81 : i<5184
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
        · by_cases hh84 : i<5376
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
          · by_cases hh86 : i<5504
            · by_cases hh85 : i<5440
              · have h := outPg5376 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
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
      · by_cases hh94 : i<6016
        · by_cases hh91 : i<5824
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
        · by_cases hh97 : i<6208
          · by_cases hh95 : i<6080
            · have h := outPg6016 ⟨i-6016,by omega⟩
              rw [show 6016+(i-6016)=i by omega] at h
              exact h
            · by_cases hh96 : i<6144
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases hh99 : i<6336
            · by_cases hh98 : i<6272
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases hh100 : i<6400
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6376, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank43916) j)) : ∀ i<6424, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
