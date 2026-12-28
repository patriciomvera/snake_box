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
    let pair : Nat × Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x30e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603018902d02d2fd501fc0309180f0c780b06378a042510030906025b33a10401a4040c030306090201ff030c0210010e050c2c0a0336ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be01860201018301012eef02cb1f0702030516021f395c0c0101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,542) else (if page<2 then (0x318a018008391f1816070202a101a916320107100313090230a102a30180372830060301b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070231bb019848031c09031d18070f031f08090f042d33d901cf020f050601bd01cf020d0210010e080301872f34bb0264071110080501cf140d030501b55a32a550018707100706018732ff01e0030732a701de020801a708020e0208060401e333ae2901861205062d33d901e003071b028301ce12040735b902100107074107022d33d901e0110707053c080236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f80811072106025b2d018830b51b2a042501f8020521031d01232309110e1915045b01b530d02a0402a41f02031407031e032509110e1306091f160201c0300f031e050230a102bb01801f10410603318a018040200404318a0180411f1805032d02a530e61f200801990704019c2f8502bb018004062eea1b02bb166a402010080302bc33a2090f0702172809061a190e190c04181102070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c03050700,606) else (0x2bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b060301c11621030401c11f1803042f8502b308019f100a271007090301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510040301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010102e9019d329b45090324070a071f05050d00,547))) else (if page<4 then (0x1db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070335b207120305018732ff01d709040632ce018901860210010e070301e0100b030401e001100a0405032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f050432cf018870070f0210010e08300b022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040434b37721010e050432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040301e333c620205009112e080331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af123704042d33f901b730040501c02711030401c03002052c5b34c7071107072208090401c1300707040336f22d08030418060201892d35b009110e082108032ed41b02bb552b47060536ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb019f24030602bb01af141d07090f0c050900,581) else (if page<5 then (0x3001cf12120c30060201e0130c032d05022008781f04033384502047091728070201f92f8503ea0921050301c0010e12040301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f050336d7071110012e06033001a7190107072007032d33fb01b73018050302d232e01a030531d02020480f12011d080433ac097603020211070301c0011f010e050301c137020433cf781602100127070436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf04052f8602b23938300e12010e080a04019c2f8501fb10220e0180171908010f07210e0301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a120503048731f0602801161110080302ff30f9310197380504018e322f03042d02d032e019011d11070432f004b7020504a80f07090403048731f02018371009012f080a0301e32d01f72f850494120507080201c0011622040301c0011f18040401c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a02601f0306010a0c071a05020b0236ff20180303011407012f9002f8041f14240f1a0802019d2f8602bb78082f18070402fd2f8603b3081f1009010e1918130c0101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d03011701020711050a00,631) else (0x1892d35a107081a0a1d080302a301af30030401da071f030403050202021b060401e330fc02cd020478180e11090401b330eb0f0187019a040a110702031b1a05072311090e130401d603050210080719080332c7605e29040432fd28580827050432b81f0f0a080116070433f8300801a7040501c01f020535b9130e0811050302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f070103d92f8602d318381041160803319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a022eef02b33d43412e0603318a018040200f05030189018730d01b02af081f020f0821070939270f04328a0e1808060c1711080403d95b31d8020c2f0a0e0f0a0a045c02fd31d9780f0910170a090503da2eeb1b02d3041c030c09041b08290f0a1f010707091b1501318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050201b730a102a30180371a3e070231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f3014050700,635)))) else (if page<9 then (if page<7 then (0x33af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f050303da2f86039a1820081a07045d2c02d131e118031d18070f1119090e083c1001432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e070202bc019d31a901803e21080735090132a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf0180103137060201b5019d2f8602d3505f06033192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f08071907023193602067040333c6280f0622050403d92f8602cb0820033c281a0e08110c0202e9019d329118070819460a090231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022eef02b35d2308392e070232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e776060417060401ef010801bd2001b608120807120e0902018901b330fa02c009030c351407081a0c0401b435a3070a05021127080303da2f8602ca211f50110907200724050d00,682) else (if page<8 then (0x1c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd410118040201c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306010291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b0107051c060233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f07022d03ab30ae5710106910080432d3481f0504201807050a220808010e0f0201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c040905030808020201862d30fa02c00903414b08031c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f050700,595) else (0x5b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c030080704023003060621060600,389))) else (if page<10 then (0x1c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a0a02019d2f8602bb78371120100807090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a052d31bb01d010011e050478300a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e0103060220070400,552) else (if page<11 then (0x1af12020501c0013003042d33a95001af111001200e090333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a0803045c01e1318c01e107180938070f191a27010605100201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c1421060234ae021c20100102090315130554050a0a17201202318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f11020734ce0f021001200e10080201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c0201807050c080700,596) else (0x838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f03042f02fd2f8602a330087e083a090301af1435030330df039b2908110503019d31a9724e2e0a060330fe03d20f32040430a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a261804035b01b532f608305632070401b1102f030435ad7e12070920060f051c080b00,478))))) else (if page<18 then (if page<15 then (if page<13 then (0x32119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a102b2019d0c06290a0e080330a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d090800,485) else (if page<14 then (0x36eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc030306040235ad3c40330c11100304050a02048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f29040f240a0600,458) else (0x32ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d31e43c40301d070202e9019d2fb0042501fb04050c01210c11030f03230903150f0716170203d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0c41030436da113c030403982b020536e60c24110309180c0800,448))) else (if page<16 then (0x31e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e0109080e0700,411) else (if page<17 then (0x32af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908090232f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408100800,539) else (0x40010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e03043291018006090805022f02fd2f8602a3300801992707090202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191100400,489)))) else (if page<21 then (if page<19 then (0x601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906022f8502eb204718090f081109024330b70180403f0a071f080140010310021e03011b01db767a0f05043b1c110a00,453) else (if page<20 then (0x1be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e33903140907140700,446) else (0x80102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c1007012d33a901ff030e101a0707090436f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc1d0309120109160800,453))) else (if page<23 then (if page<22 then (0x2eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101b402d22f86038a1019081f100a3f0b0101e0180703023c060101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b28060102f0435d230401019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a08030a760a1e180a1f1603060107180d0130a303a317086110060103d92f8602ea1818213937080230a3028b01a81f083021070230a3028b01a8180f30060430a3028b01a827102009180802019d2f86028b01a8183f090810080a013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf290711116007012040170300,568) else (0x400102082002012f8602b2018040010e11070202e9019e329f0910301018081f0a0134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105022d01e232c906774047010b0d0a2e0c025001a807120f0f06032eeb1b038a10191f0f0210010e200c0201872d31bc03a64838060301b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb4f0303202002022018080301338c02eb26090822161a16090301c0010e08210502348859104e21200602338c03f301160404318a018d330f080a17070202be2e32cb437a160602392040041b03060116110a032f8503cb1f0a160a07100709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea2020090180180700,524)) else (if page<24 then (0x4b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f28050132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524120190500,424) else (0x3af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c1828600602019d2fa101f047021708030c090609181a5f0f020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b0800,410)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x32fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c030638070234885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b00,482) else (if page<27 then (0x5b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c04401d0a00,505) else (0x318a6f200305318a018708022f200602318a01800806331f060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a110901019d5a2eac028b018018280703019d319158101817101207500a0203f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c4738040301e430e11b1b02b8060117020f09380106211f1111020180403f030401c7041c18030e06020180470830050c0602019d2f86028b651b404807032f863b02d02818291f070335aa01072d34e93f081801a0060435aa0808317f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f07020960121c12012e070230851c02d85b5718060201c10e3005050e09070130a1039a191829160910080901019d2eea02a7018001860a0702070901308501f601f1182711070504200a000180010132c51c02cc01934c1f0600,616))) else (if page<29 then (0x4040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f03032020200301019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018001034008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132bb67070a080602030c1118071207031c0a3712010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa01092d34c95f08191f600901070a020180601f0309053007010180601f03060b06020180601f060b01022d08012d32c31b01eb5f0808117f09010e0c0201b543319742021c1f1108032d33e9601f030e0729080132ac0180470830050201e430fc1a02b108041a02030c09040209090807090915121f16022d01b602a32f8603b31f081a080303b3180304080702111609022d32de01eb203f080811205f09010e08210f010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a200900,535) else (if page<30 then (0x1f83197053d027b060101f82fdd01ba261c02017a080135c8487703012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef0390230303019d2f8602da4019050332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084620210600,418) else (0x1ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180210200,403)))) else (if page<34 then (if page<32 then (0x329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c02270600,416) else (if page<33 then (0x2fa2130030334ab010433de4f07090402300808030130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030332ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d2043280400,464) else (0x377020401b633a54f0f040333cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09060140060110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f02070731070134af020c640707020612090235a3070708040e2f070135aa2020481111060232cf01800870070906090a090235a3070f12012e06012d35b8020310010308010301e334dd02043485010433d70186020403970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f370908290600,455))) else (if page<35 then (0x32c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c08000180010102be32f408285f050235b2721d030235d301035b34b3771004022d35b0020331d90187020334dd018202030808020233a75e020334d0010433f601045d34b1020533d7770f0140290600,405) else (if page<36 then (0x31c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e2d0200,461) else (0x33c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040102bd019d2fa1137501a7080711090315080f210157110101f00f030204380601019c31900180470403019d2f86028b0180054218070201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232c51b02d2180702031407031e28091f0e02019c2f8502db57092f18070204872f8502eb2030171809010e0a0231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf040530e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0102bd019d31d5047808070918160a300c00,615))))) else (if page<43 then (if page<40 then (if page<38 then (0x31d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac3505051748171008012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a902043293670709310500,432) else (if page<39 then (0x1b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d2fb4670e01af11370706670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f310900,542) else (0x35aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c05030302020a0e020f110106080e0c0301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a210f51360800,516))) else (if page<41 then (0x5b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e013604370900,555) else (if page<42 then (0x1f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f050233d401f8071110010e11080101ff03020c0720060201fb041111040334b377020631ef181808180a0e0f120116090c015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200821370800,508) else (0x1b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490406019d309101c03f09010710055b0a0231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080135aa20204811050301f807050c040335802d0183030501fb04080911050234a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f11380800,492)))) else (if page<46 then (if page<44 then (0x20e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f060813203a0700,498) else (if page<45 then (0x1b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c02019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c102006017132b417030633a50710380f0112170801039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301383d0200,550) else (0x338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09081f0702019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c0261907030707030609030826120604051848400900,551))) else (if page<48 then (if page<47 then (0x5b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060202ea0d04381f0e13070334b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0203d930d90180080199050302d32f8502da110c140f5009010e0b0201f708061b0708060133ef070f02101106410800048a400200,563) else (0x34b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a360703018a34a108170702030d0e02180502090906101102020e0202040c0202080830410400,368)) else (if page<49 then (0x32f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906010f070161081906023393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24450900,420) else (0x31e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020335aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e767190601100601019e2f8502da11200f211718090f0b0101f80712060a05022001030802020202d32f8502da40211721010e09013680361c0d040120010308040c0301028f30e11b02db6f0503072109021b02cc02018c04031b02d10189030332c51b02ca20205006031b03cc020c200502081802021b02d1019903031b03cc021c0403101002022d30eb0196019a0e1107021e1a052a110f0e021001030808080301200103100206030120010310040202020204490400,399))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b040001800101019d31d9503f04025b01b333c6221d050235d301032d35a81020490500,513) else (if page<52 then (0x1e0100e01050478070101e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400,434) else (0x39301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd01804e0400,332))) else (if page<54 then (0x1fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411100502019c2f85038b2827100901570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b01040397180402540500,374) else (if page<55 then (0x2025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070034f201010180010102f2285a03015b30fc02f10110310602180731104105012f86038b0f2104022f86039a180939050107010441010310311f03022eef02b33d43081722070106022003011c010133d70f0701610819070135aa2020480e140601411f0f130401080103021010030118074137040235ad7e06010b0d0a570800,405) else (0x1a02b10612070302040f20100b035b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0a090202ea09030c0810140409090a021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04025b0400,433)))) else (if page<59 then (if page<57 then (0x28e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f070209021308040196019a0e1107020b040f1a050b0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010703090804291807021f0302043807030e28090101021104070504030c1010220c021f0908010e0a181827600a00,582) else (if page<58 then (0x601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d150a610700,331) else (0x2f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070001800101019d31d930203f050132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030335aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408650400,393))) else (if page<60 then (0x35ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d70180030132eb0e12204908060133d70a0272040233ce09074037050233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df0180066a0500,376) else (if page<61 then (0x2020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c40080134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e0317710c00,445) else (0x1c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218040235aa060a1066050135aa060238460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908790400,469))))) else (if page<68 then (if page<65 then (if page<63 then (0x19f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a02030b0402c11602200709080502090a030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e819100f0b01860600,529) else (if page<64 then (0x5b33c70304090f0702020d090f0819060f0222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f113008025b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf1802201807110101870900,500) else (0x1bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030e0a07050a0a0709050a0a02510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090101e333c905090f0702020904090f210d0202d2070a080602030507090f090f0d0301e333c70708110602030c090f0b0501d00702030c050702c90707020305070f09160209090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0202c9100f11080710070333c907210f1101170704319602bf1802020d110f09070f0b027901e702080e18060307090f1907090f070301870a00,567))) else (if page<66 then (0x2b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06032b4001b8061709030503040b06011e0e030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040501913f0a03060406070709050307121f0703060f070201c31a0a180e0a01870700,502) else (if page<67 then (0xc12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a07070507041201870800,460) else (0x5b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020101e00709030501e333c707180702030804420a0110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060305070a07070202010804200b0201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c30070401c0032d03042d32fb01df0305338701d002052e2d32f901c01f050501c31c1108040331c401b60a1f120504070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c1801870600,496)))) else (if page<71 then (if page<69 then (0x182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f060301880600,576) else (if page<70 then (0x20200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703061801880b00,435) else (0x2701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050302b1071110080729070301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f11011e050301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a00080840030108023e03011001030804020202023c01890400,501))) else (if page<73 then (if page<72 then (0x100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e02023330018a0800,447) else (0x1c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200202018d0400,388)) else (if page<74 then (0x1b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b050810070a0202c10f0702180f160209090101c0201f09040201c03f020501e01f0302040806011c0407110303010306090110018c03090319030c0d0b1103090d0202e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02018f0400,428) else (0x2501fc030903190309042b0a0201bb14200d0309060102a103090319030d270402070b0101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c120a01910900,402)))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then (0x6110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a818040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1001940700,428) else (if page<77 then (0x1c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c019071906050202d7021e11090502070101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e3001960b00,389) else (0x1c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010333ef010401b53393020402af1801100402020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090110010232812001c007110719070301a701c1061107091711071001990b00,405))) else (if page<79 then (0x3031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c0202019b0400,432) else (if page<80 then (0x2cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c019d0700,429) else (0xe010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806012e213c01c0031c0c140907110b014f3c01c0030319051b11090204111017030e06020703021c1703020c1001a00a00,398)))) else (if page<84 then (if page<82 then (0x19d329007030302e30205090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311201a50700,404) else (if page<83 then (0x19d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b060102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac37090801a90500,429) else (0x2083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20c0201ac0400,396))) else (if page<86 then (if page<85 then (0x1fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa020b0109050301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c01b009000e0240030110083801af0400,435) else (0x2501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b00711030502b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202a5071f04020b110701328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f80711102001b60600,519)) else (if page<87 then (0x1fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101f8010611102001b80800,481) else (0x181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf0400,378))))) else (if page<94 then (if page<91 then (if page<89 then (0x32fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c0301081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c6080010010208010204200201200102080102041001c50300,310) else (if page<90 then (0x1b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34a8020301e333ce10030234aa010402b7070903025b01042d34b0082001c90500,342) else (0x804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c03011008020202060202040418030110101001d10400,328))) else (if page<92 then (0xe01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e01d90400,349) else (if page<93 then (0x1f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a802030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041001e50300,317) else (0x35ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9028f0200,276)))) else (if page<97 then (if page<95 then (0x1b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b10200,278) else (if page<96 then (0x18e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d10200,280) else (0x7f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d01010199010101950101019102fb0200,279))) else (if page<99 then (if page<98 then (0x5701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b0101018701010184039d0200,237) else (0x3d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c03c90200,216)) else (if page<100 then (0x2b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004103ef0200,251) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d34ef0200,112)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6424 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6424, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1366,0x1baace8892c1920b1048015c040018,84,0x2704497083d15da16d82770c6d15532b6a61ccc281868319c3d947b015602afc3ba47218e421ed8249449396452d4208103eb084d156e3ce415482cd01940354bf7177b2ee65d24ba3974504d4116c2550e370aac26086c88f0a1b0e2f7c2a4137b0bfe10f02c2001d00e263c80b100190aea5c9cb4719101b24160c4440ef42a3a64147651906320463f8c7c0ede105616046c698f51b1c6400c818d93⟩,
⟨6424,0xda76c8442a06802b81400920300100044010005,5,0x9604be0164ba497a7⟩,
⟨6425,0x3755ac712583f41f20ec07083601820b805b82600e206802b80a4030011,31,0x4f48b3593e01c5a3890aec1405315c633cc52987331ba636cc6c98de2bb45a7406a05801cb600642ba96a12d1c64406c9058331ea6400c818d93⟩,
⟨260,0xdd567444960b1048015c040018,60,0x208317071b99191ec03b947748925124e081055b8f39059a0cb80b680ca01aa5df4bf717773230116c2508c3b0aac22207650ef4320c64404c10d7c06ac364476f19051e146408c7f18f81b0e15209bd85ff08781610a8e801d00e220ac2c08d8e003215d46c698f231ea6400c818d93⟩,
⟨1366,0xce883841b40d8066832418208703881a40ae029,20,0x31a26208abf10fa2b125a84aee968e110e21e07580d871b243b78c8019031b266408c7f18f8⟩,
⟨6424,0x33a20f207083681b00d4064830416e05701800a4022005,16,0x2ac65774c66964301a05a20b470d871b243b78c8019031b266408c7f18f8⟩,
⟨6426,0x337424b07c83841b00d506783341920c105b826010e018,11,0x4f00c56057f1c543800b5095dd1cb61600b11165d⟩,
⟨6427,0x375610107d838418207b,5,0xf4c1ec23d98aef15df⟩,
⟨6428,0x6eaf3a224b07083601920c104c02400e205701800a4040018,52,0x158a2db095f187330884b949de18af0afe38a8700191b2cba6460b928c98193827b86800d03109a2adc25482cd0194116c2ab162217be160c2a4137b0bfe01c4bbf8cbb01825d2cc8b80190aea10f02c218f231fc63e072d858031ea6400c818d93⟩,
⟨6429,0xdebe9bb3a397607802400e204901d00c0052020,8,0x8b621842508ede320463f8c7c043c⟩,
⟨1389,0x37af9d112583801a80b104801c40ae018,16,0x1b6c15b4b48968e1af83648c8118fe31f036382c18d8d31ea6400c818d93⟩,
⟨6430,0x1bd7ce8e5d81e40e006d03601920c406082e812008703881800ae04c01d00c0052020,25,0xc982b1e27b868190f1109a12a469e00ca08b6590c06808781c6e361c76f19003206364cc8118fe31f010f000c977f⟩,
⟨1389,0xce8892c162090038815c040018,37,0x26a09546478af816a00ada647061d991d197603044c10d9131fc63e02c1854826f617fc21e05842a3a01c441585811b1c00642ba8d8d31e463d4c8019031b265d2cc8b8104⟩,
⟨6428,0x369dac8d4d892c22010007c83841b00d506482e014008701800a4040011,18,0xb008e2a21e234f005f8cbb21f462b8c4098d131a055f8b22990532040064b508e5b⟩,
⟨6429,0x1b4ed90852022006802b81400920300100044010005,3,0x25802c825f⟩,
⟨6428,0xce8892c1c20b1048015c040018,73,0x159228065588c6d18cf31a661cc64c18ab315862a8c578d031c54127c69e191d2cba27b865d82cd065c1bb04308c3b323857742c00e5b06ac47446c8854826f617fc21e05842e965ea4b50968e1b24160cac482d01d765c9c77b0ef50ada5474c82990231fc63e0038882b0b0200642ba8d8d31e463d4bbf991702083b78c8019031b26361c4c10d8e⟩,
⟨260,0x67444960b1048015c040018,58,0xaeb8f6131a20dac04598820aa203f487890b92be0591465d8d3c1876030013501051c6e6470b5082d01d765a38b938ef51dec15b4bbf97652e96645c08209821b0e36486c88ede320a6408c7f18f80b0610f02c2151d00e220ac2c08d8e003215d46c698f231ea6400c818d93⟩,
⟨261,0x19d112583841b00d4064830414009803881800ae0300148060022008,50,0x4900eff279a554c2bf8e2a139a42f825816292a765c94b9209ee0fac646042698ac30d00aa416680ca2ad83cbcbbf95dd2b12645c06780d010f06440b470d871b243b78c8118fe31f0160c2a4137b0bfe63d40b100190aea6400c818d93⟩,
⟨618,0x34dd9d10e006d825010006082e014009f04381a008003a01800a4022008,12,0x2a722db04ec07d627c041e842682a9059a03280b10019⟩,
⟨1389,0xce8892c3801b608003301820b805002600fa071034015c06002900f0060022008,36,0x11c83228492889507325fb01bd17b12f545decbbd177904d419c833b06970a8a35f05ef85860a904dec2ff98f502c4129c04680190aea6400c818cd7197663f8c7c0d93⟩,
⟨1389,0xdeb6eab3a224b07c83841920b104801c40ae018,55,0x47d09e293bc0afe1b042b68f6028064814c6d187330426110c3418ce319a55d4abf10f92b125910b508d921e14361c2c181050ed21e0008200711b22260806a08881d94641876f1905105616046c7043c0b0863c8c7a80190aea3634c8019031b266408c7f18f8⟩,
⟨6424,0x1bd6dd4ed3b6439ba12588242e011008003f41c20d806a830414009803c81c40d0060028013406002400c0044010005,24,0x25d050149669873315862bc71693f127c63d944910e710394300401e06970a8a096c04685ff26f61618b51169d⟩,
⟨6428,0x12584001fa0e106c035419a0c906082c4140060,16,0x25d050149c792cd30e65368c5618aa315e389871216222be04decb51169d⟩,
⟨1389,0x6f5b7559d112583841920b104801c40ae018,46,0xc8c04a719766470bf617492ef65df4bbd0a8901aa215879c856d1e14361c0b101050ed21e0008200711b22260806a08881d94641876f1905105616046c7043c0b0863c8c7a80190aea3634c8019031b266408c7f18f8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1389,0x37559d112583841920b104801c40ae018,54,0x34b825b04d40234253987330d032ecaba90f92c883ce455b80ce01945dfcba5856d01a8222076519061b243b78c82990231fc63e05ef85860b0615209bd85ff020a1da43c0010400e200642ba882b0b0210f02c218f231ea6400c818d931b1c36346c88982⟩,
⟨6424,0xce8892c1f20e106482c4120071034815c0a0018,63,0x32281ef8399112a335c06c06761ec21514a01825a04b6636804697ac30e66338c668cbb1cc255d4abf055610e421d07580d871af8364876f18fe31f0160c2a4137b0bfe5d2cbdb19170ada5a8408287690f00041003880190aea20ac2c0843c0b0863c8c7a99003206364c6c68d9113045624aee8d8e⟩,
⟨6430,0x1bd7d3767440e205002680f00740300138044010005,7,0x22ec06b089507d80968046974b⟩,
⟨6424,0x67444960f90708324162090038815c0a0018,54,0xab11592319e634c64c18ac315459a8715191a32385888b2e8cbb323c27b84268aa805520b34065191831fc63e02c1854826f617fc0b1177f322e15b4b5081050ed21e000820071003215d4415858108781610c7918f53200640c6c98d8d1b222608aee8d8e⟩,
⟨6424,0x33a224b07c83841920b104801c40ae018,37,0x2cd3234155865d8d00094e12a4c8c18fe31f0160c2a4137b0bfe04143b48780020801c400c85751056160421e058431e463d4c8019031b2636386c68d9113045dfcc8b856d⟩,
⟨6426,0x1babd3767442020f807083040f00710340140074030,3,0x2400aef0f6c⟩,
⟨6431,0x1babd6467444960f807083601aa0c906082e016e0b105001e00e2068030014007803a0138044010005,23,0x2db0aa988a530e63bfc06c18af12003d84715191c32345888b2e8cbb323c2608c80190331fc63e05ef9917⟩,
⟨261,0x19d112583841920b104801c40ae018,66,0x95f08ab3088036097298af1ec215fc715191c2cba3800c8d8cbb1a0012bc25804a7095234f0c8f89ee109a2adc55400ce05520b34065087d32305dfcc8b856d020a26086c38d911dbc6408c7f18f808781610a8e98fa158e15209bd85ff00e263c80b1082b0b02363800c85750f001da40820d8d31ea6400c818d93⟩,
⟨1389,0x34dd9d1cd184a02200c105f826012005001800bc05201b0088030010005,10,0x42689e802d84f801f6069704b4096cc7918f5⟩,
⟨261,0xce8892c1c20c905882400ae018,72,0x2c0238a88788d3c0ada2db044a88a5011a064865d8f6121f4500cc57188131b461ccc6898d0319c6334aba957e2bba5624b50964505a05dfcba58ebb322e5a38b938ef41dea3bd808289821b0e36486c88ede320a6408c7f18f817be16182c1854826f617fc21e05842a3a01c441585811b1c00642ba98f20f001da40820d8d31ea6400c818d93⟩,
⟨1389,0xda76c840d0057028013409202400a0044010005,5,0x17a8004c016404681c4⟩,
⟨6424,0xd37674449623109404402000dc06a83041700a004c01a00a00300148060022008,17,0x3ba23e84ef012d857f0d2e09a8c39984430d02f7c2c305750a904dec2ff98f5⟩,
⟨6425,0x37adbaad63899849623007c83841b80d806082dc14009803881a00c005702600a4030011,31,0x64647aa16fa19303270b79167e2e0a5588ac18e2d1c54557cc6918af1e14361c06a00190aea5c9cb50968e322036482c198f53200640c6c99589⟩,
⟨6425,0x1bd6dd5674449612807c83c01c20d80608280130071030015c0920300148060022008,46,0x5628b6c257c4b949de057f04d461ccc2218683232597465d856d09de27b816680ca065c0d58c828bdf0a904dec2ff81620942035000c857510c25a38c880d920b0663d47651906320463f8c7c0ede3200640c6c99589⟩,
⟨6431,0x69bb3a220505b01d80e2068033811808003a014807802c00f,9,0x6861d2a0fc028707af0f7a27a0bc3178d⟩,
⟨6432,0x6f5b753b4ed90892c46217007083041700b7050027c12c08e03881a00a0030,9,0x9291ec03bf87b29405245a61ccc2513e0⟩,
⟨6425,0xdeb6eab3a224b07c83c01c20d80608280130071030015c0920300148060022008,64,0x1a203008b2b0c951c5462bcc90107a323e59741ff0697190c32ec738825a04b607100e300961af630446bc853e00b203a0bf617492f4e5ea8bdb977b2efa5de4c8c95891af864147850d8717be16182a4137b0bfe128406a00190aea2184b4719101b24160cc7a8eca320c6408c7f18f81dbc6400c818d93⟩,
⟨6431,0x6eab69dac707c01c40d005702480a4022005,8,0x2f4e5df407400d518c23ce46be1905⟩,
⟨6425,0x1baace8892c1e00e106c030414009804801c40c005702480c0052018,69,0xcaa24046078c4718881dd2230c4ed1918124a225483d13e00d0259743e983ec0d2e151465d8e7104b4096c0e201c6012c30043eb0059059a0cb80b697f02f525dfcba599192b125a84c8f8eca2d1c0350c8319101b240d58c8285860b0615209bd85ff00e200642ba8861320463f8c7c0ede094210f02c218f231ea6400c818d93⟩,
⟨6431,0xce8e68c29012808804001b40d806a030414008703c01c40d00570248100074030014806c022008,24,0x4b6025834b82de04d43044c39986801d23cbcb470d9231ea3b78c8019031b266408c7f18f809422adc0650019⟩,
⟨6431,0x6eaf3a224b07c83841b00c105002600e2068030015c0920300148060022008,47,0x576877f96fa123c5bb864a97052ac4560c715155f31bc6348c5799182d425974b50191f2bba2f7c2c3058309425d2cbd4817e059a15209bd85ff31ea2adc65d803509de0328bbf8162322e00642ba9900320663f8c7c0d93⟩,
⟨415,0x19d112583c01c20d806082a014009804801c40c005702480c0052018,64,0x1dfe00d849393f12d3e1f4c34b8e2d1cec39b012d98de315e071804b191800b25974765168e32343b180cf991f197600d455b84ef019405f80b697f02f525dfcba59917323212846c919050b0c160c21e058431f42b1c2c0854826f617fc03898f231ea058800c857510c26408c7f18f81dbc6400c818d93⟩,
⟨54,0xdebed3b3fd9d113308c01f20f407083701b40d806683041740b7050018009202400a0044010005,13,0xc982b2459f801b15621c5a38a8c6f18d831a462bcaee8035⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨54,0x67444960e105882400ae018,75,0x71cc5592e5004e38a82bf83a21a7809a8c8c187330d000d8b2e8cbb006a13bc4f716a12bba562416680ca065c0b40bbf974b1d76645cb4717271de83bd477b019f10c230ec08289821b0e36481ab0d911dbc6414c8118fe31f02f7c2c1843c0b085474a3f98fa158e15209bd85ff00e263c80b1082b0b02363800c85750f001da40820d8d31ea6400c818d93⟩,
⟨261,0x19d112583a01c00d80608280130071030015c0a00300148060022008,44,0xafe4f04135191830e661a065d9560323c06005ef8e341ab236d86be05831ab85624068174b059a15209bd85ff31ea0aa40b10aa801945dfcc8b991010f038dcc8118fe31f03b786c380190aea6400c818d93⟩,
⟨415,0xce8892c1c00d8064830414009803881800ae0300148060022008,36,0x21e257c0ac78cbb0960129c69e01052c86160471a00d01ab236d86be058331ea35704f7084d01945dfcc8b991010f038dcc8118fe31f03b786c380190aea6400c818d93⟩,
⟨54,0x33a224b05882400ae018,85,0x18db13b456b4b2f15b51ec2036044a907a27c05be81f606971cee096812d81c6012c300416f0cbb020a06006088035094203a461d819f0fac213427782a9059a0328bd4977f2e963b2cb509589322e3c246ac80d010f03bd8c880e341b6c38dc01b07690f0004100b100711056547400c843c0a9016042c185750b0816184c10d871af83570c7918f50bfe4dec6c88ede3200640c6c9990231fc63e06c68d8e⟩,
⟨260,0x1baace8892c2000f907083681920b805882a410e0570280080032011,32,0x2ea80290ba385b804be26d404698cd197655f887c96a12d1c64404c1137b1b226408c7f18f805d60d58c8019031b2600647fd986830b855d4a520d92⟩,
⟨260,0x67444960f9070832416209002b8140050011,31,0xf6c3ee86440118022c12f809b2e96645c082098231fa0bac1ab00362926567c3bc882b1b1a00647c5947428ec209cc7a99003206364caee8d8e⟩,
⟨260,0x67444960f90708324162090038815c050011,34,0xc6898821fac3f84aa20cbb1a0012c025384a902086170aba95dd294836486c898fe31f0524cacf939410564dec7fd8f8b28e851d84138d8e31ea6400c818d93⟩,
⟨261,0x69bb3a224b08803041620500140080022008,16,0x7b61f74322008c0116097c04d898231fa20ac00c8f8b28e851d841398f5⟩,
⟨384,0xd9084441f00570100064022005,7,0x16fc0520f392ea8645cba3974b⟩,
⟨260,0x33a224b0708324162090038815c050011,58,0x73b0fd71522529851e05e11d9436f47500f39320c6440bfd99172eac5d60052115516de16e0879954413dc340025804a91a7804140c001041ff635f06c88ede320a6408c7f18f817be0bac1ab00362b3e4e509bd87791056363400c8f8b28e851d84138d8e31ea6400c818d93⟩,
⟨260,0x19d11258384162090038815c050011,35,0x3b2807419062f4a31c0c8b97472e8a5d2c08284a10b9430ec0820d871dbc6408c7f18f805d60d5801b07791056363400c8f8b28e851d84138d8e31ea6400c818d93⟩,
⟨197,0xce8892c1c20b1048015c050011,52,0x136a6334c340ffb2b0855f8aaa8c3b2d42577477880c51de027a04f705bf0b700290bac174b322e5a38b938ef41dec041000c8f8b0ef2567ca3a1476292620ac3fb08271304361c6c918f53200640c6c9937b1b226408c7f18f81b1a2f7c6c70036⟩,
⟨260,0x37adbaada76a6c4962090b8044021c10007c83d01c20da06483041620a004381c40d005702800b804801e00a0044010005,32,0x124a344066b8e711ec007280f8940300440968c6d008d319c633465d98732afc43e4aba96442b1226086c98d91320a3c286c3801d2d1c3648c811910⟩,
⟨260,0xdd567444960e106482c412007102b8140022005,81,0x18ae30e438a85b60e2f2aa63d94aa3169d2b6a3bec4f409ee15122a3814a85e11e72041079204cd0c4a2b2846f168e1b7a3de030086040ef41118223878001485fe8bf617492eac5d64b9f977c2ef65df4bbd17792efe035003c08881d946418c8809821af83648c7a85ff23a24dec6c88ede320a3c28c8118fe31f0361c6c68bdf1b1c396c17583563200640c6c985ae01f200d80b100c5⟩,
⟨415,0x69b84961c008003541820b805b828012a03b,6,0x9f00ae316d84b949748bdf⟩,
⟨260,0x67444960e106482c412007102b8140022005,82,0x8090ae32cf64f14967819f21e20a141ff18810402300412d18d131a0189431388de014e0234abf060119765a84bae177430e661282ab168e1cc43980aba95dd2b123de03020872110e3ac03bd0446088e1e0003c816c025a01e0052178c2efe5d60ba59917020826086c38d7c1b2463c8c7a85ff23a24dec6c88ede320463f8c7c0d8d1b1c0bac1ab19003206364c2d7001d01f200d80b100c5⟩,
⟨415,0xce8892c1f20e106482c412007002b8084022005,49,0xcbb014e43e85fe18811ce2634009680782afc5914bbf96a11d76645cb4717271de83bd87bc151d0c081de83bc8446088e26086c918f506ac17fc8e8937b1b223b78c8019031b266414c8118fe31f0363401b0162018a5624aee8d8e⟩,
⟨618,0x67444960b104801c00ae0500148080022005,22,0x573151d017a3bd0ba4177c322e5d54ba917580148260876f19003206364cc8118fe31f036382d70036⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨260,0x33a224b070832416209002b8140022005,25,0x177f322e033877a087d1d6a54740cf877904d404104c10d8731ea3b78c8019031b266414c8118fe31f036346c700c5⟩,
⟨2485,0x33a20e106c032418209b04c02400e205702880c005202100d8064022005,39,0x2ff85f384cd00445e683128aca2ef85de830080782eb615580410f780c080e883bd0446088e361c6be0d5c31ea474476f02eb06ac6400c8185ae01f205886420cbb094e63f8c7c0d93⟩,
⟨2485,0x19d107083601920c104d826012007102b814406002900d8064022005,20,0x11103b2803c19062ef8645cbaa9758014826d41ab0ede3200640c6c99905320463f8c7c05ae⟩,
⟨415,0x33a224b070832416209002b8084022005,29,0x177f322e033877a087d1d6a54740cf87791b0e63d476f19003206364cc82990231fc63e04da8104018a00d86c70d8d1b224dec2ff8982⟩,
⟨260,0x19d112583841920b1048015c022005,51,0x32ec04690f900485a385fe0f391f16567c42d88762a445358a79151d025a01e077a19102ef8645cbaa97580148067c4da8104190826086c918f50bfe4dec6c88ede320a6408c7f18f81b1a363817583563200640c6c985ae01f200d80b100c5⟩,
⟨415,0x71035015c0920300148064022005,15,0x5e9c099977d00bc01e025088641b0e35f017583563200640c6c985ca⟩,
⟨2485,0x33a224b05882400ae05002480a4022005,23,0xcc0c8b88611de854743bc826a31ea0d58c8118fe31f036346c705ae0b94067c01b0ede3200640c6c98982⟩,
⟨6424,0x358e0f003801a80920300148064014005,5,0x177f00f0645c4308ef4⟩,
⟨260,0xce8892c1c20b1048015c022005,35,0xcb4bbe086013dc5d54ba98c9803204e50a8e99181a06127c24f09b5033e30ec08209821b0e63d41ab137b1dbc6400c818d93320463f8c7c0d8d1b1c00d872d80c5⟩,
⟨415,0x19d108881c40ae0300148080032008,20,0x56e22202760eca04fe6418baa177b322e5d1cba58ede3200640c6c99905320463f8c7c05ae⟩,
⟨415,0x67472ee24b070836018209804301c40ae0300148080032011,41,0x191706403ce425805d52b241b1caef15df2bba385c65d8d00094e12a4135819f0bfe3b78c82990231fc63e072d82eb06ac3e40c5798d81eee60f07ba91d126f62ba0ad0941031ea6400c818d93⟩,
⟨197,0x67444960e105882400ae011,47,0x3ac015b957509d85774ac4827f08e65dfcbac0ebb322e5c9c77a0ef51dec067ca8e95a10ef463b87bb8f900034006408205ae018a0bac4c10d9231ea0d588e8937b1b223b78c8019031b266414c8118fe31f036346c70036⟩,
⟨260,0xdd5e7444960e105882400e2057,65,0x11f4278a4df09f00b6c114a1ee00c90f612806636890298ce319a61ccc109844307c32ecabf15750aac5a84aee95891876221c4320eb002d801e0bbf991713040d586c88d8d17be50407bc05ae2d1c04c400d043b31e063c88e8937b006c20acad08d8e15d03648c8118fe31f05b2821e00c531ea6400c818d93⟩,
⟨415,0x369dac8d4d87201d00e106c032410e071037813408a005,9,0xd001a20589073890f103943004c829902⟩,
⟨415,0x67444960f90708324162090038815c0a0021,76,0x23e84f144528659012a0e9c011019f124a335c7b014033102636890298d0319c633465d987330426110abf10f92aea5a84b2215dd2b1217fc6c88f0a1b0e50407bc00f902c401c46c6968e02622ba06c916ca2efe5de8bf6177b00f02220765190602083b78c82990231fc63e04c10036003410ecc7818f223a24dec41595a108780314c7a8d8e06ac6400c818d93⟩,
⟨304,0x19d112583841920b104801e40e2057,66,0x700166a1c5e59547b286971df664704f409ee00862a385448130052a17846c88f0a1b0e396cc7794101ef001c46c685ae1b7a35f0b47013115d03648b65177f2eac5df4bfd177c00f02220765190602083b78c82990231fc63e04c10036003410ecc7818f223a24dec41595a108780314c7a8d8e06ac6400c818d93⟩,
⟨304,0x19d112583841920b104801c40ae021,46,0xb008e2a21e262b8c4098d131a034f0abf019f2d425910aee95891e7204c06c899051cb650407bc168e0262006821d98f031e447449bd8036105656846c70ae81b246408c7f18f82d9410f006298f53200640c6c98104⟩,
⟨415,0xce8892c1c20b104801c40ae049,52,0x2bba380079c8d000b62311069e069713d027b80998043025c17286c88e5b31de3de00388d8d0b5c5d58bd3977d00f02220765190602083b78c82990231fc63e04c10036003410ecc7818f223a24dec41595a108780314c7a8d8e06ac6400c818d93⟩,
⟨260,0x67444960e105882400e2057,38,0x980c3b04fe067cbab177d00f022207651906020826081ab0ede320a6408c7f18f801f201c46c6801a087663c08e8937b31e416b841595a108780314c7a8d8e3200640c6c98036⟩,
⟨197,0x33a224b07082c4120057,62,0x8fa13c5277819641d383ba004e61105fe15752bba56247388eb005a004b403c027f2efe5d6075d99172d1c5c9c77a0ef51dec04102d7007102c403e4415951d00345040ad096ca087610f006289821b0e36481ab18f031e463d42ff91d126f63b78c8019031b266414c8118fe31f036346c70036⟩,
⟨260,0xdebe7444960e004c02400e205701800a4032005,19,0x1da471b827f00f203e46c398f51dbc6408c7f18f805dc0d58c8019031b2616b8bac177f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨260,0x6f5f3a224b070026012007102b80c0052019,28,0x10f00adc71b84ec0ba80c6c146877a046c006800001042efe5d606c398f523a24dec76f190231fc63e017703563200640c6c985ae⟩,
⟨260,0x33a224b070026012007102b80c0052019,28,0x1ce21e7016502b72ef85d5419088880ba81da47650e37320c6440c8b81040b5c0bb8c7a83561dbc6400c818d93320a6408c7f18f8⟩,
⟨304,0x6f5f3a224b05882400e2057,31,0x27b82dc04b0013a0414bac174b27284dec3bc82eb08785684415835601f200647c5947428ec209c08200c51b1a26086c718f53200640c6c98036⟩,
⟨260,0x33a224b05882400e2057,56,0x30d0267ca4690cc0a8627a0139811c0e205f58baa01802e905d1c08284aa0ba838dcb939910322e04c007c82eb003210f07c5877927204e48ad08ae628e851d8415882702082608c7a83563200640c6c9937b1b2263dcc828f0a320463f8c7c0d871b1a363801b00c5⟩,
⟨304,0xce8892c2300b1048015c052005,20,0x1c6e3bd83b4951d0636064007c98f506ac6400c818d93320463f8c7c0d8d1b1c00d80628104⟩,
⟨304,0x674449611805882400ae029,29,0xef61c6e54742ea15a1051a1de8c7702360034000009818f523a24decc8118fe31f036346c700c502080bb81ab19003206364c2d70036⟩,
⟨304,0x33a224b05882400ae029,69,0x14532d425518b3a156721ea3a1c79c95441a0030ec3eb0e8c10b621d875804ae095005400b6012d019409a800c968e08783e2c9ca063c2b3e4eecad08ae60ed25488a6b14f22a3a3b2871b97271de86418c88177c322e5d54bac01300b5c26086c918f231ea17fc9bd8ede3200640c6c99905320463f8c7c0d8d1b1c00d80628104⟩,
⟨54,0x19d112582c4120057,39,0x12b84f7010502360bacbac174b0ba8006421e19171c6e3e2c3bc93942b423bd077b147428ec20ac3fb082702600410062803617be36386c698f506ac6400c818d9326f66408c7f18f8⟩,
⟨197,0xdbee7444960f907903a01c20c105882800f0057,13,0x18731e085010acf95dd2b124a786c38d923200640c6c98036⟩,
⟨197,0x37af9d1125838416207102b80a4032005,45,0xbc11aae23d82600627159418042c6859416f80314bae0e621d941e00b93888510e4221c4440eb0063601e4096807801f216b84c10d871af835701ab05ff1dbc6400c818d93320a6408c7f18f82eb05dfcbcc0162⟩,
⟨260,0x69bb3a224b06082c4122018,4,0xb024a7893d18f5⟩,
⟨261,0x7e42000e807083601aa0d0064828010e060,7,0x580471510f1315c6204c6898d0⟩,
⟨304,0xdd5eb234819d10c804001f20e807083601aa0c9058828012208804381c40c004101d00a4048008,30,0xaf80e2619763d841c2838307140ee8882924f11a00ab43dc09e82a8e55f80829900320663dcc7f18f8255263e8b5082a813045dfcc8b8855⟩,
⟨304,0x3757ac8d20674432012607c83a01c20d806a83241800b1050024411008703881980c003a0148090010006,15,0x1f1410088fa11e25b9cb73013005502608bbf991710aa2df0c801903⟩,
⟨336,0x37af9fece888303200d006002d81620a004c024411007603881a40ae03a01c00b004c018,17,0x3fe07904414753121a0ab022ac44a88a213045e30bcc0b7c13d06400c818d93⟩,
⟨336,0x6eaf3fd9d110606402000f907083601aa0c906002c414009804882200e2069030015c074038013009003000c,25,0x15f01c4c32ec7b083850706054079315472d6855f8082898231fc63e095485751d605a841c5191716f86400c818d93⟩,
⟨304,0xdd5e9033a20e106d03601800b1050026012208803881a40c005701d00a4030005,43,0x225446f83831ecc23e87b096e72dcc0540185806802605dd0c168e611cc05a386fc087210e8221c43c0eb01304361c6c90ede320463f800e816210aa30ec0c40b7c2efe645cc7c05753200640c6c998fa⟩,
⟨336,0x3757ac8d4d84001d80e106c03541a00c905001c40c004101800b404800c,7,0x57c07130cbb1ec20e141c19917⟩,
⟨415,0x8003e41d00e106c03541a00c905c028010e060,3,0x55f808296a1⟩,
⟨618,0x1babd6467fb3a210007c83c81c20da06c03541920b10500244110087038818008203a014809c04800c,30,0x9e915721c56405c80998cd3158629c88296e92dd660b4b1d96392c84067c90d154711561ee00a809823200640cc7f18f825520e28c8b96a1⟩,
⟨1139,0x3757a6ece884041f20e106001c4074038018009c04800c,9,0x8950f8a0e0c47d0f612dce5b98c8b8b7c⟩,
⟨1366,0xdd5ec8b3fd9d108003e41c20da06c03241620a0048822010e071030015c08203a014809c04800c,8,0x4d45a38b938d921b266408c7f18f8⟩,
⟨618,0xdd5eb233fd9d108003e41c20da06c03541920b10500244110087038818008203a014809c04800c,2,0x13516a0⟩,
⟨1368,0xdd5ec8f3fd9d10c803841ba0d0058826012208804381c40d0057022010407402c014809c048021,19,0x4f343a50f6120261e588828e6524341eec45588951b0e63d476f19003206364cc8b8780⟩,
⟨618,0x6eaf3fd9d108003e41c20da06c03241700b104c024411008703881a00c00570220104074029013809004200c,23,0x598c65d8f61070a0e0c2ac0e2a315860b4ab60f2f13043648c8118fe31f0645c9548f410aac09a83c00d93⟩,
⟨618,0x1babcff67441f20e106d03601800b104c024411008703881a00c005701d00a4042005,28,0x1cca1e1404009e82a8e09a82ab04731b0e0d5876f0c3b031063e03c0016b00e601a015b885516f86400c818d9302c45dfcc8b8982⟩,
⟨1366,0x19ba11883841aa0d005e026012208c044021c082021,8,0x23e84f143a51013220a6110c168780⟩,
⟨1368,0x6eaf5919d112584001c20d806a832416209804881c4070027012008403000c,40,0x27e223e82bf969d278a38ac71518af0aac535490d07c5115622540a8098231fc63e072d92a90f0015d421c858431e44744259838a31f42b1c2a4137b0bfe1604c7a991716f80410c801903⟩,
⟨1368,0xdd5e74449610007082c413007102b80a4042005,84,0x13b658709f898c730d0082c88e18aa315e41e8715124f0d2e598c46809e80c2e2ca465d87bb0f0e23d86638e8816003d844998927173229e40c08bc01e745a382ac0d9231ee3b78c8118fe2f305fc0bfe801d2552161803402b702c41f580b5898210aa09a8098078031f42b1c2c084390b0863c88e884b3187606205be177f31f015209bd85ff0b0663d42ba8104018a645cc8019031b26396c01b0d91⟩,
⟨1457,0x19ba11883841aa0d005882b4130091044021c082021,3,0x1558a6a921a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1735,0x1babd64674449623108083e01c20d506482c414c09804881c40700240108060018006,58,0xc64961c196e276c9f4821420f440444f40a081ecc15fcaf816e82d3a482465d8f6111ec44141c28383116a493ca7888ab297e16c4c34184a305a2608c7f18f82f304aa43c005750b0610e42c218f223a212cc1c518fa158e15209bd85ff0b0263d4c8b8b7c02086400c818f6c⟩,
⟨2485,0x6eaf591a9b06c03541920c0050026012208003881a008203801800bc04e018,20,0x25025a8865d8f610aa2331c57d86711266249c47b07c60f8a63c8c7a990032065e60bf81917⟩,
⟨1735,0x3757ac8ce8892c2020f807083601aa0c9058826012207103400e004e0240108060018006,44,0x2c984fa465a8e290d2e57c0b4e861719763d8447b0385070622d444a89b5315e6238c4406c7130463f8c7c0e5b2f304aa43c005860b061f581c518fa158e15209bd85ff0b0263d4c8b8b7c02086400c818f6c⟩,
⟨3469,0x8c41fc0f806d03581a80be05b829812c08e044021c06c006,7,0x632cb46161c2e48276c1081868⟩,
⟨618,0x6eaf3a224b07082c413007102b80a4042005,84,0x2cd432609f497251c525a34c578d8d249e41e834b88d013d027b830b8b290f761e1c47b16d22dd0331c7440b001ec224cc4938b9914f2060479d168e0d8e3db02ac026a0fac01a00b582b7026063e856384390a9016042c185750b0816184c10d9231e463d42ff91d126f63644c7b8ede320463f82598e5b2f305fc0bfe801d02c421549548c3b03102df008200c532005dfcc8b98f83206364c01b0780⟩,
⟨1368,0x33a20f207083681b00c9050026412809104501c40d2029,8,0x1ee460cc851126d2692221c75812a9⟩,
⟨1735,0x3e41e40da06c03401920a004c8250114087,4,0x2c8446448511349⟩,
⟨3469,0x6f5f53610007c03841b00d5068032418009b04a01c40c00570220104076038018009004201b00c005002000c,33,0x39619764b48c5586541d0238a8be50d542f5a5a74bb7176f2ee02f145e08bc01e48100847b04c00c2218683138aca1af835706c9990532045e60bdb0780⟩,
⟨336,0x1babd646a6c2000e106c03541a00c905001c40c004101800b404800c,5,0xee902a00dfc45a9917⟩,
⟨3469,0xdd5e74449610007903841b40d806a830013209104381c40ae0300148084030005,52,0x26f84e5081413c52ca860e47050e2a2cd460d4c1998af1f3a3efc4f70fb0232641e09a201700f7022540a80d8d0bfe63f82598e5b22dc05ac039806800d80adc2ac085502c41b1c9708780255230ec0c40b7c32005dfcc8b98f83206364c8e8937b⟩,
⟨3470,0xa0030010004101d80e006001b,3,0x23d83138aca⟩,
⟨3750,0x1bd7d6467444620da06c03401920c00588280136099048821c0e203a014809c04800c,26,0x9be14f9241232eca361105070a230c80c07b8225a3ee08cc1862307c60b4c1c11d131fc63e0781088d16f86400c81916e⟩,
⟨5074,0x3757ac8ce883841aa0c9060028013208704001c40d003a01800b0052027,23,0x57c08508cbb1ec2331c57d8933124e23d89a207c60f8a1ee044a98fe31f05e60bf8191710aa2df0c801903⟩,
⟨3469,0x37579d112583c81c20da06a82c410e07102b80a4042005,42,0x96815f02d3a5a8865d8f61070a0e0c9e90ea61b1c3db06c685ff31fc5e60954816b00d00adc2ac12e104d41e0061d818831f036448e8937b10aa2df008200c5006c6400c818d9302c45dfcc8b8982⟩,
⟨6425,0xdd5ec8b3a224b070836816207102b80a4042005,55,0x4d387b0910e0706230c92313b00f703e149a20ae824da44b4c77182f30663dd07bc0f751ee63dc86c6806802d60adc2ac12e12d1c26086c918f523a24dec6c8816210aa4aa43c0116e04d430ec0c40b7c0208031401b19002efe645cc818d932e4e6408c7f18f8⟩,
⟨6426,0xdebe9bb3a224b070836c1b00c906002c41500a004c82440e2024,37,0x166a24743260a79838520fc51b04559544225a486890003ba311e4660c31183831f44024c5518af158e38689d093a427382b9cacf8f9031ea47449bd8f021cb62df0954916e⟩,
⟨3469,0xdd5e7444960e106a82c410e07102b80a4042005,20,0x1b1a5a80c8d026a0f0030ec0c40b7c2efe63e008200c502c4645c44680361b226400c818d93⟩,
⟨6430,0x6df758e14006d03601a80c0050026c13208804381c40ae04101d80e006001b,10,0x7d98f2f26923c185e00f6c1b1c2b986c38d92⟩,
⟨6431,0x3757b230fc07a03c01c80e204001ec0f407803981c80e106c03401920a8050026410e068030015c082038,11,0x598cafc8f6121e229e4a390f3a26d638a8bfe9917⟩,
⟨1139,0x6eaf3a224b07082c410e07102b80a4042005,70,0x65f09ee198e59a83c38933124e42d07440b99030251c879d04731ed8647cb9297242e465c20b7f968d31a462d4c57988330f23a98c8f0d8d1b2417fc9bd990231fc3c0872d97982fe05ff4954916e321e05ac03402b710f06464c8d026a0f0030ec0c418f8111a364476f0d8710aa2df008200c5006c6400c818d9302c45dfcc8b8982⟩,
⟨3469,0x37afb23ce8892c172099038815c08203a01800a402c005,15,0x39942880f3a010027a0aa2134926880d5843c0ede3200640c6c98d87⟩,
⟨618,0x37579d1125838416207102b80a4042005,45,0xe650f0c02004f4130b274c4b7c9368d8d0a862ba089698ee30663de07b9047310f06464c8d116e04d41e004c10d8731ea0d588e8937b1b223b784468162187606205be0104018a00d8c80177f322e63e0c818d93⟩,
⟨1139,0x3757ac8cff67442000fd07083601aa0d006482c4140071030010404800c,14,0xad698da29aa62ac4558e2a02a05a74b51098231fc63e01c51917⟩,
⟨6425,0xd9184001fe0fd07c83c81d80e106d03601ac0d40680324140060,12,0x2b645b78ac40e2b2d6855f8c6c98cd3154590cb441731⟩,
⟨2475,0x69bb3fd9d10c803fc1f20f306c03401620a0048822010e06001d00b0052027,12,0x203044144d5921a0f7422ac3dc0895320463f8c7c07d6⟩,
⟨2475,0xdebeb233a226612586402000ff07e83e41e60e106c032416209804881c4074029013809003000c,38,0x9f4857f2d9e59a88891663249e53cc64c0cbb11a00e1445709ab31ee63f8c7c0e5b255215d420684390b0863c88e8937b09660e28c7d0ac70b0263d45be01043200640cb921725⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨304,0x37579d11258384162098038815c052005,62,0xac415b22ad86368c15182913565c94c8c97311e745a38239838a0d8601a00b582b71ecc04c0c7d0bc21ed82b1c21c85520aaa10342c085830b083648c7918f523a24dec6c8990231fc12cc72d8162255230ec0c4177f31f01878bcc05ff0dba09a842a8b7c02080314c8b80363200640c6c98982⟩,
⟨1139,0x1babd6467441e80e106e03681b00d506483001620a004d826412208703881a00c003a014809c04800c,18,0x1c293d219763db0af80e2a25a062bc753098231fc63e0c8b8b7c3200640c95492e1⟩,
⟨1368,0x3757b22ce8892c1c20b1038815c052005,51,0x3db03780e2a31dc62bc7bc0f7708e601a00b582b70ab05a74b5112e12d1c5c9c6c911d126f66408c7f0e5b25521878bcc05ff0dba09a842a8982323410f809804b331ea30ec0c40b7c2efe63e008200c502c4645c44680361b226400c818d93⟩,
⟨1139,0x6eaf5919d112583841b00d5064830016209904881c40d0029013809004000c,29,0xf6c0de038a8c7718af1ef03ddc239969d2d4447449bd8e5b25521878bcc05ff0dba21545be0982323410f825998f5322e2234c801903⟩,
⟨2475,0xdd5ec8c2020e106001c40d005702080e0060020,9,0xb9916003ce836b86e41ed85e60bfe9917⟩,
⟨5074,0x37579d11258384162087038815c052005,52,0x323e5c90b9197082dfe5a34c6918b5315e620cc3c8ea61b244dec7810e5b25521878bcc05ff323410f825998f5111a11cc03402b702d604c061d81882efe63e00b10d91135621e076f0d870ab009a842a8b7c02080314c8b80363200640c6c98982⟩,
⟨197,0x1babce8892c1c20b1038815c052005,54,0x98913a6225a3d7471598ee30665a34c6f18af1ef03dc87bb93d2135611cc034016b056e21e02ac191a22dc10f80980f640dba09a89548c3b10aa06205be0104018a05884c10d871b2463d48e8937b1b2263e076f19003206364c25980361cb62234bbf9917⟩,
⟨304,0x34dc24b04c0104042004,11,0x3c9d805940e961610c7918f531dc00688e8937b⟩,
⟨618,0x1babce8892c1c20d8060026012207102b80c0052004,38,0x9e68e2a0cb23db027286dd0de00c6c09812a91876172814d02ee0b080d58c7918f81cb62234bac1798322e002c25998f531dc0068c578f77003247449bd885516f86400c818d93⟩,
⟨1139,0x6c8b3a397712583841920b1050026410c057,39,0x485490d165d220a38a4923131227603e149a211372d1c5c9c6c9190231fc63e072d8f9031ea6400c818d931eea62bc7bb9828303860bc7b992a9225a45b801b18331ee447449bd8d91⟩,
⟨1368,0xd91e7442f012805c82640e205702080c0052007,15,0x1e9c3c20b9904823ce84f413492688215443c0ede3200640c6c98d87⟩,
⟨618,0x1babce8892c1c20c905881c40ae029,54,0x455879a24341e108828224248c08709d317082dfe4b7c89b926d0ab021e0239912d22dc4aa46c38ede2efe5ff4c8b800006ac002c2598f75305060cc7b9001931f42b1cad08ae831ea21545be026a254463b800d11d126f66400c818d93018a00d86c88982⟩,
⟨197,0xdd5e7444960e105881c40ae029,33,0x89504801e6816402b705e2218461d826a10aa2df09510ae831dc006800000c52efe645c4c118f506ac47449bd8ede3200640c6c9990231fc63e001b0f02⟩,
⟨618,0x1baad7a67441820b9034015c052019,16,0x52a17844f40f392a8c562476f1905320463f8c7c02ee06ac6400c818d93⟩,
⟨1505,0x3755ac709484001f40e106d03241820be05e02e0140091044021c0e2068030015c080038,15,0x3ce454496442b5237e0c6d187330de2db0c828f0a1b0e5a386c91910⟩,
⟨1505,0x33a224b07083241820b1038815c052005,46,0x5448f392bbc57742f0826a1b7a01e02d70f8b27284e48acf93910872041094c9296250e4a789510bdf130435f0c7a835623a24dec7850d87096600d872d991011103b28c8300c51dbc6400c818d93320a6408c7f18f8⟩,
⟨1776,0x37afbaad6467fb3a210007c83841b40d806a8324162098048821c0e2060020809004200c,16,0x11560e142d88cbb1bf043e4b2218f53200640cc8118fe31f064409548ff3⟩,
⟨1776,0x37afbaacff67442000e106d03601920b1050026012208703881800ae0410148084018005,33,0x10f322b232d8c4018ab31583828b2e95f0197605fc79c8bcd0de00e284c119051e043b28c830ede3200640c6c9816225525a386c9190231fc63e0c880ff3⟩,
⟨2475,0x6eab3a224b08003e41e00e106d03241800b1050026010e057014809c042006,43,0x84087a93091d184ec03de9215249e27a02ab146c2a8e56202d89862306460840cf8df821f25910c7a8d91320a396c4468eca320c3b789548b7c3200640c6c9968e1b246408c7f18f832203fcc01b07d6⟩,
⟨5074,0x1f40f2071034015c08203801800b4012005,5,0x722ff0230453c88b5⟩,
⟨6425,0x44a1fc0f606302000fd07803701b00d5066032415808d,8,0x2be8532c96695ad25ca4ef490a96a2⟩,
⟨6426,0x37adbaacff674446210007083601aa0c906002c41500a004c024410e07903881a00c005701c0084012005,39,0x5bc887a96fa22b2389887d15f032326368c5b9880315662b0715169d1ec04f48882924f115651b02d89862304260b44c118f51e146408c7f18f81b0e3c089548b7c3200640c6c98ff3⟩,
⟨1776,0xce8892c25010007083681920b1050026010e07102b80a4042005,57,0x17f9300c29e45c78f6019765a746f00e0a1c5462bcc8d0f39179a26ac3780d911e14361c7810e5b111a007495480362d1c3648c88016b00d00adc42a8b7c0bc20588c7d0ac70b02152003c098211103b28c8300c51dbc6414c8118fe31f00d589bd85ff31ea6400c818d93⟩,
⟨1799,0x37afbaace8892c2000e106d03601a00c9050026010e07102b8104074029013809004000c,22,0x3dc03852a8e32ec0cf90f92c883ce438399003206364cc828e5b1b7a35f0b470d92320463f8c7c1910⟩,
⟨2475,0x1bd6dd56ea75919d108003e41c20da06c03541a00c9050021c0e206002080e80600290138080012005,27,0x1b147b297932e1201c874608bb116a1ef43dc09e82a8e32ecb5a019f020a43e4b2219051d946418c8118fe31f03b78c801903⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1776,0x674449612808003841b40c90588280130087038815c052005,57,0xee9126638983e995f41ce239d87420b992ff23d80bf697940e0c1b942a90f39179a26ac38386f01b223c286c38f021cb64aa401b168e1b2464400b5854800f00d589bd85ff31ea01a015b885516f817844440eca320c031476f19003206364cc82990231fc63e00b10982⟩,
⟨1799,0x1bd7dd56b233fd9d107c83841b40d806a8324162098048821c0e2060020809004200c,30,0xa14944730fe43e8b2e95f4197639d81c28380115616c46fc16a12c882608c7a990532203b28c83190231fc63e076f190032064aa47f9838a⟩,
⟨2475,0x8c41f00ec07283841b80da06683241880be05b828013e091043819c098036014809c012006,10,0x102830a245a0840c2512a91fe61f58809907a⟩,
⟨1799,0xdebe74449612807083681920b1050026010e07102b80a4042005,66,0x18511591bf0620c4d589e80f0e2ca42bf8e711cec23d8940965d2be03a107920b0019762e640bf8f390e0e0e28bfe97981b22396c00e92a92d1c3648c880ff3006c05ac03402b710aa2df02f0816231f42b1c2c0854800f026084440eca320c031476f1905320463f8c7c035626f617fcc7a99003206364c7b606f0⟩,
⟨2475,0x37adbaadd4e7fb3a39ba08083e41c20da06a83241800b104c024410e07103401800820270120084012005,27,0x23b810217932ee824cc03908c1070822ac57d85b11eca3d806fc16e72dcc59104c1190231fc63e0c88001d25523fcc0340f6c⟩,
⟨6426,0x6b2353624b0c603301800ac04c023410007102080e006002d0108060012005,15,0x23d830b97930a8a01c834088bb242a32ecc7a9900320617fc9bd88b5⟩,
⟨6430,0x3755a6ece888c41fc0fd07c03701b00d5066832417c09f047022010e036014809c012006,25,0x142b06145998a238e8c2de46328c6410f52c3808404ed907a13d064147651906320463f8c7c0ede0fac61a0b5115f0⟩,
⟨6426,0x1bd6ce8892c46210107c03841aa0c90588280130087038815c0520270108060012005,58,0x391793117a23d87388a080f7a64782bf928132343d94b74169d2d443d8088293d2116a493ca7888ab297e16c4c10982d130436447850d8711103b28c830ede003a4aa442a8b7c0bc23fcc01b18fa158e16042a4137b0bfe63d4c8019031b263db079c80c5320a6408c7f18f8⟩,
⟨6430,0xf207103401940ae04d02080c0052005,5,0x172173233547420855⟩,
⟨6431,0x369db210e403a41b00d5068032411008703200a404e009,5,0x1159061457d07388e76⟩,
⟨1799,0x674449612807083681920b1050026010e07102b80a4042005,53,0x11592be043d465d96f2323c3a1cc8f8df83106646879c89ab0e0e36447850d871cb64aa4b470d9232203fcc01b02b702c405ac42a8b7c0bc263e856385810a9001e04c108881d9464180628ede320a6408c7f18f806ac4dec2ff98f53200640c6c986f0⟩,
⟨2475,0x34dd9d110485c010007f03881b00d003c01d00c0012005,4,0x11d222544998072⟩,
⟨6426,0x37adba9da769bb3a22090b804041f20e10388104074030014809c012005,17,0x7bb1ce2225474008c113562bec7b28f602dce5b984441905320463f8c7c0f6c⟩,
⟨1776,0x33a224b09403841b40c90588280130087038815c052005,67,0xda464b0545198e1acc4d587d012443d9473896e81af23a105800f60151c2e643830f3932345fe4bb017ca30165fb4bca17932f245e6037285520e0e3db0378006c00d015200b582b700f026086be0d5c31ea0d582ff937b1e14361c72d991011103b28c8300c51dbc6414c8118fe31f0058842a8b7c0bc26400c818d93⟩,
⟨1798,0xdd5674449610007c83841b40c9058828013008702b8104042006,42,0xafa16f2259a43d4c5602101c544c249e293b0242a493ca310556297e551c97415880b6260c8c10819f1bf043e4b5096441b22396c954968e1b246408c7f18f832203fcc01b074f31ea6400c818d93⟩,
⟨1798,0x19d112584a42000e106d03241620a004c021c0e205702080a4042006,38,0xb7d10f11c4c6200afa18ac1cec38a8742169d17322a2479c87061b223c286c38e5b11103b28c830ede3200640c6c99905255200d842a968e1b246408c7f18f832200314bfd177c⟩,
⟨1799,0xdeb6eab753a6ecff674441210107c83841b40d506482e81620a004c024410e0710300104048021,22,0x1dd037a220a230492788ab297e2bec2d8982d1ec037e0b731644130463d4c8118fe31f064409548ff3⟩,
⟨1798,0x33a224b07083681920b1050026010e07102b80a4042005,80,0x7a434782178c861eb02b006638de1126607b474a88df0c2e248873888f61eca35ec6088d791d082c00b740a8e17322a2479c870731f42b1c6c70f6c0e0c1d3c4c10d7c31ea17fc7850d87096600d872d88881d94641876f1905003a0588642085516f81784c8019031b265a386c9190231fc63e0c8800c52efe5de8c0597b72e7e5ea8bff17792f845df4bca17ec2ef65fe8bbe06f0⟩,
⟨1776,0x19d112583841b40c90588280130087038815c052005,43,0x37e4c4015443158551c7150e222d3a59107b28f60179a2f085e08f6c0dca1c18bbe177f0de03fcc4c10d911e14361c7810e5b2e4e4aa401b085516f81784c8019031b265a386c9190231fc63e0c8800c5⟩,
⟨1798,0x6b1c4960f004c02180d005702080c0052005,25,0x6012eb216342ca177904fe0b10574007801f20bb8c7705751ef035f0c7a83563200640c6c985ff23a24dec0b10855⟩,
⟨1411,0x358e24b078036c13006802b8104052005,11,0xb100aa02ee0ea2160cc7a83563200640c6c98162⟩,
⟨1505,0x33a224b0708324162098038815c052005,32,0x5880c6c17700fd081a4a0c3c006f00b061c185be05e113040d58c7918f5096600d878108881d9464180628ede3200640c6c99905320463f8c7c0162⟩,
⟨1776,0x33a224b06082c40e206802b8124052005,20,0x13dc313809701332f4e5d58bbe85ca00f016b89ca0104253c26081ab19003206364c9bd8036⟩,
⟨1799,0x24b08c01c40ae04902080a4032005,27,0x3270681862d13dc31086220601025c04cc12782900b9435f02ff91d126f60bc41ab19003206364c42a97592ef25e9cbbe8188⟩,
⟨2752,0x6d3b536148070834412206802b8124010005,8,0x38832ec02c92ae1a78364cc829902⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨6426,0xcff674441214008d04001f20e106a83401800b104c024411008703e81c40c005702480e8070024010806c010005,26,0x1bd08c1115616c4c578e0b1976071001103a701f4180430b88f617822bec4c10d7c31ea63f8c7c0b7c3200640c6c98780⟩,
⟨6426,0xce8892c2000e1058826011007102b80a4042005,78,0xafe0e761976389845e88bb1dd20de81dd1105116a493c455946c0b626188c1698af1c545a747b0191a1b223c286c38e5b111a215438309822efe5de8b4705831b246440bac97792f285dec5c217fa2ef82b00bd3977d031000d83c018fa158e152038382c41e040588178835626f617fc3a78b7c0de030ec2f088881d9464180628ede320a6408c7f18f831ea6400c818d93⟩,
⟨6432,0xd4de68c41211a08003e41c20da06a834012c09104702300c005702480fc074024010806c010005,26,0xb260ca627d26228c420e08315662a8b2e8e0b197607106008022074e03e834b86010c2e2ca46be18f53200640c6c98780⟩,
⟨6433,0x369db210a401c40d00570268124010005,3,0x1640e20c42⟩,
⟨6434,0xa003000fa07102080f8070030,3,0x23d85e08afb⟩,
⟨6426,0x674449610007082c413007102b80a4042005,91,0x1ef4738850b038c35ec29f005900b8313c4f415442ac43d945e108f6116a22aca6b8f6032446368c679920315662b08b40ff01fec382cc8d0d911e14361c72d88550e0c2608bbf977a2f0c5d64bbc97942ef65a845c217fa2ef8161856000362cba32ecc9097a72efa0620b4705831b2464403c018fa158e152038382c41e040588178835626f617fc3a78b7c0de030ec2f088881d9464180628ede320a6408c7f18f831ea6400c818d93⟩,
⟨6432,0xdeb6ea769db2112585c028010107c83841800710340124082030,9,0x9ee189823b84948f651ec05b9cb730f6c⟩,
⟨1505,0x19d11258384162098038815c052005,90,0x1b48601012c03ec35580590dac313c45a89e82a8822acab114d71eca32587b00bc217826368c6786e5315662b0c7d191a1c162b1c20685813240597465d99210a901c1cb508b842ff45fb0bca17a72ec05f28bac968e2ef85decbbe977a2ef25dfc162058310aa06205be06f005e230ec2f089821af835706c918f506ac17fc9bd8d911e14361c25980361e04396cc8808881d9464180628ede3200640c6c99905320463f8c7c0162⟩,
⟨1776,0x92c18008003001040760380180084030010,8,0x2ee25e582010d8e0c2218682ff937b⟩,
⟨1799,0x33a214006001f40f2071034015c074038018009c012005,8,0xf8a2254c9113d216f86400c818d93⟩,
⟨6425,0x10007e83c01c20d806a83241620a004c824410e060,15,0x646490d12d231b462dcc109009315662b0c578e2a2d3a5a8895492e1⟩,
⟨1799,0x19d106001f40f2071034015c074038018009c012005,8,0x2f2e5ff03838a7916f86400c818d93⟩,
⟨386,0x37af9d112584a01c20da06482c410e07102b80e8052005,48,0x323e3a106fc187f17323a980c117fd1cb645b80b58068056e21544440eca320c3b780b10982179a2df093d0f021e721b1cb9392e12d1c3648c88043e0bc212ccc7a99003206364c95480361b2247449bd80c5320a6408c7f18f8⟩,
⟨3750,0x1b4ed3767442500f406e03601aa0c9050026411407903200c0052024,10,0x4f411980f0e4d447388e76320a6408c7f18f8⟩,
⟨1776,0x19d112584a01c20da06482c410e07102b80a4042005,58,0xc4091592be04d3887a8cbb2de464787438ea62d3a5a887b001820e0e1bc079c8bcd0d8e47449bd8d911e14361c7810e5b2e4e17b021f04b331ea4aa48b702b702c405ac4440eca320c3b78c82898210aa2df093d00363200640c6c992e12d1c3648c8118fe31f0644006285e1⟩,
⟨1139,0x1b22ce8892c1c20c9058826410c057,12,0x31dc11cc7bc11d126f610f8259803631ea6400c818d93⟩,
⟨1776,0x67444960e106d032416207102b80a4042005,59,0x27a050411981eca4d44b740e7611ec6464b4e8e841e482c005448b991e722f34bfd17940d8e5df0bbd977f25c21bc0b4709821b2447449bd8d911e14361c7810e5b2e4e222076519061dbc6414c8118fe31f010f825998f510aa2df093d19003206364c954803608e61784c8800c5⟩,
⟨1799,0x69bb3a224b070836c1b00c90588264122087,36,0x193059a866d123a22b253cc83f14bf2a8844b490a921a24006200c479198304260e080498ac315462bc70d13a127484e709e5959f23a24dec72d843e096663d4954916e⟩,
⟨386,0x6f5f3a224b09403841920b1038815c052005,34,0x6c701822f3026082ff8855179a1b1c970968e1b245c9c3838473322010f825998f5255236448e8937b320463f8c7c0b7c24f4178401b19003206364c78100c5⟩,
⟨6426,0x18007d03c81c40d005702080e0060020,5,0x17972ff81b9c53c8afb⟩,
⟨386,0x33a224b09403841920b1038815c052005,54,0x8ac98812be04d3887a8cbb2de464787438ea62d3a5a887b001821e14361c0b1116e32343ce436392e12d1c3648b93843e096663d495491d126f61bc038384733220364442a8b7c24f4178401b08881d9464180628ede3200640c6c99905320463f8c7c0982⟩,
⟨386,0x19d112583841920b1038815c052005,44,0x16002e6438197fa2f285df0bbd81821e722f3436392e10de05a383838473255236488e8937b1b223c084469727322022207651906018a3b78c82990231fc63e021f04b331ea2df093d05e1006c6400c818d93⟩,
⟨1776,0x3645ac708003e41c20da06c035819a0a004c824410e060,6,0xc560e0b1f845a38b938ff1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨684,0x19d11258384162087038815c052005,78,0xade95402e0a53cc9c7936b11a04868c6798df318e467083c02ac23364024c5618aa315e38085638e1a27424e809d20ae72b3e1bc07f88d9223a24dec6c898f71cb664400b1043e096663d45600cbb32425e9cbbe82f106ac64805c217fa2ef83c08bf617942ef65dfc0c40b7c24f4178401b0c3b030422207651906018a3b78c8019031b263c286c39905320463f8c7c0982⟩,
⟨386,0xce8892c1c20b1038815c052005,51,0x382cc57968e1eee3e40156192019762e10c9097fa2fd85e50bd3977c2ef65df4bbf818805e230ec0c10b7c087c49e82f089821b2463d41ab11d126f63c286c384b3006c3c0872d991011103b28c8300c51dbc6400c818d93320a6408c7f18f8⟩,
⟨684,0x1b4ed90892c25006801c00c0052008,4,0x1ce21e7016502b7⟩,
⟨1505,0xdd567444960e106c030013007102b80c0052004,53,0x9e80d56558830286d62d423d9427284f0179a2f0813f86e52f285d58bbe177b2efa5dfc15602ee026015d41ab05ff1e14361c78108881d94641876f190531dc0068b470f9031ea3648c8118fe31f06440c690f77003247449bd885516f86400c818d93⟩,
⟨24,0x67444960e105881c40ae029,55,0x45cc00c112632404d245c217fa2fd85e50bbe177b2efe0cc461d92e108e617845be12a22b4260ccb4718ee1ee43e40005801a003206084440eca320c644006289821b2463d41ab11d126f6364476f19003206364cc828f0a320463f8c7c0d87096600d87810e5b⟩,
⟨197,0x2000fd07d03841b00d506802f0140060,5,0x18ae31ba38a8ad4969d⟩,
⟨386,0x1a6ece8892c2800c005d8260100030,8,0xc881a682c7874f0b7c1604c7a8b7c⟩,
⟨1505,0x8003f41f40e807083601aa0c905e0244110087,11,0x5ba487a95f4224443c4c4018db31b256a4b5012a9⟩,
⟨4467,0x1babce8892c1c20da06c03001760ac054826012208804381c40ae030,43,0x5324b4418ce319a55f8b9894941e745a382f08ec517803db00c10c3b05de09fcbcc17580dba645c6c903561dbc6408c7f18f81e044e449ca137b0e9e03f4c7913bb003216f82c098f516f86400c818d93⟩,
⟨6435,0x67444961900c603e41e40e807083681b00d506483001760ac0548280130091044021c0ae030,44,0x7801ae8359852307fc1910882836000d05d987b29215197609fcbc9179821d41b780c116e72dcc3db00cf8d921e146408c7f18f81b0e396c3a780fd31e44eec00c85be0b0263d45be19003206364c9549494⟩,
⟨6436,0x6eab58e1c807403841b00d50648244110087,6,0xb7910f52be8448887892a9⟩,
⟨6435,0x19d112588c444221d0fc03e41e40e807083541920c005882a4130057,37,0x21021ea4334aa013091fb05b9ca4e15792484648cb509494130436486c8929422e218f0949137b0bfe007400c8f8b251c4a3c01b18f53200640c6c9982d30b86084c1918c7⟩,
⟨6437,0x37559d112583e01e00c005d82600ae030,20,0x2ff22e50bca05d503043ce45e68ede320a2df02c098f53200640c6c9972732206408c7f18f8⟩,
⟨6438,0x6eab3a224b07c83841920c005882a4130057,29,0x18d132466208c3f987e324837e06c88e5b22e23e2c947128f31ea5a386c91294006c6400c818d931e583d04c82972732206408c7f18f8⟩,
⟨4467,0x67444960e105882600e2057,72,0x2ce638cc7b28a702cba2f08aa209ee197634003718182189c31086220d3c2f2c0178bab17580b420bbc2e50c7e187664987960f41324a3b28b471727320c64408b985be0b021d3c4c10d7c1b240d586c88ede320a3c28c8118fe31f0361c7810e5b252845c45be042109664e489ca129226f600647c5928e251e209c00c003631ea6400c818d93⟩,
⟨6437,0xd6383c81b40d806b03401920a90500264114087,4,0x294442888011342⟩,
⟨6438,0x7c83d81e80e106c03241520a004c8228110087,4,0x31a43e50a4e14a4⟩,
⟨6439,0xdd5e9bb3a20f307403841b00d006482f81780a9050026411408804382000f807603a8178082016,22,0x7af95f82dd043c428d18de310661e44d98f942d405bfc79e99262e485c8cb961727320463f8c7c0f61⟩,
⟨6440,0x69bb3a224b08003f41f40f307803841b00d005f02f01700b2056029814009904382000f207603a8178082016,19,0x59ccb35051a2ca8598c4f415441c5638a885518ab30c8532472d97242e4e6408c7f18f8⟩,
⟨6438,0xdd5e7444960e106482c40e2057,63,0x60cc97d109f20f027a028d16e832505180c938f611af635e429f0b9914f22e545e00aaa1d523cf4c93172c2e4e5c90b9196a0324a4aa46c911d11b223b78c8118fe31f03c0894a117116f810849c8939227204e50949137b1f164a38947843e096600d8c7a934222e6209c00c19003206364cbfe9917⟩,
⟨2356,0x1babce888c043a1a807c83841b40d806a83001700a9044021c0ae030,7,0x24d0a540d923200640c6c996a0⟩,
⟨6439,0x3757ac8ce887f03c010007d03e01c20d806a82f014009103c01c40d00600248104074030,12,0x188432ec4800bc51c1456a4c801903320a6408c7f18f8⟩,
⟨6440,0x1babd6467442020f8070834412207803881a0074030,11,0x2478b740d0012004ac069e1900320663f8c7c0f6c⟩,
⟨2304,0x1babd6467444001e008083f01f00e106c03541a00c005001e00e20680300124074030,13,0x165d1c5232ecb6c8c422b9e2400c80190331fc63e07810f6c⟩,
⟨2304,0x1babce883e81c20da06c03541900c005e02c81520a004f026412208a044021c0f0071030015c074030,43,0x405c88293d52440511071495ac2dd04cf8850969d2d442400c94192718de24d0c7418de315e62a4c3c9837306646448318fbf212e4b84b500d871b243b78c82990231fc2df0c801342187663e0c818d93⟩,
⟨6439,0x37579d112584001f40f007083681b00d406002f81780ae05602a413209104401e00ae030,40,0x29da56fcb398e2b11e262b8a6498df31786344c6718cd256a3cccb9209e82a8852f0a5a11971f283cbc8e8937b1cb62df07c5843e096663d4c8019031b264d0879d168e1b246408c7f18f8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2304,0x6eaf3a224b07082c40e2057,53,0x920189c27b847896e72dcc3db0c938f3a18e25a3848001b4187664984c10d871b2447446c88ede320463f8c7c0f021cb64a508b88b7c08422b989c893920c7817fc9c8139425244dec00c8f8b251c4a3c4138018087c45cc259803631ea6400c818d93⟩,
⟨6438,0x1ac707903841b40d806b03241520a004c8244114087,2,0xc9292a9⟩,
⟨6439,0x6ea769db2112588c044221d0d403e81f20f207083681b00d606a82f01700b2054825011008703881a0092030,26,0x6818d121930249c48797f01eb43d800cd0c4e2a8839d87ec143a2dce3db0a5692c12b5052a0a5d96a11cb60064c6918de⟩,
⟨6440,0x3536148070834412206802c015c092044,6,0x6020d0017c04ac069e0d93⟩,
⟨6441,0xdeb6eab753b7b10007802f817a08083f01f40f807903c01c20d80680300140080030016808203a,9,0xde0176438a45618f222db23d9c7b015cf⟩,
⟨24,0x33a224b07082c40e2057,85,0x78f1d0839d877487a8259056b099f169d2d4464a4c9417a6300a5ff8bfd17f82fee5ff46308f39170806585e69927038e31e461d992631d06378c579837306860cc8c8906325c2425c765168e2e4e6418c880900268410f88b980191f164e509c8139115cc2df08b8928e251e4a4894a0421104e006072d89821af83648c7a91d126f636447850d871d906414c8118fe31f03b78c8019031b2612cc01b0f02⟩,
⟨406,0x1bd7ce8892c1820b1038815c052005,22,0x2d48e37063601e407c8104253c26086c398f506ac3b78c8019031b266408c7f18f8006c0060bac177f⟩,
⟨2304,0x33a224b0700300130071034815c060029,18,0x37287701766398871b887210e821e06c38ede320463f8c7c085516f86400c818d93⟩,
⟨4467,0xdebec8f3a20d106482440e206802b8104074030014809c04800c,18,0x66a8e65124a1eec3e30895070a32ec9538d3c1b0e3b78c8019031b2663f8c7c17f0⟩,
⟨6441,0x6f5f3a210007c83c81c00da06c032412208703881a00c005702080e8060029,32,0x1cca1e1404009e82ac66344c410fe822e6590c6db0e371af80d58c8118fe31f03fcc7658f091b0e3b78c8019031b2605ac03402b710aa0588bbf8019⟩,
⟨1363,0x34dc24b0a003001300710308104070018,2,0x2a98770⟩,
⟨6442,0x37579d112583e41b40d506482c414009804381c40ae029,61,0x1429288e57c0b2f0e7719763d841c0038507062254c3f89b51fd03db08b99643325236d871b8553071463e856380680a9016040b582b700f0240042a8b7c032c05884c10d7c31ea0d582ff937b1b226408c7f18f800300064bbf9798322e3fcc01b0ecb1e125a806c38ede3200640c6c996a1⟩,
⟨6443,0xd3767444961400700360162098048821c0e2028,11,0x2ecc2e281820b022df09490421104e2608c7a84b3⟩,
⟨6444,0x12583f41f00ec07283701b40d0066832418e0c405f02dc12c091047021c0ce04c01b00a404e009,10,0x65f82052cd40c28879801d00321f587f989ee⟩,
⟨2485,0xdd5e7444960da06a83241620a004c021c0e2057,80,0x31064564108192c20f41a5cb2f15f413d0185c65d924f29e239dc3c388f6198e23407420e8816003d844938933136a2e6453c81810aaa2f006fa992a31ee0074bf817fd0b0c1f581c518fa158e16047f991731c6e154cc8118fe31f001a015b854800f00d589bd85ff31ea05ac42a977f12002df00cb0162003264acbcc00181b22645c01b09821d963c24b500d871dbc6400c818d93⟩,
⟨1364,0x6eaf3a224b06d03541920b104c021c0e2057,34,0xc948f6c1bea15502aa8780136a5a80c8118fe31f015209bd85ff31ea154c03c090013045dfc1ab085516f80658c958018006c364400c9798322e6400c818d93⟩,
⟨406,0xdd5e7444960b104c021c0e2057,31,0x35642aa0db60b0630ec0c4055300f021544800b7c032c64acbcc177f322e26086be0d5c06ac6400c818d931b226408c7f18f8006c3c0800c0019⟩,
⟨276,0x19d1125830416209804381c40ae029,23,0x4502ea076f15cc041094f18f5320a00d800c8e37322000607651906032c6408c7f18f81dbc6400c818d93⟩,
⟨1364,0x1ac8ce885c01a20c904881c40d006102080e8060027,13,0x89511761f1865d892612104a9c69e1900320663f8c7c0bb3⟩,
⟨1365,0x369db210b801c40d00610268104060027,6,0x3e98e71121024646630bb3⟩,
⟨1364,0xdeb6eab3a220910285c01f20d806a832413009104381c40d006102b81040740300138080030009,53,0x9e82acc284ca1483421dd226ac7b297352afa55f897312e8259837807b018d106d20dac338988230fe61f82a890f1217257c02aa164406ac63c8c7a8f0a1b0e2eccb50806800d80064c0597601976155476519061dbc6400c819905320463f8c7c0d93⟩,
⟨276,0xce8892c16209804381c40ae029,49,0xc3b02e81550bc997922f30154c2a4016b056e01e0bf6977c2d1c1b945d9815c0b0621543b80b7c022822200b1088d13043648c7a83560bfe4dec6c89905006c3c0800c8e37322000607651906032c6408c7f18f81dbc6400c818d93⟩,
⟨276,0x67444960b104c021c0e2057,41,0x7171a6214fc4f704b5023817502df00fd2fae5d505d9858127284eecbcb17940ee02df0949192b0842209c08a0e373220065800c98f231ea6400c818d9326f63644c8118fe31f012cc01b0018⟩,
⟨406,0xdeb81a00ae03801800a4040019,10,0x27602b706365dfcbac02ee06ac6400c818d93⟩,
⟨276,0x33a224b05882600e2057,40,0x2ef81b941560bb31d9438dcc831910322e0658098070612000bb84138b7c0b824a4895115a131dc15d47bc0114130463d41ab11d126f63b78c8019031b266414c8118fe31f000d87810018⟩,
⟨1363,0x33a224b07003681b0099048821c10207102b8104060029,31,0x10b483299292d4237d45e00f6c31ea12cc71a1917322021e06c38c3b02e6006471b8ede3200640c6c992e11ab236d86be0e461ab86408c7f18f8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1363,0x19d112583801b40d80600264122087038815c060029,62,0xc1a12d51976418c73b8cc71b1a3a107920f61124e24cc29f0b9914f206045ca8df50d8e45cc0ca8d8e0aa64b846ac8db61af835702ff91d126f63c087658f091c685e60bf817fd111a05ac61d817300d00adc0b1085516f85dfcc8b991010f03b78c8019031b2638dc723190231fc63e06c38019⟩,
⟨1364,0x6d4358e24b07603801b60d806482641020710340110082024,17,0x18cf31b655f89d196430f304d247b08df517822f007b6137b1c68644071b8e46⟩,
⟨1365,0x2000f907a03a01b00d0064828013208a,4,0x31a455f88cd1349⟩,
⟨1411,0xdebe9bb3a20c003e81c4074038018009c04800c,6,0x44a87c5070664885be1798⟩,
⟨1765,0x36479d104001fc0e206802b813408203a018009c04800c,14,0x49987c6198e225448d03851b0e3b78c8019031b265fc0c8b9910⟩,
⟨1798,0x1b50d91e7441d00d806803341920a004c822810e071032015c060029,18,0xc41919821e227a0af887861cee39946c38ede3200640c6c9977f322e64400b10019⟩,
⟨128,0xd91e7441fa0f907903601a80d0050026411408804382000e205702080e8060029,35,0x42807f580801d0e1c1865d86e51ecc5cd42aa96430f300d58c7f0ecb1e1205ac61d817331f001cc03402b702c42154bbf9917322021e076f19003206364c6c38019⟩,
⟨128,0x67444960b104381c40ae029,69,0xf9d2cd4427483c0c9813d027b83c38cc71d10249c4998b99030237d40400f610b0606542aa038a31f445cc56393a415ce567cb4e055300d001cc15b8c3b02d6058843c017310aa22344c118f523a24dec6c88b7c24f43b2c7848e341b0e3b78c8019031b265dfcbf817fd322e644071b8e4600306408c7f18f800323fc408a0036⟩,
⟨906,0xda86c8f5e9ac708003e41e80e806c03241700b104c8250122087,7,0x62047f418d0251055f88328ff1⟩,
⟨1363,0x67444960b104381c40d2057,60,0x1fb05510c1992ab2ada429484b99252004109c7b6038a2d4227dc61d8df5136631c474f8eb0130436488e88d9109662df093d0ecb1e1238d06c38ede2f30645cc880e371fe24d089c9139425244dec9708d591b6c4a504138080006c6400c818d931af8391800c0d5c320463f8c7c0114⟩,
⟨906,0x1b50d7a6b1c4960e807003601aa0c905c02c413209104382040e2041,8,0x7145a846fa8bc01ed838dc72312e1⟩,
⟨1364,0x67444960c9058821c0e2057,56,0x4245510c1b12ab248a3f6484b1097324a4008213838a13ee26cca5189821b2447446c884b316f849e87658f091c68361c76f1798322e644071b8ff1003a00649a1139227284a489bd8d591b6c4a504138080006c6400c818d931af8391808a00181ab86408c7f18f8⟩,
⟨1365,0x1bab07c83d01d00d805d82e015809b04a02040e2041,15,0x533c9c995b231b462dc96498ce1ec255f85e08f6c1e044e449c81394⟩,
⟨128,0x33a224b058821c0e2057,74,0x681891e1930313848795441cee3f60b99943a295a4b04c691834306641988c89126212e109c2aa89f713665a847618df5036830ec2aa055325c235649ca139027244e446db1342251c4a4894a082701003fc400c89821af835708e8937b1b2212cc5be127a006c3b2c7848e341b0e3b78c8019031b265e60bf81917322038dc723011400306408c7f18f8⟩,
⟨436,0xd91e7472ee24b11406601e40d8050026411007102b8104060029,16,0x36342ac0543226e44b41ab177f2ffa645cc880ae831ea6400c818d93⟩,
⟨24,0x19d112582c40e2057,48,0xf38399415b82ca062806d043c0855104e102097098ee30665a3421a8f781eea3dc87bb8f9001005dfcc8b99101c6838dc5be0e4624f417b008a00181304361c6c918f523a24dec6c88ede3200640c6c9990231fc63e02598036⟩,
⟨128,0x33a224b0708304162057,49,0x19f2bba5914ac492a905a030ecbbf8ebb3230645cb47172700343e2c1770ef41dea3bd8acf98ee02084a6494b128708424a8494f12a21304361c6c918f506ac47449bd8d911dbc6400c818d93320a6408c7f18f8096600d800c0e5b⟩,
⟨276,0x37ae23107083541920bc04c024410e07803801a80d205702080c0052019,22,0x1383ba17f81558612031b025a0bb807c8d8731ea0d58c8019031b26058800c8c8425523fccbac177f⟩,
⟨436,0xf407803a01ca0e106c03541a00c90588290128087,10,0xb4e94ce29b44b309691429316e61fc87895f4⟩,
⟨276,0xdd5e74449623108003e41c20d506482c414009804381a40ae029,43,0x38a8c56969d310223c4891170921ea3bc80da12a00b0204504f416b42a8e4ba0a209588020a067c4c10d8731ea364476f190231fc63e000c0e5b16f80200c8019031b264aa47f98036322e3d04b508eb0⟩,
⟨1363,0x24b08c0384142098048815c052005,12,0x1fa0c6c20692830f000d58c7918f53200640c6c984b3⟩,
⟨276,0x3757b22ce8892c1f20e106d032416209804381a40ae029,60,0x196c4fa4774874a30fe0dfc94090fa1c0657c0b2e83ba197644140c9124f112a52fc46f8afb0b6223e87b30f610304363837216e72dcc3db008a182d1bf03ac04c118f50bfe364472d885516f80200c8019031b2605889548ff32f30154cbac1917003200d8b50968e1b246408c7f18f8⟩,
⟨261,0x3757b4ece884001f20f007083601aa0d006483001620a004381c00c005701d00a404e00c,35,0x57c065d8e2611e222e8774970906fe22d473b0ef20f7027a00da16b42a8e4ba0a208105033e26086c38b7c3200640c6c981620032645cb509645320a6408c7f18f8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨261,0x1babd9167444960f907083681920b104c021c0ae029,75,0x6d0973943f1cec276045f131220220dfc92786972a8e22aca5f8617165227a057d85b111f423c47b086e42dce5b980829868309437e0b2298fa1d762b1c95000680fac15202c08586056e05ac03c01142d422608c7a83560bfe4dec6c88ede320a006072d885516f80200c8019031b260588b9392a91fe65dfc2a99758322e006401b168e1b246408c7f18f8⟩,
⟨276,0x33a224b08c03c416209802b8104052005,13,0xfd063616049dd874e25400d58c7918f53200640c6c98036⟩,
⟨1364,0xd6387201e00e807083601aa0c9048821c0e4070,7,0x3bc8afa10f522b844889548ff3⟩,
⟨1366,0x37afb4ecff67442000fd07803841b00d506482c414009104381e40e0068030015c052009,35,0x22e84558cbb29aa57c0ad691591dd243d40e10ef21d083a1cc8f855431b46200c5598ac1c54361c6c99905320463f8c7c12a91fe605b84c1177f00e60064b4e96a2⟩,
⟨1368,0x1e80ec07403941b80d806a8340192088,5,0x1429288e61fc8ae15f4⟩,
⟨261,0xdd5ec8b3a224b07083681920b104c021c0ae029,81,0x21031060c28c8f85581dd241e88098088112a27a034b854511be282030b8e711cec23d87420b001ecc2a282a916e81ed81558c7d0ac72d445a742a405810b0c1f587b0806800f005b853c82d010fa3ad4082968e1304361c6c918f506ac17fc9bd8d911cb6007442a92a91fe65dfcbcc17fd0aa600d877a99051d760450bac191700322df004000181dbc6400c818d932e4e6408c7f18f8⟩,
⟨261,0x6eaf6459d112583841920b104c021c0ae029,12,0x2a81d440829758322e63d45be00803200640c6c98019⟩,
⟨261,0x36459d112583841920b104c021c0ae029,63,0x59dcb8394cc2c6e178487c8f39318a6344c5b8f6c1d0e21d8746188230fe060815d02b7056c6490bcb177c05dc5a38bab17550b024e50acf93910228590494b92a01d943bd0c8301051fe64aa44c10d871b2463d41ab137b1b223b78c82990231fc63e001b001810aa2df004019003206364c0b10019⟩,
⟨1363,0x6f5f3a224b07902c41300570248104052005,15,0x3aec19881142efe5d604c103561dbc6400c818d93320463f8c7c0018⟩,
⟨261,0x1b22ce8892c1c20b104c021c0ae029,27,0x5df0baa82b70228218c77a19170aa60bc461d81052e4e26081ab0ede320463f8c7c001810aa2df004019003206364c0b10019⟩,
⟨261,0xce8892c1c20b104c021c0ae029,13,0x17580228645c77b1910020a00605be00803200640c6c98019⟩,
⟨261,0x67444960e1058826010e057,60,0x32463bc0c6886eb310461fcc3f05e10aa837e0a530c3b1ed80bbc0c1027f2f305d6075d85be01fa645cb4717270b021d3c9ca13bb27223bd077b11712524110494a0827020a00644c10d871b240d58c7918f526f6364476f1905320463f8c7c04b3006c006072d8b7c01006400c818d93⟩,
⟨1366,0x33759771258104042019,5,0x6050b1a16502ff937b⟩,
⟨128,0x33a224b07082c4130057,51,0x27a011e155f00001b9002085560a7c3ac0168029a05585dfcbac0ebb05dc645cb9388271de83bd477b1292254056842df18ee0aea3de07bb8f90020a2df004009821b0e63d41ab11d126f6364476f19003206364cc82990231fc63e001b0018⟩,
⟨260,0x67444960c105882600ae029,22,0x19097580ede1750c8b8e371de83bd808212a1253c63d41ab19003206364cc8118fe31f000d800c0080⟩,
⟨261,0x23006102b8104052019,2,0x2d785d4⟩,
⟨720,0x369d9d1125850025010007f83f41f20f206c030012208703801a40ae04801800a4040008,38,0xb2a92a72cd4457cb3a988128aa6340c6696b42e1243d474386c30fac3a3061202a8056c361c76f0162003218782ff885516f864007f98f412c8a30ecc818d93320a6408c7f18f8⟩,
⟨1411,0x3591a9b12584702000ff07e83e41e40e806d03601aa0d106482c41300910308104030005,19,0x61108fa1560278c4ef4aa205512caa0528b350cbb25504a9c906128831e463d4c801903⟩,
⟨1457,0x3591a9b08e04001fa0f907403941b00d506803241300880308104030005,18,0x2a8814a278c32ec96612d525d055f8c68988230fe4570afa18f231ea6400c8196a1⟩,
⟨1411,0x1b22ce8892c23810007f83f41f20f006d0324162098043815c082018,30,0xc6898822d68457cb8490f51de416c42c196451b0e3644c8280191c6e020075d80181dbc6400c818d932e4e5a386c9190231fc63e07f98036⟩,
⟨340,0x1babd9167444960b104c021c0ae029,37,0xeb51768160c7b30f61176c2ed47b60552020a30ec0aa01140aa65e60bb29758322e2608c7a8ede320a006000c885516f85c9c3b80e3701006408c7f18f802086400c818d93⟩,
⟨288,0xd9167444960b104c021c0ae029,50,0x1680f651ec02ed85da8f6c0304048015b97962ef8175017717562eaa5d602c08f4102284a80765015c1de864180aa07701c6e5c9c4c118f506ac364476f0f0a320463f8c7c0d87006c0060040088d02c4006442a8b7c02086400c818d93⟩,
⟨260,0x67444960b104c021c0ae029,13,0x17580228645c77b191002402df008219003206364c00c0019⟩,
⟨260,0x33a224b058826010e057,56,0x30d02760ab0154721983b147780f6c0a8627a061d8931030412d42cf85a12f305d602ea05be01fa645c71b97270b021d3c9c8139227763bd077b0b7c2524110494a0421104e041000c89821b0e63c8c7a937b1b223b78c8019031b266408c7f18f8096600d800c0080⟩,
⟨128,0x19d112582c4130057,28,0x2eb00414c8b8e37104e3bd077b0b7c25244a8095115a131dc15d47bc0104010063d4c8019031b2647449bd990231fc63e001b0018⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨260,0x3757b22ce8892c1e00e1058821c0ae029,50,0x7420a8a1d4c3db0b51169d32323d8453c887d1d6a1b1c970968e0e0e4aa461d83311d7626086c38d9206ac47449bd8d911dbc641400c085516f849e8b93990231fc63e00b100192efe5ff4c8b8e5b087c0200259803631ea6400c818d93⟩,
⟨276,0x3c81e20e106d03601aa0d006482b014009c04c8244114087,16,0x30fe456496915f0242a441483f1018225a4670c10982d3070417c7f892e1⟩,
⟨260,0x1babd9167444960e1058821c0ae029,38,0x83316e319063ac00ba0c3b02284b84b47159f27764a5c95212a0020810f84c10d9231ea47449bd8d9109662df093d0080006c6400c818d93111a5c9cc8118fe31f00064bbf9917⟩,
⟨288,0x4001f20f207403601aa0c90588264122087,13,0x115f20fc6204892928831a03f70833157e1fe24b849a496a1⟩,
⟨340,0xdebed3b3a20f907b81c00d2057026812007403801800a4010005,20,0x12a00c83dc15671d18309015402b61b0e3b78c8019031b266414c8118fe31f00588bbf8f41⟩,
⟨348,0x37ae21410682000fe07c03c01d80e006a03481900c2057027812008203a01c0090042014,10,0x4c704d014101ca45838d561848361c6ae1811⟩,
⟨340,0x1bd7da7674443a21410688101f20f704001fc0f807003481840ae04f026812008203a01800a4042005,21,0x8e5142622544f403812acc39e8743815c00d801a00aa0ede3200640c6c9885502c460447a08f26⟩,
⟨348,0xa7043819c06702f014009e0290138078020006,5,0x1ed07aa1eec3e987d1⟩,
⟨340,0xdebed3b3a221d07c83dc19c08003f81f00e006102b814009a04802080e8060029010806c020005,35,0xe0445d07b82ace3a30738815c00d01e1015b81542e845d64bae975b2eb8180434e0d7c3200640cc82990210aa00740b1177f2f7a0528bb28d0a1a00364cc7f18f8⟩,
⟨340,0x37579d112583e41e40f007003681aa0b104381840ae029,60,0xc881a6831101541ec83d98ae6814a2e6632ecab698e630664aa09538d3c23223f0885286c7032a36387b601202c8a5a849a498f50bfe47449bd8d91320a12cc446885500323fc4bb2979818760cc475d80182efe645cc8118fe1dbc2df093d003606ac64004c118f83206364c9708080⟩,
⟨348,0x6c8b58e17807c03c00e006a030815c082029,10,0x5518bb410fa3ad46c38d7c320a215475d9727⟩,
⟨340,0x3757b22ce8892c1e00da058821c0ae029,21,0x1542d1c3648b93815c1c6e0410bfe991716f849e8040003600306408c7f18f81dbc6400c818d93⟩,
⟨340,0x1babd9167444960f0058821c0ae029,57,0x2d0056e01a01c418da319c55f8b988f661ec263e85db0bb51ed82b1c373062427404e90573959f02a859149a4815c18760cc475d898231ea0d582ff937b1b223b78c82801810aa2df093d0080006c6400c818d932e4e058800c977f2f305ff4c8b8e3702086408c7f18f8⟩,
⟨386,0x4001f20f207883601aa0c90588264122087,2,0x90163e⟩,
⟨720,0x6eaf539a6d07d03e41e40f106c03541780b205882641220870308104052020,30,0xad894341ec263689628bb5319c6348213957e20cc3ac00ba0c3b03045a84371134913046400259927a111a215400c977f2f30645c94b92e1⟩,
⟨1362,0x11883601a00a004c8244118087,6,0x80c1105225a3fc4c1c182d⟩,
⟨334,0xdd5e7444960f807a03601aa0c906002f016c0a104c81c00c205701800a4040005,8,0x29c27a0aa2085516f86400c818d93⟩,
⟨1363,0x8c41b00c905b826412808a,2,0x8c99344⟩,
⟨334,0xdd5e7444960f807903c41b40d806a83401920c005e02b0138099048821c0e006102b80c0052020,23,0x48549650f6c0aa40538b510f61176a1b404f405533042417c8e8937b16f86400c818d9300325e60c8b92e1⟩,
⟨260,0xdd5ec8b3a224b058821c0ae029,39,0x5d07578c3b029c0b40b47073b27284e40acf93bb27224a5c95212a002a838dc082177f322e26086c918f526f6364400c0b7c24f4020001b19003206364c4469727320463f8c7c0019⟩,
⟨334,0xda767444960f907903c41aa0c9058821c0ae029,59,0x1f483c2850e2ef65e187388a08147a5e50bc90e871eca109c0ca854328685c807b61125258a060836396a126922608c828f0a320463f8c7c0d870966223442a8b7c24f43fc40b1001925484a5c5731391272060e04f4055320be567c950003625c202006c891d126f66400c818d93⟩,
⟨276,0x66e84960f207883841b40d806a83401920ac04e0264122087,5,0x114087c47449bd84b3⟩,
⟨334,0xd9167444960c9058821c0ae029,46,0xbfc9794147c2ed04988d9f1c6e045043b0f39029c27a02a9905f130435f0c7a91d126f63644c828b7c24f45c9c76519061dbc4a9094b93bb25c25a38acf92a01de8041000c00363200640c6c98d92320463f8c7c0080⟩,
⟨340,0x337424b07c83c41d00e106a826410e010,4,0x20cc5b8c21f12e1⟩,
⟨340,0x6f5b69db22d4d892c2c01480a003e41e20d806002ec132087034015c09204101c00c0020008,38,0x7b2954f31be2ed86801544319a109c6218c4a2afc419802e070518b81cec71b81542e205a849a48d7c31ea6400c818d93320a3c286c3801927244e509bd92e12d1c567c6c91902⟩,
⟨260,0x6c8b3a224b058821c0ae029,57,0x43e018a5b9071b8ba11710318479c81542ff45e50bd397d72ef85decbbe977f035c218c1788c3b029c5a389ca159f27222b9895212a01d943bd0c830104003226086be0d9231ea0d589bd8d911dbc6414c8118fe31f012cc00c088d10aa2df093d0080006c6400c818d93⟩,
⟨260,0x36459d112582c40ae029,42,0xae13491c6e44d8239916e18760cc4bfe977f322e3aec77a12a02b4263b8c1984351ef03dd47b90f7702085c9c4c118f506ac47449bd8ede320463f8c7c04b300302df093d0080006c6400c818d93⟩,
⟨334,0x1bab07c83c41b40d806a8324162099048821c082038,10,0x3c006e221440608b50098224f44a909a4963e⟩,
⟨340,0x92c1f20f107083681b00d006482640ae010,13,0x119a2aea5b8c21f0d9231ea6400c818d9323a24dec9a4963e⟩,
⟨334,0x33a224b07c82c40ae029,60,0x2cc84ea8ad913932e623d845da84272334636cc508f2f2ad81b8839d8db602a85a440a7163e26923d046be0d9223a23644c8118fe096621549521798322e64409c893bb2b3e4e50950137b187605cc00c8f8b252e4a6877b001831ea2df093d0080006c041076f1900130463e0c818d93⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨276,0xd91e7444960da06c03541a00ac04e026412208703c81c00c005702080e8060029,49,0xcbb11744d38732988106fe22d43c38faf0f7027a07658db60aa6417c7590f0902284b84b500d7c31ea47449bd990231fc3bd87f88c3b02e663e00b70f6114f25ff403402b710f83b78c8019031b26361c42a977f322e64400b10019⟩,
⟨340,0x1b2307903681b00d4064828013209104381c00d4057,12,0x20fc448c896988130705a2c82f8eb21b0e364877b0ff1⟩,
⟨386,0x6eac2000f307083601a00cd05e02800f8060,6,0xc570e2a31ba598c7af8f61⟩,
⟨405,0x4620d806803301580a004e0264122087,3,0x48542a91821⟩,
⟨260,0x19d112582c40ae029,64,0x2a504570ad915f831bc620cc3c819503045c8cb7f81542dc810f86db169102283d8453c893110f83ce80a70c3b02e63fc400c8f8b2728567c9dd939115cc5ff4bcc129725344a9095019171dec644008208551304361c6be0d9231ea4dec6c88ede320463f8c7c04b300302df093d0080006c6400c818d93⟩,
⟨276,0xd63892c1e40e106d03601920a904c824410e057,10,0xc93043e1b2463d4c8019031b2647449bd84b3⟩,
⟨276,0x19d11258324162057,43,0x4807b60ef00dde24c439d0e37022852984c10d871b2264145be127a01004a487c5928e251e63d4b470d9225283aecb938ef61dbc5e60c8b8ef40882209c08204b3006c6400c818d93320463f8c7c0018⟩,
⟨334,0xce8892c1e00da06c0300152099044021c0e006002b8124060010,30,0x49a18331de044988c881b3212e10f871b8d8731ea47449bd8b7c26843bd000c8ebb2e4e3b78c8019031b264b84b470ef61b246408c7f18f8⟩,
⟨24,0xce8892c162057,57,0x14cf2b644e4c96498da316e63387b0957e176a3db037796a11de23bc0498873a029c30ec08a179825c2645cb470f8b27284e409c88ef41dec4d088b8928e251e4a482209294104e04105be127a010000602598036320463f8c7c09821b0e3648c7a99003206364c9bd8d91⟩,
⟨54,0x1baad916740496211104836019207103481980ae0300148080022008,39,0xf74680009a2c4234f085c96a12d1c32ecc8118fe0cb61914770003c1e7239885f3888510e403046c38d5c1b24364cb660f78096832100b1001a31dc63bcc7891d126f65e68ba40eb0⟩,
⟨54,0xd9167404960f006c03240ae0300148080032011,27,0x3b707840ebe1dea00d809680782ef8645cbaa97532eb00c6c6c380f9003463b8c7798f123a24dec25a02eb06ac6400c818d93⟩,
⟨128,0x6b235379d012584401c20d106480c0032011,10,0x65d80a82c4434f000d18ee31de63c48e8937b⟩,
⟨260,0x6eaf4dd9d012583e41e40e106c03541a00c906082e016207103000d8050011,29,0x4b01240564877f95621c486358c6698aa2dd85ba4b1d96391d60067ca0887ea2bba2608b6615a21ef063b8c7798f123a24dec4f716a1⟩,
⟨168,0xce8092c22007102680c0032011,8,0x94e02a000d18ee31de63c48e8937b⟩,
⟨260,0x1bab12583e41e40e106a832416209804801c40ae028,42,0xab509ca13d843a8a520b7d16920410b508d923200640c6c896cc1ef0028c55b85b80dfa020065d80a82e962608c7f07ed014a5d60c8b801a31dc47449bd85860ef610f0c7798f115d2568800c0d93⟩,
⟨276,0x33a026612584401f409003880c0040008,9,0x4b000940068c7711d126f610f0c7798f1⟩,
⟨334,0xdd5e6883920fb07083681b00d506803241820ba050021c0c0011,6,0xac915de2bbe634c258987e⟩,
⟨340,0x1babcff092c2000fb07083681b00d506803341920c105d02e016e0b105402800e206002000a0022005,15,0x2db0a6e15530fc4564806c18d330e63d84c5518af323838a8c8b965d⟩,
⟨334,0x1babdbe69bb3a024b07d83841b00d506803341920c105c02c40e206002000d8050011,34,0x49484af1ec23d98c8d95de2bbe3db00aa14a61d6043e80a70eca28221fa840389822d9863e856395a215d23de000d18ee31de63c48e8937b09685fc0c8b89ee⟩,
⟨334,0x6eaf645ac7125832416209804801c40ae028,62,0x96912e628944510c2e187f1fcc43e8a5310cc1d9427b076f8ffb16fa2d240a701141e0c041065d80a8010063f84f70e370fda16fc2dc0ab70146029437e97582e96645c4c10d871b222ba4ad10f78003463b88e8937b0ef612d0175843c31de0d58c8019031b261618c7897272d1c3648b660018⟩,
⟨340,0x6eab58e24b07c83c81c20d5064830416209804801c40ae028,70,0xa148e7629b450ec0e50c010fc4008c1bd07a11550335c37e8f602ea8500cba397462e9646b4c6d008d0100633cc6718cd30e632ec0cf957e2ae843e4aee95892d4220b84c10d921b225b30c7d0f7801f20068c7711d126f649b03bd84b405d610f0c7783560b0c63c472d94111d94201c5638ae93200640c6c9990631fc20b0ad10018⟩,
⟨340,0x3755ac712583c81c20d5064830416209804801c40ae028,41,0xf6015106470bfd8a862eac5d600520cbb0baa16fc0540ea01e7206000aa18fe282220b040389821b222b1cad10ae93200640c6c9801a31dc47449bd858624d81dec25a043c31de63c400c0e5b⟩,
⟨430,0x1bd7dd56b1c4960f907a03c81e00e1064830016209804801c40ae028,37,0x156a2046272865d89ec31fc2df43f685c10b702adc05286fd01505d60ba589821b246400c818d931b222ba4b6615a21ef00068c7711d126f616183bd843c31de63c400c082e⟩,
⟨435,0x1bd6da76a6f47c24b07c83d01e40e807083441920b10548260120057,48,0x2dcc56107aa0fd72ad439d84e51629039427b04f700230b8016e03d086fd2ea80234ba3966a19760200b12162213043644b6600f9003449b03bd84b405d610f01ab19003206364c2c30ffb1ef063b8c7798f1003047449bd9494⟩,
⟨720,0x3755ac70e403a01b00d50680324110087,5,0x16f221ea57d08af90f1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨435,0xdeb6eab58e24b07c83c81c20d506482c4130090038815c080028,55,0x5d50ba380a4022816e0ac909ec2a885b9cb730fd82af252b4c6898d3310461fcc3f02d030b83f980d98eca1dbe52507fd98fe16fa2d243f689821b222ba4b6615a21ef00068c7711d126f61dec175843c31de0d58c8019031b261618c788018320c055041716a1⟩,
⟨430,0xd916b1c4960f907803841920b104c02400e2057,41,0xf6017823ffc370882931fc32ec87c86e301505e58ba417562eaa16f805281b3035c5a846c98f78003463b88e8937b24d805500a7168e1b245b30b938036087863bc3bd858631e200606c88982⟩,
⟨340,0x1b22d63892c1f00e106482c4130090038815c080028,66,0x45865b04c04ef8c5696a21eca62047b00efb1ed843c454414a6151c5974af80ea01d9432ec0400edf31fc2df45a487ed1af8364457495a21ef049b017583563200640c6c999061cb60550b470d922d985c9c054018013041754bac17fb2eac02902df8f39029c12d03bd8586003463b88e8937b087863bcc788018⟩,
⟨340,0x6c8b58e24b07803841920b104c02400e2057,34,0x4f704af1d9e1b444958b94179a0550bfd97962fda5d58baa80a40baa16fc79c81ae003463b88e8937b09685c9c0a70036087863bc3bd858631e200606c88982⟩,
⟨430,0x37af9d012581c40c20570180080032011,9,0xa32eb05d2c00d18ee31de63c48e8937b⟩,
⟨435,0x674049611903501840a00300100044014008,16,0x1700ce4322808c0116097cba417552ea42ba400d18ee31de63c48e8937b⟩,
⟨608,0x1baad63892c1f20f207403801820b104c02400e206102c015c090028,61,0x16f2137e3a1cc340f6517ce558072186750e201c5c9f002630078022cbeb179a0a7e150c34c86450fd45d20ba30aa804e60c7c13d811b01461bf40d99589100e35706c896cc158e56885748f7801f20068c7711d126f649b017583563200640c6c984aa035c10f0c77877b0b0c63c400c0982⟩,
⟨1139,0x12583e41e80f207403801920c0058826012007103081600ae040,40,0x1eca390cab5071713945f5829f89ec2e9009cc08d80a303663b7ca4a0b7d16923644b660f7801f20068c7711d126f649b017583563200640c6c984aa035c10f0c77877b0b0c63c400c0982⟩,
⟨608,0xdd56b1c4960f907903801aa0c9058826012007103081600ae028,27,0x12c8bf681b32eaa029423982602d4220b84c1001a31dc47449bd877b05d60d58c8019031b26161864204aa087863bcc788018⟩,
⟨163,0x3645ac712583c01920b104c02400e2057,38,0x49517ed03665d540518f390300098025505e41c6e05500a7168e2e4e364800d18ee23a24dec25a02eb06ac6400c818d931b7a35f0b660036087863bc3bd858631e200606c88982⟩,
⟨163,0x1b2212583c01920b104c02400e2057,68,0x31a25a3061d157e21725510b98882e0cb612bc69e0cbd15823d8079c85c60216012c0540bc217822f005d98f6c2f2c5d20bff19170d885d58baa97522eb052542df00a510521fb4c7f1902014635f06c90ae92d9856887bc001a31dc47449bd926c09680bac1ab19003206364c6420036087863bc3bd858631e200606c88982⟩,
⟨334,0x1b7ed90e9033a024b07c83c01c20d806a83401920c105c02c40e0028,13,0x1645033e3b00aee9411100e3de0c7718ef31e247449bd8e5b⟩,
⟨128,0x3645ac712583c01c20c90588260120057,54,0x7790fd72ace61704e50fe613d83bc47fd8b7d0b82053804016a131fc3bc03f685bf0b702adc05286fd2eb05d2cc8b8f091de85a38b938d871b245b3056395a215d26400c818d931ef00068c7711d126f612d001b043c31de1dec2c318f1003036444c100a3⟩,
⟨334,0x34d824b07802c40e00570140080032011,16,0x2eb0645c0528ebe0fda3b8057495a2003463b8c7798f1003047449bd84b4⟩,
⟨54,0xd91092c1e00c90588260120057,78,0x7ec09ec1ff652b45be85c131a26170ac7988230fc620c87896451d763b3c6950c011a0612b869e0369004e097812f96a101163bc032285bf155027b813d80a50dfa0c7c08f17652eb05d2c2f20e37322e020077a168e2e4e6408c7f014e014600d84c10d871b243644ad10f7801f20068c7711d126f61dec25a02eb087863bc1ab19003206364c2c318f11b7a35f0b660018⟩,
⟨128,0x1b2106401c40ae0300148080032005,15,0x30f84440c7b00f05df0c8b97552eb00c6c44683563200640c6c980f9⟩,
⟨163,0x1bd7125832016207102b8080032011,31,0x9c429e809604e6097c2e504a118761fb405297a92eb05d2c57495a201f20bac1ab19003206364c04004b4003463b8c7798f1003047449bd8982⟩,
⟨340,0x6b1c496118078032016207102b8080032011,39,0x2df44038edf18f20b9cbd2974704be022c32285230a7a09cc2e504a118761fb40528ac72b442ba407c82eb06ac6400c818d93010012d000d18ee31de63c400c11d126f62608c8b80a3⟩,
⟨435,0x1baad63892c2320f006402c40e205702000a0032011,24,0x16fa201c76f805d0942176861d87ed1af82b1cad10ae9003463b8c7798f1003047449bd82eb06ac6400c818d93⟩,
⟨93,0x1baad63e9b449611907803200e2057026010406002000f8064022005,39,0x7f04cd89ee1826165c64e027107ce3b3c74a08e81a06025804d805d016e098825085da1876361c6be0d5c0bfe007417583563200640c6c9808009685d48bd317482eaa5e58bab05be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨93,0x1b22d63892c1e00b104c02400e2057,73,0x15ad2782636865d98ce29b42c0c61e96a11eb23d804560597011812845e68bc217823db0796149531f200dc042870900961b1041498ea00ba196c32280460b7c2f7c0d980a82f2c5d20b9f97562eaa5d480aa168e2e4e36482ff8d9115d25b3093602eb06ac6400c818d93010012d000d18ee23a24dec4c11917014600d821e18ef0ef61618c788018⟩,
⟨93,0xd91092c1e00b104c02400e2057,31,0x12c0ad84a10fda30f4c7f190200ba02004c10d871af82ba4ad1001a31dc47449bd877b09680bac21e18ef06ac6400c818d930b0c63c400c0036⟩,
⟨340,0x1baad9083c00e4070,4,0x1db83c2075f0ef5⟩,
⟨54,0x6c884960f00588260120057,77,0xdfa28221fa02e094ab319e62b07198e761ea64fa46f001c61a7838dc75d8369004e097c0cf0ecf01161a0480d0c9c197c1a643228d001a06148c06202731de05c9c01a85ca320430ecc7f09ee029c16fc2dc07a115500c6c37e97652eb05d2cc8b815400ba00d84c10d871b2256887bc00f9003463b88e8937b0ef612d0175843c31de0d58c8019031b261618c788018⟩,
⟨93,0x1b2312583841820b104c02400e2057,40,0x31a25a30aab01041b243644b6616432e4a04504f7174b05d6260879d05bf014610f03f5031b06ac03e400d18ee31de16e037e9758322e64403bd91d126f61618c7899003206364cad10018⟩,
⟨260,0xd646a6f3a024b088034419a0c90180080022008,14,0x32283dd0116340012f809b2c4234f000d18ee31de63c48e8937b⟩,
⟨93,0xd91892c1820b104c02400e2057,52,0x1ab257c06db10f100ba563c6be0d5c1b225b307bc01ae3204590cb92811413dc16e079d05bf0dfa041065d80a831fc1fb4052831b2eb003e400d18ee23a24dec57495a201465d2cc8b991005d60d58c8019030b0c10f0c7798f10ef600606c98982⟩,
⟨54,0x4960f00588260120057,59,0x43d48af96f030fc3f5c4da185c30d03f984f60ffb16fa170402e81042c865c9465d811431fc3ce84f707ed0b7e16e055b80a506361bf405400a32eb05d2cc8b8ef6322000d8175843c0ef626081ab19003206364c6c88ae92d9856887bc00f90b0c0068c7718ef31e200608e8937b⟩,
⟨93,0x33a024b1188304162091,3,0x530894c9296⟩,
⟨163,0x6eaf3a024b0a504041f20e106601c40b405002680c0042019,13,0x399074e335c33b0c8a0c8a3d8448c05962dcc17fcbdb1917⟩,
⟨163,0x1babda86c8449623107803841aa0cc06482c413007102b814009a029,67,0x4c249d80210221c620092788c322be234c44f90f5025239b44f601b42a8e4ba0a20819f014635f06c90d91003a3fcc7bc07800ee63ac03eb02a802c40bb82d712a930645a8443b97ac1cc23b7c5be805d006c1d4818d975801f221c803c03563200640c6c98d87025a5dfcc8b858613040068c7718ef31e200608e8937b⟩,
⟨163,0xdd5ed4364224b11883c01c20d506482c413007102b814009a029,52,0x12303400abf12e827d26344969137c310461fc94090fa1c06028c6c896cc2b443fcc7bc07800ee63ac0c1f18fe0b565a8443b8edf16fa017401b075206365d6007c8d8700f05dfcc8b8982003463b8c7791d126f61618c78801806ac6400c818d93⟩,
⟨334,0x1a9bcd108101e80d806a832412206402b813004802100d8050010005,11,0x196c1d39281004232ec5f38d5c1b2632103c01799⟩,
⟨163,0x6eaf645ac712583c01920b104c01c40ae029,71,0x33dcb2414f317e65308013988f310848681dd187e220a417887990171a003304051814e2d42397c76588771dbe63f85be85ab00ba60b49548f091bf038dcb471727320a361c6c905ff1b225b307f98f78006c0bb80b1012d0f001d483b9831b2eb003e4758087200f05dfcc8b8982003463b8c7791d126f61618c78801806ac6400c818d93⟩,
⟨163,0x3757b2212583c01920b104c01c40ae029,24,0x16f04a7cc7f190201461d4818d9758322e0d58c8019031b26568807c8586003463b8c7798f1003047449bd8036⟩,
⟨334,0x36f9b22d63e9bb3a024b06482c41220710348180080029,16,0x16fa3b7c02e8eca1bf0222075816cc1fe63de0c7718ef31e247449bd9905⟩,
⟨347,0x6eab645ac712584a41920c1058828012207103401800ae038,24,0x1e722a24b220e241bf062bc02e8d911fe63de0c7718ef31e247449bd99051e14361cb470d922d9800609548e37⟩,
⟨430,0x6f5b75217008083e41c2071034019c0a0030,5,0xe951eca249cb738f6c⟩,
⟨430,0x1bd6dd4ed3b64217007c83c01d00e106c03541a00c9058828010e07103401900c0050,9,0x1b425d051040cf81ae1cec39c44c116a1⟩,
⟨435,0x4121800b801e00e206803281800a004d02000c0048005,8,0x165e3ba874289250f1e246466a81ca⟩,
⟨430,0xdeb6eab753b4ed646b1f53623110486002e00f907803a01c20da06c03541920ba058828013609104381c40d00600280100048005,26,0xa35957d04284ba09be12d22502380c65d81b321ea5bc874381ae13040074c8292a9307c61fcc68988232483fcc7a096a1⟩,
⟨435,0x6b235379d012588c44121ce0e503401920b105002440e20510268090028008,23,0x33dcb2414f317e65308011121a0774441487990171a003304b66001a1fe63de0c7718ef31e247449bd982d⟩,
⟨430,0x6f5b755ba9da76b2358fa9bce8092c4622090c005c02a00f907803a01c20d806a83241620a004881c40d00600200090028008,39,0x3ba465b093327d23db09be0d081c144a04b2e95f01c0610bc65d81b3035c5a844c116cc2b4400682598c84255260f8c3f9884311e61f8c56988132483fcc7bc18ee31de63c48e8937b⟩,
⟨430,0x1baad916b1f53624b07803a01920b105002440e206002b8100052019,53,0xe2a1ed85a740960a890baa3ce40d718ad310264906fc0d9101f23fcc7bc02ee02c464147850d872d1c3648b6612a91c6e5dfcbbd17c22efa5fb0c09977b1d943b7c5be815b00f0260800d18ee31de63c48e8937b06ac053800c05ae3200640c6c99906⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨300,0x6c8b58e24b0780324162098038815c052021,62,0xc25122d315e404c7b28e2a0a861a644f60efb1ed85a7403b0043052a04b054485d51e7259100d70edf31fc2df42d5815b2eac5df4bbf8078029c4aa471b87730ea41e004c10d911ef00068c7718ef23a24dec01b05ae05dc0d58c8019031b261618c7899051e14361cb470d922d980060c8300a3⟩,
⟨334,0x1bd6dd56ea7645ac7d37674049614007083601aa0c905882440e206901c00dc052020,26,0xb4e8f601c542f04c5686d10dc662040a7192425524a3472d89821fe63de0c7718ef31e247449bd99061d603ce44429905⟩,
⟨163,0x3645ac712583c01920b104c01c40ae029,50,0x76b9299252c2df44850e37029c080c76f8e6210e40aa009680782f2c5fb4bbe17732eac5d54ba91758063604b0b470f0a1304361c6c90d912d98007407c80360b5c0bb81ab19003206364c2c30162003463b8c7798f1003047449bd80a3⟩,
⟨163,0x1b2212583c01920b104c01c40ae029,32,0xf05df0439175505740c6c5bc05ab253e3b80c7f19020146058817709821b0e0d58c8019031b26568807c8586003463b8c7798f1003047449bd8036⟩,
⟨300,0x69bb4819d00588244080028,3,0x107c5a704b3⟩,
⟨334,0xdd5eb235379fe08003f41c20d806a83401920b105402800e206002080a004800c,11,0x56b4c6d14d529b462ac3f10e2a02a02608b51169d⟩,
⟨336,0x6eaf3a024b08083f41c20c002080c0040019,9,0x6450d663d982c786e92dd03db0bcc1917⟩,
⟨334,0xdd5eb233a024b07083601aa0c905882440e2028012008003200c,25,0x43a315e053871501502d3a4aa49468e5b23a24decc7d18fe103a1b742df012c158e5688574842109666400c818982⟩,
⟨347,0x6eaf64424b06482c412207102b80a0040019,38,0x8885a20bc838dc0a7006800de09fcbac19171b223de007c801a31dc63bcc7891d126f636f46be042109665a38c8118fe103a3648b6605be02582b1cad10ae900306400c818d93⟩,
⟨430,0xdd4878033411908003841b40d806a83401800ba050026c0e206002080e0060020,9,0x13f11dfc1b789be169d278a38ac7151758⟩,
⟨430,0x3755ba9d9169bb3a024b08c83a01c20d806a832416209103880a0040019,41,0x6450d400d002c786e90dae3db00d70805315a10e8c1f18811bf064904c103562d983fcc7bc18ee31de63c48e8937b084212ccc8118fe103a16f80960ac72b442ba472d928d25525d4cbcb1756⟩,
⟨430,0xd91092c2320e106482c412207102b80a0040019,32,0x16002e643738f39105c3ac00d717fb2f2c5d584c10d91084212ccc828f0a1b0e5a38c8118fe103a3648b66012c158e568857480183200640c6c9815b⟩,
⟨435,0x19a208e03841ba0d5020808002800c,5,0x3690ce2196c9e28de0⟩,
⟨608,0x1bd7dd4e7404961e007c83841b00d50680300140041018008003200c,23,0x1acc7ad064515f6163c37486d72dce5b987b60e2a03665e60bb280f9003463b8c7798f123a24dec2df0e5b⟩,
⟨661,0x37adbaadd4eb235379a20f004001f20e106d03601aa0d006483001400870388180082030010006402800c,10,0x5e083601ec0196cb4e93c5197638a887c9902⟩,
⟨1139,0x5f823c11808702000fe07102f015c08202000f8064020005,10,0xf80b0607802c506bd86b3021c148c00e85be⟩,
⟨661,0x6ea84961e00e6072832011807c83841aa0c905882a012207102b80a0040019,69,0x37c1dd21f8865a921a2be059308828cbb27d2404c1b006990c8a11cc6f38e2903662becbb0173f2ecc602c7b28f602f2a5e4cbc916e72dcc1b8c7b6029504c026086c896cc31f43fcc7bc042109663c28c8118fe103a361c72d928d255201bc034027f0b7c04b056395a215d26400c818d9301f20068c7718ef31e200608e8937b⟩,
⟨661,0x1b2212583c01d00e106482c412207102b80a0040019,52,0x2f2e14b4bfe04b5172817545e68f39052a2014c56988a310810e8c16988130fe61f86fc19241304364407c801a09663fcc7bc18ee31de63c48e8937b320a5c9cb47190231fc20746c916cc0b7c04b056395a215d20060c8019031b26056c72d81ae⟩,
⟨430,0xd91092c1e00e106482c412207102b80a0040019,37,0x17f92f2814ec29684b50baa2f3479c882e1d600a540d7098201f20068c7718ef31e247449bd8dbd1af85b30c82990231fc20742df012c158e568857480183200640c6c9815b⟩,
⟨264,0x6ea849611807903c01c00d506482c413007103081600ae028,73,0x10d00fd05bc8108043a1d0e620c6aa1159172843cc7678d001a5c341c309836b2be04a9cbeb97f92ec032ec26897962f285e4c08410130ce214b429f85430d32191425a83b2063e05306ae03560bfe364400e80f9003412cc7f98f7831dc63bc8e8937b320463f840e85be13dc166c5d989820b0c63c43a9012c006c2b1cad10ae93200640c6c98018⟩,
⟨163,0xd91092c1e00c905882600e2057,44,0xc3619142ce06e90b1e3d90bcb06de2eac04205d985e41c6e06b80ad85be0ea404b0b4717271e146408c7f081d0842028c4c10d871b2417fc56395a215d26400c818d930b0c63c425980361b7a35f0b660018⟩,
⟨264,0x34d80ba0588244042019,2,0x2d5929f⟩,
⟨347,0xe507083601aa0d006783341880b1050027c13609604882380c004c,11,0x4e3c9178cb231146128c5598aa315e38a4b2e93e9⟩,
⟨307,0x364424b06402c4130091038815c052021,66,0x71b815b1cec3b287678c9c038c30048098cbb1a00340c01109ee0d3231086220d3c0a860ec809c0279026603f8c8317a72eac645cbbe977a0b7801e0b4719050b942190c810c3b31fc04203b987520f0026086c90d912d9856887bc00f9111a16b817703563200640c6c9858602c40068c7718ef31e200608e8937b⟩,
⟨128,0x1b22125832016209804881c40ae029,25,0x7810e45df015a175501000c6c099816205dc16b84c103563200640c6c980f90b0c0068c7718ef31e200608e8937b⟩,
⟨307,0x34dda4005882440d6028,4,0x1132201447408c0⟩,
⟨347,0x1bd6dd489f84961f807c83d01c20d804081c4098041,7,0x551065f95621eca3d805e10bc1⟩,
⟨430,0xce8092c41214006002000d4041018008003200a,7,0x1a801a006450dd21b5c2c785be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨128,0x6c884960f005882600e2057,68,0x315c6344705015b251a17187b60c48035c340cb508cbb18883ce4c90805e17283b2863c8133320c5fecbcb17a6322e5a38b938f0a320a5d58baa97532eb01728177990202461d4861d98fe025820742108080014626086c38d7c1b240d586c896cc158e568857499003206364c00d18ee31de47449bd858631e200602598036⟩,
⟨163,0xd91892c16209804881c40ae029,27,0x3b5c94c929616fa1d4876f831b00f226086c383563200640c6c980f90b0c0068c7718ef31e200608e8937b2eb05dfcc8b9910⟩,
⟨661,0x10007e83e41d00e106e03681b00d606a0340140060,5,0x17252d105ac8c550e2a⟩,
⟨864,0x19a208e03f41c20dd020808002800c,5,0x3690ce2196c9e68de0⟩,
⟨661,0x364610007e83e41c20dc06d03601ac0d40680324140060,10,0xad795882e4a55b0b21829531586368c558e2a⟩,
⟨1139,0x6c8c1e0079035015c082019,3,0x175453c05be⟩,
⟨334,0x364624b07c83841920b104881c40ae028012008003200c,33,0x29506c005380a812a9251a396c6c90d912d9803e400d18ee31de63c48e8937b2eca645c36e99100b7c04b056395a215d2006021084b33200640c6c98982⟩,
⟨273,0xdebe7401c00c005401c40c20570140080032005,2,0x2ea0111⟩,
⟨273,0x6f5c4960e006002c40e205702080a0040019,13,0x1110b4417146c895a21ef00068c7718ef31e200608e8937b⟩,
⟨128,0x4960f005882600e2057,37,0xc3b029c0bbc0888f3a08e601a0037804d0b7c1d48099812c103a10840519758322e64400400356158e568857499003206364c00d18ee31de47449bd858631e200602598036⟩,
⟨163,0xd63892c1e00c905882440e006903301800ae0400148084028008,49,0xe1f278a405c809865b220a0e9c1dd002717f830904400edf16fa62b4c52805d305a6204c3f0df80aa84aa47f98c841b0e6400c818d930bfe36447bc0162003463b8c7798f123a24dec3c0168e1b245b3000c0e371dec645c77a0eb0⟩,
⟨163,0x92c1e00b104c015c052021,51,0x555402e89ae16fa3c1809c0edf02fc17284308c3b01463ac009680782efe5d60c8b8ef51c6e3bd0b939905320463f808407730ea426086c38d912d98568807c801a31dc63bc8e8937b006c3bd804005ae05dc0d58c8019031b261618c788018⟩,
⟨152,0xd63674049610007403841b00d5064831812200d,16,0x315a6204715112201304aa49468e5b00343fcc7bc18ee31de63c48e8937b⟩,
⟨152,0x4960f005882600ae029,77,0x3c00d72148c34403ec0f8a13441008323176a171804c0f6c21ea1b847470b78004430f475f929f17f839f042f0e7f1e1063f875802b42d205cacc8102a8025a01e00aa0ef42f2c5df0bb31773322e5d58baa97532ea45d6018d80a302c40bb82d709821b0e36481ab19003206364c6c88ae92d9856887bc001d01f2161800d18ee31de63c400c11d126f600d877b0080⟩,
⟨163,0xdd4ed3b58f9d012583e41e00e106c03541920c004881c80e0041018008003200c,16,0x310062b02aa02602c8a3de0c7718ef31e247449bd9905322e3bd094692a9⟩,
⟨163,0x4960f007082c4130057,74,0x916984a1ecc62bc5e410131c5414b42a1869902a01fa025a8a77029a1bac25d05d51d6a028c0d992a9251a396c4c10d871b223de021084b332283b08c82968e1b243aecb940ec102665d94bcc01231dec35f0b66006804fe5d60c8b8ef4320463f840e80800b7c1d480960098006c2b1cad10ae93200640c6c980f90b0c0068c7718ef31e200608e8937b⟩,
⟨54,0x24b07802c4130057,85,0x12e713bc55a8aa392cc0fd061fc21d186822b83f98af812a71652591465d96a21bc01b587b30eb502940c7818e8671176c2ed02a18645022e12d40a6011c0bc838dc0518314024609fcbcc17652eb0645c75d8ef42d1c6414b9419021d8216f83a918fe026604b040e8421013036f477b0080096600d84c10d7c1b240d586c896cc158e568857499003206364c7bc00f90b0c0068c7718ef31e200608e8937b⟩,
⟨128,0x1258324162098048015c080029,45,0x15d11e72634843b168e29846408a6b14f21db263f85a48abc1b24364457496cc1e0400d844684b43220645cbac00ca2ef85d5418d877b06ac6400c818d9301f210f02d7058613040068c7718ef31e200608e8937b⟩,
⟨152,0x19a212582040f807803801800ae04801f00e8060029010007c032011,32,0x73a0f0004200bd0d7439fc6f60c251b0e5d98ba917482fba6054bab00ca0b5c04b4bbe175506360d58c8019031b2603e400d18ee31de47449bd8523⟩,
⟨163,0x1a9b10c053028c11006601d80d606602e01600ae048018008003e01b00b0044010005,10,0x28f83e8040e0960252808d03b432ec6c9801d⟩,
⟨163,0xce8092c1e20e106c032413009002b8104060029,71,0x42e4b510b96014663f80bb011f1d58175404c06542c50396c6be0d5c0bfe2ba47bc0f022eae5d98bce97ca2f625d4cbe08eb0019410f0642065b0a461ba45ef8f6015f6165c0fd9773025a00740b6177c31e463d432280460b5c5d20baa82ee2f2c5d58b9f97522eb00c6c3bd83563200640c6c980f90b0c0068c7718ef31e247449bd926c⟩,
⟨128,0x92c1920b104c02400ae029,71,0x21073f839d0e2830941e0065117681ae406005d40b8c028c57d85970dd207ec2918645008c2f7c0400c841b0e35f06ae0d91003a3c0801b02ee2ee65d98b9f97522f945d4cba417dd2f2c5d58bea97543220645cbac016c31e463d4065043c0b5c04b4bbe175506361dec1ab19003206364c07c858613040068c7718ef31e200608e8937b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨163,0xdd56a704960f106402c41300900348100074029,9,0x86332043b6461d98fe16922af0c80088d⟩,
⟨152,0x668849607003501800ae04101f00e8060029010007c032011,29,0x9810e6218015d0d8705dc0588ba980ca2ef85d542d706e917be2bec2cb97962eac0c6c1ab19003206364c07c801a31dc63bc8e8937b⟩,
⟨152,0x66884960c803801800ae04101d00c0052027010007c032011,37,0xa3d16241ae86f6017e1876080c7700ecf1d9a0260c0598150dd22f7c57d859703f65dccba9012d2ef85d5400e97962eac0c6c1ab19003206364c07c801a31dc63bc8e8937b⟩,
⟨128,0x4960b104c02400ae029,66,0x61d808509400e7438a03c00ca21ae406005d41cb6026057d859703f6148c322804617be028c040012d019405b0bea97962e905df0be5173f2ecc5dccc8b97542eac5d54ba997522eb00c6c21e077b130435f06ae18f231ea2ba400e80f9003463b8c7791d126f63c0801b05ae05dc0d58c8019031b261618c788018⟩,
⟨128,0x24b05882600ae029,46,0x61d905f10c63a3c03c0e792ef8645c15d17552eb00c6cc81075231fc3b5c5be98ea231a4a5c94d12a1254a02000b102ee1304361c1ab19003206364c6c896cc2b443de007c8586003463b8c7798f1003047449bd8036⟩,
⟨152,0x92c412140035010406001f00c804401e00a,5,0x59706800f9c1ed85ff⟩,
⟨54,0x12582c4130057,66,0x72f8c6c18dc37b016f8c190d6a1ae835c8c121af22bec1e005930d400ce4046808c012c096004d80980a46191402301ae302a5e58be097482f4c5cfcbb317562eaa5d4cba902eb0b7c02945ef843c0ef61fd840e080801003c0801b05861304361c1ab0ac72b442ba4c8019031b260068c7718ef31e200608e8937b⟩,
⟨128,0x6c844600e106d030417007103501a40ae029,6,0xaba95dd10ee3ac06c38d92⟩,
⟨152,0x1ac712583841920c10588280120071034015c070029,36,0x15123ce4a0193522d1c03506c9126c096860ccc6f0fb326905688b661872306e15e47fc0f781b2217b001b1910322e5dfc065043c13040068c7718ef31e200608e8937b⟩,
⟨163,0x23007c83841b40d806b03241820b8,5,0x16422b0455d4aee98d2⟩,
⟨264,0x12588c043a1c007e83841b40d606082e01620a0,12,0x2b645368b929723271e5a34a0294032b6a57789bd98de⟩,
⟨273,0x6ea41f80f803881a00ae03801800a4022005,6,0x79c991715125dfc06504b4⟩,
⟨279,0x6eac3801b00cf03f01e00e106082e01620a8050027c12c09004382040e2040,8,0x24c653708368b6c27e24f8c77f8f6c⟩,
⟨287,0x3645a9b12583c01c20c906082c415009003c01d00e206a02b8100078021,56,0x19764b50b4f8cd71cec2bc8577811720ee18389be065b1d9437ec9708f062d1c64086c38d930bfe1db8c1a184530726180c1b0f61021061c8c1b98330af217b0c0519171e72028c7d995a20f003fe07bc18ee23a24dec9a400362d9836446c904b4087863bcc788018⟩,
⟨287,0x24b07803841920c105882400e206a02b8100052021,77,0xaef022e1838738937c0cb63b286fd8f052d1a1eec23e8c2b112c27b4c7f011f0fac0aa406c180a2efe5d607b099171e72213442b0ab415500444068010801460200c39186030726114c1b983630663ecc2bc93481304361c6c905ff1b222ba4b6615a20bd822340b1001a24d812d0176043c06ac6400c818d930f001db86420ff81ef063b8c7798f1003047449bd8036⟩,
⟨287,0x12583c01c20c905882400e206a02b8100052021,33,0xd026925c9c89c99022d1860d4c7f102030c2617c5bc1264023e26086c38d921b225b30ad1001a111a10f03c00ff81ef063b8c7798f1003047449bd8036⟩,
⟨334,0x375624b07003241820b105001c40d406002b80e0052011,57,0x3ec04b40cec69e00d8012054807f3168d1ec23fbcabc8e611c6e38d4aeb887710e421e075802a8056c0328bbf974b322e26086c38d9215d2058800d04b405d80d58c8019031b2660ccc1a05790bd863487d993481b225688b660ff81ef063b8c7798f10030474401b137b⟩,
⟨336,0xdeb6ea769db2111805c01f20f206d03601aa0c9060828013208a04381c40d0030,10,0x4948f601eca34f0af195e41ed81b1c9a912e1⟩,
⟨374,0x6f5b75221d0fe07003380fd06d03541820ba05c02c414009b04081e40e2040,11,0x4df09d993e3271e3d945b60efb1ed860e4ada96a2⟩,
⟨336,0x24b07003241820b104801c40d405702000e0052021,81,0x1f111cc344012d025b124e129c5f38de8004a3a102798a8a02ec0240b5115b51e7204440a817fa2fd85d24bcd173f2ef85decbbe977a2ef25dfc15608881d945a347840e371c6a64400a709821b0e35706c905ff003a058800d126c09680bb021e03563200640c6c9876e190860ccc6f0fb326905688b660780308060d0c3918370af23fe07bc18ee31de63c400c11d126f636442f60036⟩,
⟨430,0x6eac4960e006483041620a003881a80d206002b80a4028011,65,0xcd717ce24b001288e90676024069e0f6601b05e647f78fe62d1a5790a900f6c1ec2398c72f8e611c6e38d4abc95d710ee21c843a08781d6026086c38d5c1b242ba40b1001a09680bb01ab19003206364c6421833306815e42f618d21f664d206c895a22d983fe07bc18ee31de63c400c11d1006c4decbf81917⟩,
⟨608,0x375626611803e41b40d806a83241820ba050026411408703881a00c0030,11,0x2480ac90d3c2bc657907b606c726a44b84b5018d8⟩,
⟨661,0x1af411803681b00d606a02980f0048,5,0x18fe320430acb48968d⟩,
⟨803,0x1babda769b036c0fc060825810e07103400e806c030014809c022005,15,0x3bfc49989c01d003a3073887c60f76225806c0f6109685fc0c8b89ed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨430,0x375624b07003241820b105001e00e807103501800ae04001b00a4028011,75,0x5a98af28e9b13b62db073893e002c24df065e93c62cbc4b30600802701205a88ada832308fa27b4c7f19021d9437d4782826025c25a8014a87d6055206b8bbf9758322e26086c38d9215d2058800d04b405d80d58c8019031b2632106db0d7c306863307d993482b445b30c319839306661c8c1b85791ff03de0c7718ef31e200608e8937b1b2217b001b09ee⟩,
⟨336,0x12583c01920c105882400e206a02b8100052021,58,0x6718cbe24d659a8879935122c25598ac909ed2bc863f87da0fe62bae4d48b5099022c845a3471b8e351e7264400d709ee109a215855a04ef02a06360c691898310660cc7d98579269036486c896cc2b4417b025a043c0f001db87fc0f7831dc63bcc78801823a24dec01b011f⟩,
⟨287,0x92c1e00c905882400e206a02b8100052021,30,0x6813491c6e44e4c81183531fc617c5bc126402a0047c4c10d871b22568800d088d08781e003b70ff81ef063b8c7798f1003047449bd8036⟩,
⟨336,0x1bab0e006c033c0fc07803841820b805882a014009f04b024010e07a03881b00b8040,2,0x8b8dd1⟩,
⟨1210,0x92c1e00e106482c412007102b8100052021,54,0x54480d510ac221479c815020ee18389be065b1bf6042005185ff0034223493604b408781db87660ecf1f805a347d993482b441e0076e16cc1b246114c1c983330c060d82bc8b7d1dbe047cc8019031b263fe07bc18ee31de63c400c11d126f636442f60036⟩,
⟨1364,0x46017007c83681b00d5064828013208a04381c40d6030,7,0x24ac69e0f6c0d8e4d4876e12e1⟩,
⟨287,0x4960f006482c412007102b8100052021,44,0x10ac0ae06fa85542fe0645cc880e3709745a347d99902269063f85be8ee21db83b8076f811f130436486c896cc2b44058800d02ec08780d58c8019031b261e003b70ff81ef063b8c7798f1003047449bd8036⟩,
⟨1210,0x92c1f00f003901c00d40300148044010005,12,0x1e12220473800ce059e033475a8ec12efe645c0aa04b4⟩,
⟨1409,0x92c1e00e10648304162090038015c052021,52,0x15e21838306865b1e4037ec782968d1db83b3c76604ba1ec2042005189821b2417fc00d02ec06ac6400c818d930edc3bd4c05191702a812d021e0d871f664d20ad116cc0f0060ccc3918370af23fe07bc18ee31de63c400c11d126f636442f60036⟩,
⟨1409,0x4960f00648304162090038015c052021,73,0x10f322b659a0600922f004e41dc07d06990c8a0ff812d825a012034f0af215202a421b1c9a916a12c8412e877012e131fc356cc810e351b6a38dc2c098453152620cc198fb30af24d204c10d7c1ab836482ff8d912d9856882f6016200340bb01ab19003206364c3c0076e1ff03de0c7711d126f600d877b174b322e055025a043c31de63c400c0d87⟩,
⟨287,0x24b078032416209002b8100052021,35,0x3f0c25d1902306a3b7cc7f185f16fa2de093205811dec047c7fc09821b0e5b30ad10f78003463b88e8937b006c2234176043c31de63c400c03563200640c6c98780⟩,
⟨1409,0x3f81f20f207083781b40d806b03501820b60500270132060,12,0x2cb24eac9a18e2b1c5a6320c6698aa313e5a24b4415dd⟩,
⟨1409,0x4620f907803841b40d806b03041740b10540280136099048021c0c0040,33,0x1659275638ac71695b2315c6368c5018d1319c5608b92858129b4498c9f1938d27c053c45b6137c25d242c48ca919c257461ccc31183e307047449a415dd⟩,
⟨1411,0x6eaf59024b07e03e41e00e106d03601aa0cc06403041740b1050027c13209004381c40d005c02000a4022005,29,0x91513da30f4c7f0cbb19ae2bc808b8f6113dc213455a0aa801946028bbf991713042234830919025c247449bd9348308a60cc8589077⟩,
⟨378,0x369da6d118088433410007e03c81c20da06c03201740a004d82500e206002b80c0052005,7,0x5e861d98fe3206364cb468d92⟩,
⟨1435,0x41807d03881a80d006702680f0074030012004401800a,7,0xcec473037b124a335c25397ec⟩,
⟨1436,0xcf03fc1c20c1050027c12c08e,3,0x48bc9f893e3⟩,
⟨1435,0xdd4ed3833c0fc070830414009f04b01c40d406803381900ae03c01d00e006002900a0044018005,27,0x24a47b28efe0b380ff812d04a117ce166c011179a1ec05fb0bbd177f010403281598d871ab8058825a02ec06ac6400c818d93⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<100 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x323a00f801e803c007600e801c8038006e00d42b68034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8017002c005400a0013002400440080130001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xf601e803c807800ee01d803a807400e601c89e9007100e001bc037006d00d801ac035006900d0019c560006600ca0190031806200c2018002f805e00b8016c02d192100b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a011002180420082010001f84ba else 0x17a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa0152029c0530180014a029005100a10140027c04f009d0138026c04d0099012e025804a8094012602480488090011e0238046808c011602280448088010e02180428084010602082cd808100fe01f803e807c)) else (if page<4 then 0x1f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6160c06900d101a0033c06700cd0198032c06500c9022203200638323018c031006180c20182030005f80be else (if page<5 then 0x28c05140a20143028405040a0013f027c04f409e013b027404e409c0137026c04d409a0132026204bc097012d025604a80948128024e0498092812402460488090811e023a047008d811a0232046008b011502260448088010f021c0434086010b02140424083810602060408080810001fe03f807e80fc else 0x31a06300c5818a031206200c38186030a06100c1818102f405fc0bf017d02f805ec0bc817802ee64780ba817402e605c80b8817002de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0816002be05780ae815a02b205600ab815602aa054c0a90151029e05340a6014b029405240a40147))) else (if page<9 then (if page<7 then 0x3a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b2036206c00d781ad035806ac0d501a90350069c0d301a50348068c0d101a1034006780ce819c033606680cc8198032e06500c98192032206400c7818e else (if page<8 then 0x42608481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d4 else 0x4a609481288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214)) else (if page<10 then 0x5280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc082026e04da09b0135826904d0099c133026504c8098c131026104be097812e825c04b6096812c825804ae095812a8254 else (if page<11 then 0x5aa0b5016982d205a20b3c16702cd05980ab016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0aac15502a905500a9c15302a502280a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296 else 0x6280c4c189031106200c3c187030d06180c2c185191f06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d6)))) else (if page<18 then (if page<15 then (if page<13 then 0x6aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191032106400c7c18f031d06380c6c18d031906300c5c18b0315 else (if page<14 then 0x72a0e501c9839207220e401c7838e071a0e301c5838907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106c006cc1b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841af835e06ba0d701ad835a06b20d601ab8356 else 0x7aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396)) else (if page<16 then 0x82a1050209841208221040207840e081a1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d6 else (if page<17 then 0x8a611482288450089e1138226844c0150112c22504490890111c22304450888110c0d704420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416 else 0x92612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f6053823d047908f011dc23b047508e811c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a8454))) else (if page<21 then (if page<19 then 0x9a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494 else (if page<20 then 0xa28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d5 else 0xab415642ab85510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b0515)) else (if page<23 then (if page<22 then 0xb3c16740cb059a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c105800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b else 0xbba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a11cc2e205c30b8417042e005bf0b7c16f42dd85ba0b7216e02db85b60b6a16d013505b30b6416c008285af0b5c16b42d605ab0b5416a42d405a70b4c15582d285a40b4616842d0059f) else (if page<24 then 0xc3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417802ef85de else 0xcbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c461884310061f))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xd3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc619883308660 else (if page<27 then 0xdc21b8036f86de0dba646836e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c60d8a1b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a0 else 0xe501c9c39307250e481c8c39107210e40047c38f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c3c387070d0e181c2c38507090e101c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bb837686ec0dd61ba837486e80dce1b9037186e2)) else (if page<29 then 0xed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a987520ea21d403a7874d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac3950729 else (if page<30 then 0xf521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a else 0xfd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa))) else (if page<34 then (if page<32 then 0x104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e2018402880410062008400813310001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe804b03f987f20fe21fc03f787ee0fda1fb03f587ea else (if page<33 then 0x10ca2190431886210c2218042f885e10ba217042d885a10b2216042b815c10ac215442a009810a621484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c105620a84148828 else 0x1148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435008010d221a04338866)) else (if page<35 then 0x11c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a5 else (if page<36 then 0x1248248c49109211240247c48f091d1238246c48d09191230245c48b19271228244c48909111220243c487090d1218242c4848908120e648048309051208240c481090111fe23f847e88fc11f623e847c992211f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e5 else 0x12c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d127824ec49d0939127024dc49b09350aa824cc4990930125e0980497092d125824ac49509291250249c4930925)))) else (if page<43 then (if page<40 then (if page<38 then 0x1348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b30965 else (if page<39 then 0x13ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d04d989b2136226c04d789ae135a26b04d509a91350269c4d309a5 else 0x144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e8)) else (if page<41 then 0x14ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28 else (if page<42 then 0x15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a68 else 0x15d62ba85748ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b0455f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa))) else (if page<46 then (if page<44 then 0x16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec else (if page<45 then 0x16ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd808b8176166a2cd05998b3216622cc02c08b2f165c05405968b2c else 0x174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e545ca0b9317242e445c80b8f171c2e340ad8b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b68)) else (if page<48 then (if page<47 then 0x17c82f8c5f10be132502f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f102aa838a17862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8 else 0x1848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be5) else (if page<49 then 0x18c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c18560a546150c291850309c6130c25 else 0x194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c64)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x19c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4 else (if page<52 then 0x1a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce4 else 0x1ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d24)) else (if page<54 then 0x1b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b26364800c0d911b2000d86c78d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d64 else (if page<55 then 0x1bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da4 else 0x1c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c083808700819f1c0037fc6ff0dfd1bf81bc0c8c8dfb1bf437e46fc0df71bec06086fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de4))) else (if page<59 then (if page<57 then 0x1cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38987128e241c4603147110e21 else (if page<58 then 0x1d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e60 else 0x1dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7528ea41d463a887508ea0)) else (if page<60 then 0x1e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de605507790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee1 else (if page<61 then 0x1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d44c8d8f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f20 else 0x1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f)))) else (if page<68 then (if page<65 then (if page<63 then 0x1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f else (if page<64 then 0x2036406880c9018202e405880a9014202640488089010201e4038806900c201640282a910092010401c80310052008400cc9290020d8e40048000ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca0b407f20fe31fc43f847f00fdf else 0x20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206404808189030205e40b8816902c205640a80ca90292050409c8131025204840888109020203e407880e901c)) else (if page<66 then 0x2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d206d0834106720cc4194832106320c44184830105f20bc417482e105b else (if page<67 then 0x21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a else 0x2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da))) else (if page<71 then (if page<69 then 0x22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c else (if page<70 then 0x2338466c8cc9198232e46588ca91940aa646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45942ac116422c645888b0916022be45788ae915c else 0x23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d)) else (if page<73 then (if page<72 then 0x2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd else 0x24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c891892300b3848bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d) else (if page<74 then 0x25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c else 0x25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a32544017495092a0253e4a7894e929c))))) else (if page<87 then (if page<81 then (if page<78 then (if page<76 then 0x26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db else (if page<77 then 0x26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b else 0x27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c)) else (if page<79 then 0x27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd13b927704edc9db13b527684ecc9d913b1275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c else (if page<80 then 0x283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010084140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df else 0x28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e))) else (if page<84 then (if page<82 then 0x293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e else (if page<83 then 0x29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e else 0x2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de)) else (if page<85 then 0x2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e else (if page<86 then 0x2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0051956b2ad455a4ab415672acc5594ab215632ac45584ab0155e else 0x2bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad0159e)))) else (if page<93 then (if page<90 then (if page<88 then 0x2c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e0 else (if page<89 then 0x2cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b109620 else 0x2d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b309660)) else (if page<91 then 0x2dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a0 else (if page<92 then 0x2e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e0 else 0x2ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b909720))) else (if page<96 then (if page<94 then 0x2f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb09760 else (if page<95 then 0x2fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a0 else 0x303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e0)) else (if page<98 then (if page<97 then 0x30be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820 else 0x313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c309860) else (if page<99 then 0x31be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0 else 0x322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e0))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 56, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6392) : wantedMask i=outRhs i := by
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
    · by_cases hh87 : i<5568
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
      · by_cases hh93 : i<5952
        · by_cases hh90 : i<5760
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
        · by_cases hh96 : i<6144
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
          · by_cases hh98 : i<6272
            · by_cases hh97 : i<6208
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases hh99 : i<6336
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6424, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank44429) j)) : ∀ i<6392, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
