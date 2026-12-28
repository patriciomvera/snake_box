import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<108 then (if page<54 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x19d5b2eab02bb552b4020080501c3041910040430a302bb685820050631d703a337190f190808080401f630b61a1601901a160f11090601f630e601c0160a09070f0803019d5b30e6018040160a10010e0a035b30fd03d9111403081113090436f21c25030503c520020518031d0704042a030612040602e933c6710704040801020c0a032d01cb2f8502bb2f091721074920140c041b02a201d920010f040b0803048632a9640a0c0614070432a60304190c050b070436fb182403090309070201b50309032118080808090430e301c92a01960807040c060502080b0902060c040903040816025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d06032d329401cd01c007110f100803070710140e0330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020535ad01971c0d04060e070501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,609) else (if page<2 then (0x1c010201e531ca01fc0d32602024080334e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40200704028f01cc31d21d192a06082f2011100c0301cc30b6301f30102110300f050410080e03715b30e61f30102140200907180c0203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c060201b331a101fc0321204311100807380c032f8501eb04400c307f090107201f0c0301e32d2f32fb0208018620090809160c0303c008291304032d32cf020238446012020807290f0903051000,616) else (0x1c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803012c01cb2f8502db0f09172850051407150e03378a010603c0010603bc042510040331863b040801991c0c030c090135af018a010918070b0e01061b0b0201c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010201fb01082d01f931c1091728060431c60417030631c1090b0c21070188070333e509172803018506033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a24040333ad01cf111c03110602110e050c140b0d070231880180043d3b050402a5318801800437251c080c090230a40482120e15050333ad01cf111c03090807021b02bb1601b119100f07035b33ab5b680315101408040f151b03061806052d592d30d102e91008490f09270a0710030c100330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f070230da38780828071107190904049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202004050400,572))) else (if page<4 then (0x5b01f631d10f0907061a60090631e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040402a338284f41050501c03008030401c1300707040336f22d0b0418050238019f09100f0505018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a17080302905930a302db481828180709052f8502bb01c106191006036001900f0918200605262f2b3d1008081b06010502010f0e0302bb01af14030602bb01c0031d04054601dd1801c0160208070531cf08300a0707090f0802318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e82002042d018834a50183110709170804019f300c24040334e825020432ff506b20051f060303c51b02045b30fc03e312060719070c090333ad01c31821040401c0201c030403d1110817081806050e3103060f0903070301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030433b101b7071921050401c0201807080c050700,564) else (if page<5 then (0x4b33288041b09132501031404080c02028e02a53288045a02010306120107130d0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231d702d32c040d130f0958090431bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201e32fda01c4040810030c1009380206083017080a0710010b1602623707071a1a02040121020f0c010201f72f8502b3206001870702319368184057050232f7080f41073f4907022d2f33f102631906041b02834e0181070a0e070501a70a0707020f060334b30198020535b219010e04032d30eb01e8480e010938481007080c0301e0100b0404032d32cf018060220138070232d10180700c0606060301d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f011904052d5a34ce1807020f083009025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11090334a93741080709100f0809270b02018903ab30fe780708190f080a260b023192743b1804042ffd01f90f09100f060432c51b03cd021410080719090301e302d130fe780708090e1112071f0c0236e605300f1c050233fb300801c7040301af0848030301cf210b042005035a33de205137050434a601b730030401c02718180c050600,654) else (0x2008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a0404019b1c0c1904010512080304b52ebb03a62504182a021311100b0302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e8072218030603028e34e82021010204070237820c2c0202050236ff201803030114070101f931881f1c044537070402a5328804082f202907022f9002f8041f14240f1a080231884f350704323b070331884f350704311b21080331880180043706050631880180043c011f011b0813050b00,548)))) else (if page<9 then (if page<7 then (0x2d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f0701318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a022ed302a7287a0204183708110a03019d5b30e672020c2f180f0a0a0302a52fc201c41c1f0938040408301f09080e0302eb33ec03300c0a0604049d329c0204081f28110107100b02318a018040200f05035c02fd31d9780f19170a08044330df7a02040858010e09032f9901ed0c740c141c07180905328a260e0c170505019d5b2e8f02be01991004030702080f1008110f0430b0360180210712060711080a0401e233c90201b3080a0707091b0a01318a01801f221622060230fa2837202011103f0a07111a0c0136de180c0c2c050201e32d31ab01ff0907311f180d0b200c0336e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c0441060404048631d97b052f0d040105090c0b02038c0441060e07060236da250335040303ad0403082d050301c708111c0403029001f6329019082718180818090b033191247428251a0a070808030b0201bb061a22040301bb061f1d04032c3b7907180d011b0102180b0133d160100309062f070201b402d231e10f41071c09020a022e0f0e0e0236de241a03140916070101c0201c0304039538040612030315080131b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f202814050800,653) else (if page<8 then (0x36e6240c14040236da301d0328050103ad30ce3017100801a0070230a502f160123e050201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b30180030531b87a064017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b9180e01210f0a090301b5019d32b926013007030e090202bf01ca2ebc02e520091728091f09380c0330a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030401892d31ba03a6410738070401018802d02eea02e906374808300a0432fd28580827050433df01f8020501c01f0205019d31d9504718050501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f24070601952801c8010d01091b04110a042d31ba01ee0280112c040704048631d97b05073702080803048631d8180841270b1e10090502e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101892c31bb03bf0c0427091206010608110823100101af30200321050600,637) else (0x101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f06012ebb02a7287c0408100f30090233d23037030301cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a018008381705025b02a531860180044209070332b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f0503318c0180082f1008083c0801432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e94041280602019d31a90c740c0c2807061a090b022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f04035a31952020210f30070333ce010631b87a064017050304b430fe68100708190f080a0a0231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060331d91719120e47190711090231f320700804024331d9021c1f061a0a072b0a0101805b150c03091728050900,578))) else (if page<11 then (if page<10 then (0x1f9010e0918201207050201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c07012f8602ca070a0f19070b3d11100b0232f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281906022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c070403028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050202e8338e10402015010b07090201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432140050700,590) else (0x801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120402060f00,527)) else (if page<12 then (0x1e0180703020c060131d902d2019718083006025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f08032ed702bb101f090b151807690a0530e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c0211707040301c01722030401c0201801060f020808001e01030e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013808070300,547) else (0x8018720110405180703020c0807070333d47a4a030401b93709030401e70a08060505025d2d34a107211705050710201c0620060f0203120201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020100602019d31911871373f07030707090b0235ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d0134880180570a18170601328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c0101b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060204b52ef102d9011f1f12432306070b0231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c0380703020c080700,643))))) else (if page<20 then (if page<16 then (if page<14 then (0x30fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f08071907025c2d34a9780f09100807080a07280d01348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110807051c080900,531) else (if page<15 then (0x30a403e3380710050201c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170803049d329c06084304110107100a030c03038908060102071404030c09080c0f0401f90c33090107070203040c0b0201c12e0907040301e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e080706011731873b20202f11080315050e0213050406110131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408470502180840030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741080a00,494) else (0x1892c0101b432ef021b0702170a0f0f090907010204110e2425170201f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010122010101801d020110010101fc03040e040101e01e01090b050120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040201f9010d010918160a080231f32071030301895a34c7010603050912060f0b05028f33c97e07070109180708070307260e0103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a07013192740c1f103110070231e6100f091f080a070709160b0133fe100711040333fe170a0730050201e0130507052b060204b531a51c04018517280f0a0900,517))) else (if page<18 then (if page<17 then (0x300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b0617070233d1600b120b0502027e6010020d0603018060100c03050302bd60120a020109070232d16b10086d1206032d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c030918060101f8319030101f0917191809072017081108081102542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401875b30e002e97e07111f08110a0501d101f93f0a0710060401eb021804140403070301e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201fc0303060402048731e3042537410804080c0a00,521) else (0x202002022d31fd019f411e0109670803201e020230010332ac01c03f0a0711060310010302010331910198283f0a070808010e020f0c000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c0202202002023001031010040d0400,444)) else (if page<19 then (0x2be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c0301018001032001031001030208020201f00f043804014001021001020220020108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc023133020186020f0900,410) else (0x20020e030132d05c643e0d0501338b3947440402018630eb02b0030d0f090f0d0408072101170f2024120201c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b02137906012f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a2705011a02d917090111060703061f3b260d0132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a10018918100700,560)))) else (if page<23 then (if page<21 then (0x32ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235a30e010325050301f00f05051e05032c015a33c902018308090e11190b024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b0303040418030101b5019e2f8501db01c8290607010918280c022fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b025d2d592d01ca2fad7b01a9040a0102020507220f4f20091815026e2f8502bb6858050402a132200717014f07045b319602a12f071c0205170102113c200e0302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240020e110400,536) else (if page<22 then (0x1e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b011b02d1018903032f32fb0a0e0220060701b530a21b1302a31907020f11180712160e031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031001032d339b1f051b05082d339b1f09170a1818270f080b0202060202040438030132ef0408301070060232c51b02ce7c10201030080102bd32ee0e01210f090807091a2520052b0f0132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0370920110600,532) else (0x180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802013288018302023c010238080202040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a10105039637020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090510080132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a0150741c1f030e20100f0a27241c0d0301c0011f011b050301b55b34c70711101a0304170a0336fc1d020633a40287018c1c0216030912090302e9019d329b3607071123030307080504030f0201bb061f1d0209140700,468))) else (if page<25 then (if page<24 then (0x4331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f090810070202bd32f518091719080107180f111f11080809110120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e80722180703160700,468) else (0x2ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f21069050231a3020b1109081818031627480c012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c30060133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f1012060742060330fa5f2020213f0a0718090130a303a317086110060118050203161f09070104872f88029c0f100818030620070a26410e02172ed902ae1c4603071004040709010a1c25011b1202028e028f2ef02d02e3031b04070a490201030612100230fa01a20204183f0a070402bd019d2e31a604020609010603021b300a26200901071008160131e120018503023288010431db047c030231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f80711102021170900,571)) else (if page<26 then (0x1a0070a0720050330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a1606025b019d31e00f192021070e112010110d02019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef03902303022eef01052eac03ad02040180180600,535) else (0x30ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232c40180402707050232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e121e190700,445)))))) else (if page<40 then (if page<33 then (if page<30 then (if page<28 then (0x1fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b1c02011130060134d4350321040136dd0105039f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a702010180190200,421) else (if page<29 then (0x31ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c030638070230c0745b111f090126061a21030c0104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f091506015930bd028928101602170702100807123e0910141201039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe0102071823201b0800,491) else (0x8083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c7182011131d0700,482))) else (if page<31 then (0x180470830040432c202e97e07111017050c0902028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a256002019a1f2002030517030933200f0402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020634a306087837050602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c03042d5b2d34a30201830830080432df028a447c01061127080433c9020c5738200a070335aa08380180040534a30608783705060435ab7e07111017030205090301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e06025c2d33a9384878010620180a0707090e0101b532f518091719090e0a16111f1108080f01308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c301f0400,554) else (if page<32 then (0x1da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502328f0192020448071811180902432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7630c10061d030a11090132e102c908018841050230a102bb01802f18050330e60180430419050235af3c473804032d34e34703053006035b2d31ba02e6031d2041070809270c0301f72fd701dd04180e0110091709200809271f100301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e10200800,675) else (0x18008020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f0303019d31d8070110081829080607071108180a0718070a260b03202002022f890d2a02810810091729090631ba1f060317050831ba1f05010b0f21080809271f200d010701090e02170181070202b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c02020808100301133810700402338408470908471907210900,411)))) else (if page<36 then (if page<34 then (0x33a74f0d071031060136da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c01827180504270414180967060127041418040307071108180a07110e0a0a02019d2fb5029c300f0a0710030c0901660d0131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c401032540020120043c210400,467) else (if page<35 then (0x3381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c0102380802020404250300,360) else (0x31e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f0267080130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731030407020f19071921070234aa07311908100907023288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a13070458070231d9420e4718050335de071109171910070a3a0408190d0132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d13050133b20971030337092051061206012eff01fc03070911210f0a025b0a0f0d0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0135de0711201910113a040904018934a91820191008093b0308110c022d01b331fe01c82801060809180a0431fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a0204280600,561))) else (if page<38 then (if page<37 then (0x2d33a901f80721050301f807120f040334d231780e0e0c21070203da31f00917190f120f0728120b0235a307071a170a06020201022c015b2d33a97a02047807410b0334af027007091820010e09012c0102d031a9272007020f08072109090e0809320d130101803d1229070509070133fb010333cd010333ae4f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905025b33ce07020f091729070a0a0734a9090f0910071910080916111708110f022d2f32c3290e11090116091f12151c01151011022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a06035b019d31a9382830302e0307070b014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a102069280600,522) else (0x35d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030131aa2d2801c80f1908071928010e10033d0f0110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020332a013029d0f2103130a47090310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa08091017050233cf0801800f180818070135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f09015c2d33f82b02047807420902018d01f90608090e230e290900,438)) else (if page<39 then (0x1fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a75f020235b2721d40290500,406) else (0x1f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f6081018050330e601802f14040811070103db31d260063720050c080101f730e1019f0838110f070401f730b5022a018f07190205031e0514010e092e0a12012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a08022d33a90801f00106080918190a0235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030101f00e010938050101f00f0918202e0600,521))))) else (if page<47 then (if page<43 then (if page<41 then (0x34ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040134aa07311921570601018858338e104011500701339f1d1040110f09070201f00f03020438060132ac018047183105012c01018630fe3d70700a15090f29030412070f09083014012d32ab01ff1809170a370f210a025b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b05042d32a501d32b0518140c410f0a0432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c0306180719300900,549) else (if page<42 then (0x3d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad041d03090501452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c622154004011004020202023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a030202bc019d31e1486705022fa002ba35030205175f080230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f0303180a1503031030020233c62020191817092f080231f201d429020c0c24070201bb440908101b10310800,439) else (0x2e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a090318019f06182307170118090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070202d130900b01d507021728040e0a020280080907200a26070301942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a0902090809010707080a1e09090b0201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da0403330400,583))) else (if page<45 then (if page<44 then (0x35aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080331d94e0201fa020518071e021d2b0c0435901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180f1101370a0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f07020a01b63f0306010707053f0302040105020a060a0a0231b601f509060c070960080131b601c03828015f060102b2232005110603070a56360b00,552) else (0x2d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f05012d33a977202048080405131e0b01039803041f0404039807051a040401f807070a070702041d090135aa2020483005025b32cf01f80708171107022d33a901f80721050333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f30080232f301830810200502338a313001c0020d210f09010710271b0e0301fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070234a20f31482105032d33a901ff080404348821780e011906035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070232f102047837050303d83190430608700708091f0a0335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e0208370400,540)) else (if page<46 then (0x5b32cf7a027c07110e02200a0131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d040334b201800870100f07020f110a0132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa1030030435aa202048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa2020482121370700,518) else (0x1b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a3e060131f501880f084019070938090131f501882848071031070135af7c07030e050201f80703020c050231d9780d030301f807060b30050101cb30d90180302028070513090228380a0607090f29080133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050234a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f807110e0220380900,512)))) else (if page<50 then (if page<48 then (0x35af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f3a0600,522) else (if page<49 then (0x1d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301041c200301019d329b096c040230a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c040201018001034002023d040034a2202047010203033509012f33ff0184067203030e303c0a00,548) else (0x104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e03061848400900,540))) else (if page<52 then (if page<51 then (0x2d31bc6f01fb04211750131d0a0101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d001050008018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f0c060102ea0408090d0b0303092110440c022d32ab335301ff0513095710250b0c0134a506780718180602028c2f8b320201fc010f0f200302013b07110817110233ef071f030333d10197071104022f8502b3018040040334a506780e040434a70183020531cb01fc0d171b48071a080301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001801807410600,554) else (0x18060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c0202081802021010600301202858030132f93d180657050101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060133b56b01be0601100b02130505051c060906033d120103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b45b31e701e008170602030630100f031e0f0201b630a102db2750050301e4319f0426021c2001d00f091718091f08191002028f33ce090f05041721011e10110c0233cd0c2f410711081f410900,493)) else (if page<53 then (0x1f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010308020245040007071a0f1907051d43090144019c100f03061c100f09440b00,372) else (0x35bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002022d339b1f09170a181808052d339b1f200a18021616110f0b021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f020332f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050135e2202f090721480700,425))))))) else (if page<81 then (if page<67 then (if page<60 then (if page<57 then (if page<55 then (0x1e01c0303060806012d33ba100183040233fa010433cd027e03022d31bb01e01f0603083052090231bd46019a1f091e06065b31bb46019a1f020502040b0f1a053b12024c110001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d701870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e177020331d9502f10040232f50878030335b250300f040233cf06027e040335aa0104038c010432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030134b177070207051b070130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f0110490600,399) else (if page<56 then (0x100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a144c0500,546) else (0x3af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e010905032d31cd01ed060e050401ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201f00e01054102390701020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd01021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04204d0400,394))) else (if page<58 then (0x187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f09032f33c70e110904040f0a180e0a270a0e0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d101890303020457030331d501e0100f41170603100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f03020408500800,414) else (if page<59 then (0x5b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070906012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f3020180540400,389) else (0x6020020234cc0103041c040301018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d0180701590500,395)))) else (if page<63 then (if page<61 then (0x1e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08031f05010b0f05061f09090e04065b33c70e1104050b0c0a180e0b03011e0a0737080a070202b00e0a070908072908045b31f102bf10090f0821180903011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c0204600600018001010404180301080810030103f1172ed902ea1f025e07026020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b045d0800,550) else (if page<62 then (0x34af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e00127040430070231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c0802019d31d2020b0110090b080504180908030c0a17080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e1103060b060402b00e1109010a060401e01f0909022d060302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d07010401dc041b0304020434043c0b0101e01f060338050301e01f060b040401ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f2030333ef01045b33ed020433ce1f0140040234c8011030040201c1010d110504201807390a01338c0818062238060102a80e1109040430093709011503020401070a2608033d01e0090610090b0f060111060a0d0201f91f06031a1e010936600a00,590) else (0x404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea0180020120027e030102027c03012008020202060202040478030120100202020e0202040c0202080870030101f9030903090725020a024d0b01043c020208380202103040030120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c0202080810030131c201890f6104001c03ea020134c00102349701022d3495020233e901025b33e70202338f0180600300,351))) else (if page<65 then (if page<64 then (0x4020e0301040802020206080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050130871b02d102080f0702201807121e0d0133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b5703020808020235aa010403940701080401100402020202046904006f2ee50202592ee301800301061a020508181117121f0601201117120e11060131d0110f200b3d090868090001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080804650400,406) else (0x1e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030232eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f040001806d0200,431)) else (if page<66 then (0x180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de20040230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e1008013395201110120f78070001800101020602770400018001012f3583067508050104020603012d31f502f0040609151b0802040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf11180726080108010104010102730200,447) else (0x3f05050711050328170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0b080101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b00,501))))) else (if page<74 then (if page<70 then (if page<68 then (0x804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d050531dc01af140c070a06055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e02203207012eef039d022604012eef02da4008040201020235040435b9020205300b0423080101c0300807040201c0010538060121040102cb26190908101a01860800,518) else (if page<69 then (0x19f1031030501c020020501af121f030501af18191004041c140c0309040f0703011e0504080f220e080302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060501895a319702bf17050631a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f01990711100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e020807050301f1070304210101870700,461) else (0x19f1034100403141104080703090703019f241d0305043401ac0c04040719080502ca1f090b0c0908100804018d01d6030709070307031902b120410404019d2eeb4a029c0f10081809190a0407070a0706030807111801020c0d026004018c030c09073110040a032d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b05070305030701870900,504))) else (if page<72 then (if page<71 then (0x1c801f90e01090601090802060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020502a407110818050501bd0a160a180503019f1038030401af1120070a050301c0200717010e0602028809100f1905041c080c11130c0a01870800,518) else (0x1b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80107170a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e05042101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f01090f01870800,400)) else (if page<73 then (0x117020807081807032d32f901df030501af30020502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f05036e01fa0306152021070301c0031d031b050301c00f11070404241f0104170503266401c0071110170a071001180c010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e030401bd061a0a17010513080101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c07080430060231ef20020410061a111705021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f10703041005022011080f040201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f301217071201870700,513) else (0x80802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070132b32801c8010d010907090f0a032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201f709190f0818060231f3018801b61a0807060408070d0b04110603018801b629020f050336030c045d01c0030b010202050703020303021309140331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070134aa0731030334aa071120040307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f20031f01870800,499)))) else (if page<77 then (if page<75 then (0x432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b01028070907110801321404030a0410070102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c08044206011010020218084001870400,541) else (if page<76 then (0x380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906042f850107028f432eac01b301c00505432eac2302b61a2018071101880a00,477) else (0x2001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c01890400,407))) else (if page<79 then (if page<78 then (0x2c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e060402ca0711101a011d0704019f1e2a17010906022d02bf043a04052d02bc07033705051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c0440030120023e018d0400,443) else (0x29107090f04042f8502e3100305071910080201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d09011703090401900e00,515)) else (if page<80 then (0x1f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030104080907140c3007015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b050301f30c0907141d060234a6040711090f08111f090140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100f19100f01910800,412) else (0x8010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310104001910400,384)))))) else (if page<94 then (if page<87 then (if page<84 then (if page<82 then (0x2d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030103c010020133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb281703210403019608006001950200,471) else (if page<83 then (0x5b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b06011820020201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e1071110380502338e18020302bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d928020430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d0704060211090240010320040401990400,425) else (0x1e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e807014001990500,399))) else (if page<85 then (0x1e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c03080927060140010204200201100102030c0918031d031008010c0801e8030507080d0c030518080b0e0101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d0602018101c11d03160503070102b23c020104180602221d030303081107020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb2024019b0500,457) else (if page<86 then (0x40021e03014004020202021c030140100202020e0202040c1001a1040001e01f0302040830070133ca0418050103080708210a011c01e00309130603081409021c01e309130603080f051c0a01018b01c31c2003060602018b01c03f06031806014f3c01c30319051b07031d02cd0407010907081809031d02cd040809101711080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050229273a01c3040810200a090301c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b0502019d31d404080910080f111001019f0c0001e01e01050438060101e01e01050c30019e0700,502) else (0x1b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3003012f850104432eac02ea030320202001a10400,374)))) else (if page<90 then (if page<88 then (0x2e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a070707090101f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b709300b040301a60700,429) else (if page<89 then (0x10010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d329007090801a90600,419) else (0x6f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be01084001a90500,395))) else (if page<92 then (if page<91 then (0x1f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c0602040809100b040811080132ef0f050718040c0d08010303090309150603030c0903090c140702030c0903041406030191030b01100b020403110c0b0101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae0700,492) else (0x83802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c071906022301fe010508110a0316090201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917090101b7090003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306182001b00700,438)) else (if page<93 then (0x1a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a050232ab01ff070a07050401ff11010609050301e404180504170a01b70800,495) else (0x1ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e040101ff110b061a0606013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e021706020402a00b0102020c0b0213070b014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c07072201b80800,502))))) else (if page<101 then (if page<97 then (if page<95 then (0x1e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e0217070101ff0301180c050201fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe010908102001be0700,400) else (if page<96 then (0x2be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e007110701c50500,323) else (0x3a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308082001c90400,356))) else (if page<99 then (if page<98 then (0x804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d109101001d10600,333) else (0xc010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e01d90400,353)) else (if page<100 then (0x282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040801e50400,301) else (0x1e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a01010286028f0200,278)))) else (if page<104 then (if page<102 then (0x1bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e302b10200,280) else (if page<103 then (0x1930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf02d90200,280) else (0x18301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a40101019c010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b0101019702fd0200,278))) else (if page<106 then (if page<105 then (0x4e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c0101018703a10200,228) else (0x3301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015103cf0200,216)) else (if page<107 then (0x2d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003703f90200,271) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b36cd0200,38)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6856 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6856, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨4063,0x1c20c1058026410e068,61,0xe261130379845d8e00259a3904ad68b491fac3ee87d682551ae03560cd4125923f06ac485590a4358e6b0856e18e6356c404c83a107220b641d47ef950d2f505e948578c601fc25590aae9a862dde47b48f7148723c23f80a5314972954537463e8cec001e44c49071ab335606ab0d53121f⟩,
⟨4064,0x19d107c03c00d2049,3,0x36886d21aa6⟩,
⟨4065,0x1c20db06082c0132087,27,0x5bbc96211ff1ab03f80d588ffb243c5430a84950829545374d53121f22025590d1111f018fa33b0a4b8ff91fbe44c490714a6⟩,
⟨4063,0xe106082c0132087,32,0x2dde3fcc8ff94b41ab06ac4a868fe01ff65ea0bd28c601fc24404ab2155d34446a188f811f11ff23f7cd53121f22624838a5314972954537463e8cec⟩,
⟨3877,0x2000e106d8304160099,19,0x3c947b88c5e1f406964865156a34484338a4b94a62a105424a6e9aa3219231f46760fdf⟩,
⟨4065,0x1c20db06082c0132068,28,0xa6c14fc2680ae1204e2da0bd417a5215e3c94d5b1ab120906ab85f31aa435465430aad1535219253747d00c7d19d86a748680fdf⟩,
⟨4577,0xf007083681b20b604c8218100060,13,0x1aae15b86ac45aa0f481e926ac0d5610d2353e6a78d4e90d0⟩,
⟨4622,0x6eab58e26612583f81f80fa04001e40e206802d012406e030,8,0x336a27745b88d7035662bb0d611ab4⟩,
⟨4622,0x70830416c0b004c81e40d0037,54,0x4a083ac11da136897d12f31ab0483853212c035623bd0d501ac231cc6ad8d519ab4357c2d385760b4b29540fbc36910cd35666ac0d5610d22a1a5ea0a6e956a34486a1486716ef23c242bc7d00fde2f4a43007f094a618fa33b0a4b9a9f353c6a748680fdf⟩,
⟨4622,0x3841820b605802640f2068,42,0x1d282da258236106b81ab11ab25244d570ef415b82b6c9070fde29540fbc36919e521946a7cd4f1a9d21a05434bd414dd2ad46890d4290ce2dde4784bd290af21805298a4b8fe11fbe3e8063e8cec⟩,
⟨4577,0x1c20c105b02c0132068,49,0x8ed094c0d8429b8a64074a4b005f61aa3355c64ecd589ac731cc6ad8809907420ea48388f096ef0d8052a87d010cd353e6a78d4e90d035666ac0d5610d2215e5e94a8697a821803f84a6e956a3448525c63e8cec294c6a148670fdf⟩,
⟨2968,0x8083841b40d906082dc132086,21,0x8ed128c6ab86368b98356261347a4105d1e9252eca5c8ed71f4031f467610cf35606ab086917a5⟩,
⟨4622,0x1a6e12583f01f00f004c822410c08003c81c00d0029,28,0x25e613686ac05281b020d7c4a10946353e6a78d500ef417d86a8cd4e90d020466ac4d5b102732766b1c8131ab335606ab086903a5⟩,
⟨4622,0xd3709984960fc07d03e01e00d805c028013208604001e40e0068,33,0xde61c4c15442a902d81b02356025312fa11da48381d2996225806ac4d6398e6356c408c81310270d800fbc36910cd35666ac0d5610d21de86a8cd4e90d0⟩,
⟨4638,0x1b22d6389984960fe07e03e810007903881a00b404901d00c0052008,12,0x21540f8c1b40b7f1b0235c01f786d235766acc8250946⟩,
⟨4638,0x1b22d4e69bb48026612583f81f80a804c822410c08003c81c40d0060,30,0x50e035f35846ad02b4856a09b44bcc6ac121e128c23b4d599ab035584348a8694dd350a4338d500ef417d86a8c1d28a64353e6a78d4e90d0⟩,
⟨4639,0x3645a9cd3769004cc24b07f03f01b00b8050026410c08003c81c40d0060,27,0x6b08d5a05330a6e356025312fa243c299096018e60d804334d4f9a9e35666ac0d5610d22a1a5374d4290ce1de86a8cd4e90d0⟩,
⟨6856,0x6c8f4dc0fc07803841500a004c821810007f03c81c40d001b,24,0x5740d14446088200003eb00c40fdb17482e844a30a6211da0fbcd4f9a9e353a4340c9d99b5358e41508521abe⟩,
⟨6856,0x3647a6e13303f81f80f007083601700b7050026410c08003c81c40d0040,22,0x29b84a614c84b006369ac821566af836006d21f404334d4f9a9e353a4340a8694dd18fa6a148671aa3⟩,
⟨4622,0x34dc26607f03f01f00f007083601740b805b828013208604001e40d0040,16,0x3562487cd5b1ac8241c2f285f61aa31f406a74868150d29ba31f4d4290ce⟩,
⟨4639,0xd3783e00e205a0280124014008,4,0x5b43610d589aae⟩,
⟨4622,0x4cc0fe07e03e01e00e106d03601740b805b828013208604001e40d0040,30,0x7da0f091dd01c34385921f339235c08559ac7074a409cd5f0f3a356c6ac46ac9491355c48387d003ef0da46794865150d29ba31f4d4290ce⟩,
⟨2859,0xda76c8b4dc24b07f03f011208604001e40e206802480dc060018,17,0x35f11da64e025319b20a662cacd599ab0355843485760ef435466a7486803a5⟩,
⟨2859,0x1c20c105802640f2068,53,0x941075823b426d12fa25e635605958a6425806ac4d501ac231cc6ad8d519ab4204c6af85a70aec16962b8490706c029540fbc36910cd2ac855a8d1210ce353e6a78d4e90d035666ac0d5610d2215e5e94bd40b9823c24300a530c7d19d8525c7f08fdf⟩,
⟨4622,0x6eaf539a6dca489984960fe07e03e813208903881a00c0051,14,0x9798d5809b435b829b90a421566a80d518a64353e6a78d4e9aae⟩,
⟨2859,0xe106082c0132068,57,0xd580aac4be825308ed06b42b849070a1914c80e949601aa3355c66a0c9d9ab121564290d639ac231cc6ad8809907420e441d45958b9823c25434bd417a521803f8436014aa29ba3e808669a852ad46890867149718fa33b0a531a9f353c6a748681ab335606ab08690fdf⟩,
⟨2968,0x1000708304160099,7,0x3c9486014a6292e31f46760fdf⟩,
⟨3877,0x10e03a01b00c905802a4140099,2,0x95d92fa⟩,
⟨2859,0x708304160099,27,0x404c4bd097111da3c94a5a0d581a9c6ac47f00ffb2f4a2e607fc8b2b35666a7cd581a9e35586a7486910ca21a03f7ca4b94aa⟩,
⟨2968,0x92c1e20db0640304162079,16,0x35620d901c50d59355c2418b668713311a53741f786d214e65810b45966a⟩,
⟨4063,0x3c41b20c806082c41320790340180080005,21,0x1aac35602ef47a40be1357c6b1cc9d80f509b6595046f9aae35623d245cc0c7d14e64eacb45966a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨4063,0x3c41c20d906082640d0005,21,0x16cd0e2662347a41ab035586ab85de9ab117c26ad883a8fdf296852a836914dd1f4031f46760b2b⟩,
⟨4065,0x1e20e106d8360182099,12,0x34ba5b287a90713292e1b48a6e8fa018fa33b059597a5⟩,
⟨4577,0x1b22d6467404120f107083601820990438124048011,34,0x6f18f5e31cc614405b94de356050d42df863935585028cf799e92ca45b2877016532ec83bd4d4f86c0294c525ca6e8fa018fa33b000797a52d1659a85958fe1⟩,
⟨285,0x34dc266078838418209904381e40d0049,39,0x4746c0904b1de06ac0a7c07110e1e6ab0b669aa623c253747ef9aa3036a64d81b0038607de1b48cb01939357c6b1cc9d80f2128c003c46f8a7309b65950b458c7d19d859a89d58b2b⟩,
⟨3005,0xd3603c4162040,2,0x5f48bbd⟩,
⟨285,0x1a6e078838418209904381e40d0049,54,0x7a0920d025044d02df9a5d342a43e0a049a2434404730b7116f52ae85bbcb66811d23c236b0a53149729543e80bd296041fc23f7c0da993606c00e181f786d231cc6af8d63993b01e4251800788df14e6136cb2a168b18fa59a89d59ab035582ef45958cec⟩,
⟨285,0xd3703c41c20c104c821c0f2068,36,0x2404600cbf58d58023a6398d5a1abe35626b1c1b0193b070c03c826d89462ca8237ca53149707de1b4863e8a7327284eacb45966a35606ab05de8b2b19d83f847ef800f⟩,
⟨296,0xd37e7401e20e106082640d0005,37,0xdba06f067bc08c023a070e6978b650d841cec12acb2997641dea6a7c36014aa29ba3e801f786d218fa33b0bd2968b2cd42cac7ef8d592922525ccb11ac7357c6ad8d589aae⟩,
⟨285,0x3c41c20c104c821c0f2068,46,0x7b70e5c1e0e01b46c2024e074a697477810f834481c443879574120c04a0485092732c464ecd639abe31d06ad8d588d5929226ab808e94a6292e52a836914dd1f4031f46760a732f4a5810b45966a16563f847ef800f⟩,
⟨296,0x35379d007083681b00c104c81e009202400a0044010005,13,0x1d1dc0029877a9a9f1d662cac63e8cec35606ad883a94aa⟩,
⟨2730,0x67441e20e1060826410e068,36,0x342a2aa8a049a202ae85b34a5314972f4a3f847ef800f06b40e1826d96542d1659a81f786d218fa64ecd63907427284eac46f9aae35626ad883a811d295433b05398b2b⟩,
⟨285,0x1e20e1060826410e068,41,0x11fd33d2356056c16ca02505d9055505b806b403c81c304db036a595046f9aae32766ac4d639ab620e841d408e8fe11fbe525ca5503ef0da431f453993942756003cb45966a35582ef45958cec⟩,
⟨2730,0x1e20d9064030416209903c81a40c0040,9,0x9781e90237c5cc0ff118fa6ac0d560bbd⟩,
⟨2730,0x1e20e106c8304132069,19,0x6ab8d588daa311a6ad86a3105d20ea2aa8a5a14aa1f4031f4b021ab035582ef45958cec⟩,
⟨2968,0xd3683c41c20da06c02e014009904381e40d2029,12,0x24045fac6ac0fb2356225a84b3897e12ac6ac0d560ff9⟩,
⟨2968,0x7883841b40d805c02c414009904381e40d2040,5,0xff12922237c5cc0bbd⟩,
⟨285,0xf10708304132087,27,0x4808bf58d5812b8237cd571ab135846398d5b107320ea2e607f08aaa1ff20474d581aac177a5298a4b94aa19d84e509d58b2b⟩,
⟨2730,0xd37092c1e00db064030416209003c81a00b0005,30,0xd6105581ab06ad08131abe35626580d638360327264ecd58038601e62518d5604db12206a98c458713311a3bcca6e83ef0da429cc9ca1aa3⟩,
⟨3514,0x6c884960f006d03641ac0d406082c41320790340180092005,24,0x22a4098cb01ac7327264ec11d01d91cde244477017641dea6a98d561ab009b63d207a50a731d664e509d58ed7⟩,
⟨4063,0x1a6c1258304162028,3,0x5d904889aa6⟩,
⟨4065,0x1b23d3767404960d606a030416207102c0124050005,6,0x8f04c035326ac0d560fdf⟩,
⟨3514,0x69b84960f006d03641ac0d406082c41320790340180092005,23,0x3b8408f0ef0099e1c4438789101fc26ac0d560fdf03b264ecd639027357c36e836914dd14e64eac76b9aa3⟩,
⟨2730,0x34dc24b07803641ac0d4064030416209903c81a00c0005,19,0x3d882204ab35326a7cc270fdf354c6ac06ac0d5a1b746ac47a48aaa0d8029cc9d58ed7⟩,
⟨3514,0x34de24b07c03c01c20d90500264120005,11,0x133c08f955a2a6a3bcc8138f49356c6ac4d570fa0⟩,
⟨4065,0x49614807c036c19007803881a00b0011,12,0xab06ac0d610d58355841c8d53188d1de66ac4d5b1075⟩,
⟨2730,0x1c20d9060826410e068,35,0x39bc770023a1dea0454d530d5a35586ac082e8fe132c4136cd638f4a202641d083a8aaa1b7452eca5c94b41dae525ca550fa01d6631f4676139427562cac007811d⟩,
⟨3514,0x369db22d6385200f20710340168092011,2,0x2ac0d81⟩,
⟨4577,0xd3703841b60c104c821c0f2068,85,0x89b0a3c40b44e10e1a21465a2861611d222985dcc6328f3935105238d1f94941e8a5ea0d2d1a5b34b269788550f5012805f9054d91321ab036e86f18041358439a0d5a1026357c66c8cb01ac7356264e0c9c993532760d80d5800f5070c06d44a31aac09b62f284881aa6354a622c5f587132a185424a84188d31123bcca53149729ba3e801f786d214e63acc63e8cec272a4e509d58b2b001e04745551aa3⟩,
⟨6856,0x6c8b58e14803c81c40d005a02b0124022005,4,0x22a08e86c08e68⟩,
⟨6857,0x2050bc05200f207103401680b005602480e0022005,4,0x1cc008e85c60115⟩,
⟨6858,0x19d010484401fa0e106c03541820990438140048008,18,0x38d82e3006c029468f185b24025298a4b86d218fa33b0539800f09566a7c59586c0⟩,
⟨6857,0x3645a6c070836818209904381e40d0049,56,0xb381b78097871b05c6028c8e68e6f3594428c8168ba11cc035d0d649ac80a16155881319b2320c6580d639938327264d8c9a993b17923b80255838a03b206d44a3098617da5d9077a9a9f1fbe6a9836003ef0da429cc7598c7d19d84e549ca13ab1656003c08e8aaa⟩,
⟨6858,0x6f5f591a9b07083601ae0b8050026410e07903a01a00b00490220050018008,16,0x20b45168c1719ea171a34d071181bc110e0dd81bc001c336a658800791cd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨60,0x36459d0070836818209904381e40d0049,44,0x541b7ccae803205b200f0d6405560c4c4098d639aca017408e80990e901d320e1c6c08e681dc002982558ef5353e1b00a53149707de1b485398eb318fa33b09ca13ab1656003c08e8aaa356c6ac0d561ac9⟩,
⟨186,0x1b22d63e9bb3a3977125830416209003c81a0092005,26,0x69982a3171a0dd81bc19b232c06558c9c1939326a08e874801d9128c02106c08e681220580077a176314e63acc0091aa3⟩,
⟨6856,0xd916c8758e12907801e40d005a02b0124022005,6,0xd64102632c06b1cc9c993b⟩,
⟨263,0x3645a6e070830413208703c81a00b4049,47,0x40980838b4b15924910d0a8270215e6794aba10f923f244c4a7c14f429ec243048800f53590473474c8d811dc05298a4b94aa29ba29cc7599394023a2aa86d618e609b602e801e1ab035586b248f0800f18fa33b09d58b2b⟩,
⟨60,0x1b22d37038418209904381e40d0049,59,0x3cd0b778762215e00c46df0e23014c2858144843b05d2067c05980e50c186690c96990632ac63f0c9b9939326a15580ec894603ec244038d06fd0dda1d38083838709b602e801e1ab035586b2436014aa29ba3e801f786d214e64eac7598b2b18fa33b0009000f15546a8c8f09ab6⟩,
⟨186,0x69bb4819d1118087431c0f007083601ae0c9058826412008703801a0070029,29,0x1365244248dcb860fce15b8227444d89c226ec0a9445d886732766b1c811902614e64e500091aa5036a003cd581aac354c44c88e6927d⟩,
⟨263,0x6d3b645a6e094038418209904381e40d0010,65,0x13652442552cb860c651f9c24dc56e089d03862708b419376054a22ec43394aa14e64e500091aa5036a003c87c18e6239a49f405d19e521f2676461e10ee22645374a4b94a61d326ac0d560eb31dc03bd08f089461ab06a98d589ab600782f285f61aa312205d8c26d8c7d19d86a7c25586c0155404749d58b2b⟩,
⟨415,0x1ba911808842520f207083601ae0d406302580f207403881a00b0038,10,0xc2a10aa28b440b882d0b8e171a64eccd91938⟩,
⟨624,0x37adbaadd4ec874dd9d110287802f010007c03841b00d706482d814009904381e40e807103401800b4029,21,0x102d214625107bb105a1ede4890c3490aa12802b70b77894633ca43e48991ac235686ac0d561aa6⟩,
⟨2359,0x369db22d90ea6c4601780b804001c20da06c035c1920ba050026c13208704001e40e80710340180070030,11,0x5378510923720b42e8c93e9a5e33d6679487c9132⟩,
⟨624,0x6eab645a6e080038418209904381e40d0010,65,0x16fe2aea42a8851902e205a24dc13814aa1f4029cc9ca939421f063987480e6834bc02e8cf290f933b230f0877113229ba525ca530e991d663b8077a11e1128c3560d589ab600782f285f61aa312205d8c26d8c7d19d82aa808e93ab327664d4cd21937336464e00839ac235686ac0d561aa6353e12ac59586c0⟩,
⟨263,0x3755b22d37038418209904381e40d0010,67,0x4b505660e5c15b8416850e093917465b40bd397a8215e09c0cd919383276041cd611ab4295429cc9ca939431cc3a4073411cd24fa685405d19e521f2676461e10ee22645374a4b94a61d326ac0d560eb31dc03bd08f089461ab06a98d589ab600782f285f61aa312205d8c26d8c7d19d86a7c25586c0155404749d58b2b⟩,
⟨624,0xdd5eb233a219c0cd03841b40c105f82e816e09903c81c40d003a,14,0x4f9102e286642aca6f16fe2a96537463e8cec14e62caccd41ac7⟩,
⟨186,0x1b22d37038418209904381e40d0010,72,0x174641688578aa418ca09c056e01c313845a0c9bb02a51176219ccda993b358e041c05d19f233d66854cf319e533b249f48e68e9021dc43e087c8c3c1d3239a0c731132356006d44a30d5835583b805e50910354c6a945f60ef42ec66a7c26d84ab0d805298a4b94aa29ba29cc9d58eb3165631f46760012001e04745551aa323c26ac4d5b003c⟩,
⟨263,0x3645ac7d4de9b33a00e106b830413208703c81a0052011,32,0x16fe3454bd397a8215e006849200a6294c2aa8d5b1a9f128c06d41c303ef0da464e4cd9193801ea29ccc73104a026439a07598b2b1dea31f4676000f⟩,
⟨263,0x3645ac7d3667401c20da060826410e0790340120052011,71,0xa9496a136530784884a2d105a174640b485189dc2a6e26383c500a501421cc038d801a006c34540cf99d633cc6794877127d240844c86ad0107294c525ca6e939500242aa8d4f976417da25180da838607de1b48c9b1939336464e08131ac7327603d4539811d27284eacc730e921d2004c8734000f239a3a647598b2b1dc03bd463e8cec⟩,
⟨263,0x1b22d63e7401c20da060826410e0790340120052011,49,0x19f1a2a6798877001a24fa481089900a61ab06ab008391cd02643a407490e991cd06398a53149729ba3acc9ca8aaa35626ad8d4f97641dc03bd44a301b5070c0fbc3690c7d19d864e48131ac7327603d40078a73023a4e509d58b2b⟩,
⟨164,0x1ac6ce8085440a178070836018209904001e40d00380120044010005,17,0x1a014834546f28b8e008204c87480e601742525c7598b2b353e3bd463e8cec⟩,
⟨164,0xd9167401c20da060826410e0790340120052011,51,0x54dc985133829bc53ccaa715752154428c817102d01486890cf919eb33d26798cf2863a22643568d580107204c66c8d639938327264d4c9d838601ea06d44a306c0294c525ca6e83ef0da429cc9ca939427562cac007811d15545d9063e8cec⟩,
⟨263,0x34dc23011088741e40e106c035c1a80c906082e813208703c81dc0e0028,30,0x9b2937621aa3f384690fdb16a242acc2a12372442489082d14aa2264473493e99d6204c40949ca13ab20466ac0d560fdf165631f4676011d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨415,0x1bab118070037c0fe070835c18c0c105d02d813208804381e40d0037,18,0xaf116ed21ac48dc9b895392d1455d45a694a6292e52a8a6e8c7d19d82cac5551a7a⟩,
⟨415,0x1babd6469b837c19a07903841ae0c906082e816c09904382040f206802e011005000c,36,0x1ffe429084184341bc63dd8bf60e5c1e9e3dbc79c9869033e2348b778fa035583f7c59590f8239a49f4d2f1a8621dc44c855511e129ba31f46761497294c65bcd6390af⟩,
⟨624,0x43a1c00ce03f41c20da06082e816e099,14,0xa19930929bc4ce0aa594f32aea5298a4b94dd18fa33b059599eb⟩,
⟨263,0x6c8b4dd9d0070830413208703c81c00d0038,59,0x4890b871869215641e88520270033e34543840ba3171a1b48053000f353e43e074819eb343667c8cda9ac7204c04749ca13ab020e6798cf2863a0d803a4873410ee22645374a4b94a61d323acc7700ef531cc6ac0d560d581fbe2cacd589ab6014802e801e11e12ec831f46760aaa⟩,
⟨415,0xdd5ed3b645a6d07f03f01c20da06082dc15009904382000f206802d00d802200c,8,0x7fe42ac9ca13ab16562aa8d6390a4⟩,
⟨1023,0x10e83fc1c20d706482dc132087,3,0x4890b871869⟩,
⟨263,0x3645a6ece8038418209904381e40e0068,48,0x20f4067c85583ff214809c04690aec020e408c813139427560474053000f353e3a647598ee01dea43e0c731ab03558525ca5319e533e46798aff99e70c7444c86ac0fdf014802e88f09ab1356c00f055506c016565d9063e8cec⟩,
⟨415,0x2300df03f81f00e106c035c18c0bf05d02d815c0a004d8264110087,7,0x5788b7690d6246e4dc4a9c9a7a⟩,
⟨415,0x8c04421c00df03f41e40e106c035c1920c105d02d8132087,18,0x7bb0f68033e5a28aba97a7294c525ca5514dd1f4031f46760b2b226449f4d2f16ef⟩,
⟨2340,0x6d3b645a6d13308741fc0fc07083681ae0c906082e813208704001e40e807103400e006e011,37,0x109a10fc06ec49b89e81f7466d4cd417c91a3c277497092020ace5fb0a868fa014e64e549ca13ab1656003cc731ab0355849f4d199a8621dc44c855514dd18fa33b0a4b94a6⟩,
⟨2340,0x1b4ed9169bb3a00e106082d813208704001e40d0038,51,0x5e30a2097ec1ea63dbc91218692f5024900cf88d22dde3e8087c18e61d243a4073411cd1d326ac0d560eb31dc03bd4cf31a5334bc43b8bb214dd292e5298d0d99e50c7444c86ac0fdf014802e88f08b2b35626ad801e0aaa18fa33b03600107⟩,
⟨2546,0x1b4ed916a6c1fc0fc07083681ae0c906082e813208704001e40e206802a8140070037,20,0x166024dc50a99b5335027747d00a7327284eac59590ee22642aa8a6e8c7d19d8525ca530e90⟩,
⟨2340,0xda76c8b4dd9d0070830413208704001e40d0038,45,0xaa524045fb057089f20ace54341ff827012484eac7340e991d663b8077a90f831cc6ac0d5619e5350c43b8bb214dd292e5298cf919e60c7444c86ac0fdf014802e88f08b2b35626ad801e0aaa18fa33b03600107⟩,
⟨2546,0x22110e83c81c20da06c035c1a80c906082e816c09904382040f2071,27,0x5e30a2097ec1ea63dbc91218692060067cb778fa0272a4eac59590f8239a694cd2f10ee2264537463e8cec292e5298d0d90af⟩,
⟨2546,0x11088741e40e106d03601ae0d4064830417409904382040f2071,12,0x20600ffc13809f2272a4eac59590f82264525ca5319f2⟩,
⟨263,0x3645a6ece8038418209904381e40d0038,44,0xabc283071198542442489082d0b76336a6b1c81e9ac2124829cc82509f2020e6798cf2863a22641b007490e681d323acc7700ef531cc6ac0d560d581fbe029005d0b2b35626ad801e176418fa33b08f08aaa⟩,
⟨164,0x1b22d3767401c20c104c821c0f2068,43,0x2a9490117ec2a1a0ffc13808d215c22bb008399f2350c6798cf290f821dc18e874c98e622646ac06ac1aac1fbe029077017641dea1b00a53149729ba4eac7598b2b18fa33b055511e135626ad801e00ba⟩,
⟨263,0x37adb22d4de6e82f015809004401c20da06c03581920c104c81e40e206802400e0010005,39,0x2e38816905721463d9c02c9a5e0c18502c31406ed1de81d38a1a8e921dc0613874c86c0294c525ca5506d229ba3e805398eb318fa33b09ca9abf35744e509d58b2b356c6398d581ac7⟩,
⟨415,0x3f41e40e106d03601ae0c906082e8132087,12,0x33e09c087c1132294c67a8d0d99e533e467989021497⟩,
⟨2340,0x6c8b4da12907083681ae0c906082e813208703c81a0070011,43,0x159ca868a1c2f5024dc82b90a3033e27c8a5314aa29ba3e8063e8cec14e64e54d5f9aba15546398cd21937336464e0813011d27284eac5959ac235686b1cc9d9ab035586158cf319ea350267949021497⟩,
⟨186,0x1b22d37038418209904381e40d0029,43,0x5278b38169012486848cf41204020e4098cd9197f325a6418d639938327264ec1c300f5128c2618a4b83ef0da431f46760a7327284eac595800f023a2aa8d5191e101746ab06ac1aa601486ac4d5b003c⟩,
⟨60,0xd9169b81c20c104c821c0f2068,41,0x16ef2fd8239c8949202346258a0cf419e524083a647700ef023f053e0388870f1218244005d18e622646ac06ac1aac354c029001e1ab1356c5298a4b86d229ba3acc5958c7d19d82aa8d5191e1⟩,
⟨164,0x34dd9d007083581900c104c821c0f2068,60,0x11a4451857615531742388c290102e141842ac9aa19f733ca510c73711cb049212643b206df05c40b8c01900ea0aac356003c80a635626190a5314970da44eac7598aaa204e0474c8419a8336a6a64bb20c5335606ab07ef80f509566a7c360000f14e664ecd639abe00782cac63e8cec⟩,
⟨186,0x1b23d3767404960a803f81e40e206802800e0050011,7,0x2e84290102e335066d4d639abe⟩,
⟨234,0x674033c11007f838418209904b0140018008,13,0x135409321d9017102e30da431f46760a7309566a7c59586c0⟩,
⟨263,0x1a9bcd105201c20d806082640d005a028012401a005,7,0x361005800a6295412ac59586c0⟩,
⟨234,0x67402200ff070836018209904b0140018008,20,0x18ca6890a47154e33f667e407517a8294c525c3b202e30da431f46760a7309566a7c59586c0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨263,0x1b23d3767401c20d8060826412c07903881a0092005,38,0x6e38ae101722bb044390421c4c02e82900a0c215603a8097871b05c6041c04205560da44eacc84196233503bd46299aac1fbe03d42559a9f0d8029ccc9d9ac7357c2cac63e8cec⟩,
⟨2340,0x6c8f53ba6ece8092c1c20d806b82a014009604381fc0f207103400e0050011,30,0xc1110a41e8421f80dd927f305c3ed47120de41fb6416868a855e0ab839705bb0b950a4040b87d0000f335066d4d639abe209839d8d588ef5⟩,
⟨2359,0x1b23d4e88741fe0de06c035c12c08704001e40e206802a80e0060011,17,0xfd7143e3f342af12811c4851548e5105a16ec66d4d639abe207c4130d58986e⟩,
⟨1587,0x33a019e0cd03fc1fa0f207083781b40d80680304132087,15,0x553889994de258418cc7b806c0294c525ca6e8fa0353e5d9063e8cec⟩,
⟨1587,0xd4ee9bb3a021d070835c18209904381e40d0038,49,0x14de2a9c54dcaba8f3921f00e940750e5c0c664290816893733d667dca5314dd1f404784c84176430dc029c73b1ab11dea5ea0c3490ab1248473407a800f14e664ecd6384ab353e1b006298b2b204e04745550c7d19d8525cd5f003c⟩,
⟨1587,0x6a774dd9d0070835c18209904381e40d0038,35,0x3a872e03a51ede4b08d2c99e50c6661a4bd410ab12485298a4b8fa018fa409c08e990818a633b007a8a7332766b1cd5f003c239a029c2558b2b0d802aa8d4f800f⟩,
⟨2340,0x6a774dd9d007f03841ae0c104c821c0f2068,44,0xe5c697839c8f6f0ec860b879a0e24211c15982af0e5c0a6c148081710ab294c525c7d00aaa204e0474cd40c5320986ac457088d215d818cc07a84ab353e1b000078a7332766b1cd5f003c16565d9063e8cec⟩,
⟨164,0x1a6ece803841900c104c821c0f2068,43,0x2318213167121483194aba8ab12e1c5bf8bd4092411a42bb04438633014e356008391cd01483f7c07a9aa80956314cd4c1764353e1b00a53149718fa33b05398b2b001e2aa8813811d32766b1cd5f003c⟩,
⟨167,0x69bb3a221d0ce03f81e40e1060826410e07903901a00aa029,41,0x10a404e0062056e0fdb16a22dd881710ab29541b48d5e9027023a66d4d581aac354c5d8c26d80f5275631f467610f823c22aa81d28345036a003c5398b2b32766b1cd5f003c128c525ca530e90⟩,
⟨167,0x1a6e070832018209904381e40d0029,61,0x98d10d2080013b8de430303c1c72e0f391ed461a4bd400a7239a67c8c320e9234bc6798cf28ee11cec4130c7410ee25822fb077a17633562020c1d284db1ab00d1407a81d9036a2518a53149729ba3e8063e8cec14e64eac595800f15546a8c8f09027023a64eccb79ac7357c00f0d5300a4⟩,
⟨263,0xd91ebdb58e1c106d03601ac0b8054828013208703c81c4092011,6,0x8f0d88286a47e4a04800f⟩,
⟨1587,0x1bab0e003841820bb04c81e40e2068,21,0xae10a6e2d2cbd415752ae85298a4b8fa014e653d8a7c04cf0e221c3ca6e86d218fa33b09d58b2b⟩,
⟨164,0xd3703841900c104c821c0f2068,34,0x6ac1ab1020e63a0c3711f90c663b842678ef00e221c3c4860910014e6ac0d561aa601485298a4b86d229ba31f467613ab16562aa8d5191e1357c409c01e011d⟩,
⟨167,0x1babd20092c3f410107f03841820a803c81c40d0011,7,0x2b842b5150d16965e9ca6e8fa0⟩,
⟨263,0x1af6d646a6c3c019a08003841b40d806482e814009b03881800a2011,8,0x303a36e46f18f6e1ede15782ae0e5c⟩,
⟨167,0x3647ac8d3767403f41e00cd03f81c20da06c032418209903c81c40d0028,33,0x18121e9a2b848420e231c4c2bb08210a0c0174148008380a72156525ca6e8fa014e666a0d639abe35325d90d4c0c5309566a7c3601aac1fbe2cac63e8cec⟩,
⟨186,0x6641fe0fd07903841b40d80648304174099,13,0xf762dde3dc013814971f4031f467619e533e46798d1219e9⟩,
⟨1312,0x6eac46019907f83c81c20da06c03581920c105d02640f207103401680a0038,20,0x1cbc3f5c5088ba1142c2e8c8169054214802e8749184d14e63acc5958c7d19d866a0cda9ac7⟩,
⟨2340,0x11608843fc19a07f83cc1c20da06082e8150099,16,0x2b5c5068a0a14332a4a5378aa816e631c8638cc7114a629ba31f46760b2b⟩,
⟨167,0xd91e9bb3a02300cc83841b40d806b032418209903c81c40d0005,48,0x18ca59c4b7f08c611a4109857608872148148005d0924020e5ea005380a630c85298a4b94dd1f406a6477a976418a66aa0d4c19e634bc6a18d4919eb33ca6890cf49aac1fbe03d42559a9f0d8029ccc9d9ac7357c2cac63e8cec⟩,
⟨1312,0xdd5e9004961fa07f03f015007903881a00c0011,5,0xae1169a15a8a8694dd⟩,
⟨167,0xd3767401c20c104c821c0f2068,46,0x4ef0aec1cb823487b783ff30d25ea029009f2033e61b8c2b00a7350c697807a99e633ca43b8255863a18a66a60bb21a9f0d805298a4b94dd1f4031f46760a731656003c55511e1204e0474c9d9ac7357c00f089900a4⟩,
⟨1312,0x3901800b405902b0150090018,3,0x65ec7300628⟩,
⟨392,0x1a6ecbb838418209904381fc0f2068,44,0x4e06890cf919e933cc679485211fd03102b707ed8b4f16ec3a402900ba2172a40b8360149729541b487d00eb3001e2aa88f09027023a66d4d639abe007836b00520ef435462518488176318fa33b00538b2b⟩,
⟨186,0x34dd97707903841ac0c104c821c0f2068,47,0x22e472f0ba2174621f88169054214802e88db94351d246134a550eb3204e0474cda8ef4354643b889900a415544784a6e9497294c219c0418345036a29ccc9d9ac7128c2440bb18c7d19d8029c595800f21560620d5f003c⟩,
⟨2258,0xff07a03c01c80e203fc1e60e106c03241820a804c821c0e2010,27,0x5bbcb7f181228823d588e9182a09a04ba891115502bce6390c7198ca3184525ca550fa018fa33b008e913209b64eac59597a8⟩,
⟨164,0xd37038418209904381e40d0010,41,0xba420b427c891219e633ca61a40cf920430ac02e846910ab03106a48d321a5e346668ac4a310ee12205800bb184db294c525ca6e8c7d19d84eac5958aaa23c26af8813803c023a44c805200a7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨60,0x69b81c20c104c821c0f2068,35,0x2778816856921482b70b77965d175231b48fc9a210c6653e0b380bea1218244007a80a4014e64ecd639027357c00f08f0949729ba31f46760a731656003c08e8aaa⟩,
⟨164,0x1977125836c0e2010,3,0x1340aad1535⟩,
⟨167,0x32ee24b06082c40b6028,7,0x1b5848786ed1de81d3836914dd⟩,
⟨186,0xd4e83841b80d806b828012c08703f81e40e20680300160092030,18,0xc0a02771e843f6c82d127f305c3ae471209ff205c003ccd419b5358e6af8d5b1ab1⟩,
⟨186,0x38418209904381e40d0010,49,0x14de26a851fccf819fc34bc44b0aba0f721e723d14c3497a8215602e88e68f0730c836101270ee1014e029026d94a6295453747d013ab001e2aa8c741027023a249cc9d9ac7357c6ad8d589aae18fa33b06ac9491292e00f05398b2b⟩,
⟨392,0xd3787f03f40fe07083701b40d506082e80f407903881a00a0030,12,0x2ee6617cbbc97a7143440b884210ab357c6ad8d589aae⟩,
⟨392,0x3841aa0c104c821c0f2068,56,0x29e63194a0895251de04e44c19155b1edc3dc8bd40188121e6a30d431a5e349018cccf29408281650248db907e286a5298a6e8fa027562aa8d57892732766b1cd5f0a73165615586ac9491204e6ad8d589aae1de61c3408f80ba023a00f000794aa292e1b4863e8cec⟩,
⟨2258,0x34de24b07f01e80f20710340140060005,17,0xdc715c209745a30fb41c4c284c50610ab35866abccd41ac7357c6ad8d589aae⟩,
⟨2340,0xd4e83300b80500250124022005,8,0x47204586f2196f358e6af8d5b1ab1⟩,
⟨2359,0xf004001c20de06c0334140060,3,0x60607b78f72⟩,
⟨60,0x1c20c104c821c0f2068,45,0x14de0c665538632948e28fe6894cf81a5b34bc24dc49218692f502348c2781880e0c1c343850ef30aac047c05d1027357c6ad8d588d5929226ab801e14a6292e52a836914dd1f4031f46760a731656003c08e8aaa⟩,
⟨186,0x1babd646a6c4cc1e007083601ae0c104c81c40a2049,13,0x937305c42386f18e231ada35c06b10d64292e3e8063e8cec⟩,
⟨186,0x3841900c104c821c0d0010,75,0x5a1cc34982e13b85744a2d098d2e1826c443e0fce1f5a22d469a037501745798d371a6434bc13105da08bb15c20d841af823a037c24f00420d58294c525c5398aaa32766588d63907417d85800d611072036a2440bb1800f1cd0473474c9ab035586a98d4f84ab0d803acc7700ef435466ab8d589ab60148136c809811d27284eac5958c7d19d841d401e14aa⟩,
⟨186,0x1c20c104c821c0d0010,56,0x154a4808bf6150d07fe2b70570893a038e6a1885219e521dc067c902113201743a64d5818ed35583b804881072354c2fb077a00a42ec66a7c26d84ab0d805298a4b94dd14e63acc63e8cec001e2aa8809811d358e41d09ca13ab16566a8cd571ab1356c41d401e14aa⟩,
⟨181,0x3841b60c8060826410e068,80,0x3510542cd2d10af2cdc02d47a80a1613422634c0a0d2c014260a871304790dce0dd400e0dc01bc61b5c68a80b901a614105708e680b70413c2ab093c35606aa007901b500f26b086ac1aac17942440b001072354c3f845f5988b0e265430c468ef3292e1b48a6e8fa014e63acc63e8cec001e2aa8809811d32766588cd41ac720e84e509d58b2b35466ab8d589ab620ea00f0a5500ba⟩,
⟨392,0xd7a03841ac0c8060826410e068,45,0x12011cde429011d0d1e05d8007005191cc0b702b8007901b517da15581e501be07143f7cd530d5a35586ac074c94a6292e0fbc3690a731d6631f4676000f1554404c08e993b358e41d001e14aa27284eac59580ba⟩,
⟨1145,0x37afa9c064030416207803881a00c005b0200060022005,32,0x1f5222d411d992c06fa045430606170a0815580df038a1220356038d1aa61de81bf4376874e1dea3ba8a6e83ef0da429cc7598c7d32766588d519aae⟩,
⟨1220,0x6c8b34424b0f004001fa0e106f036014006802b014009804901800a4022005,7,0x34c3980de52a6e24dc7b90fa0⟩,
⟨1220,0x6c8b3a01e008804001fa0e106c035c18209903401400980490148044010005,16,0x2a6e029439802e50e721d90aab04c4292e29cc7598b2b18fa33b0d4f1a9f⟩,
⟨1284,0x3757b22ce808c02000fe07083601ae0c104c81c40d00490148044010005,21,0x150d14201310d431a5e29ba3e8063e8cec32101558570835a017216e0079193b14e62cac0da9ac7⟩,
⟨1548,0x19d011884001c20da06c030416e099,14,0xaa594de18ca1930a3f9a2533e01b00a53149729ba5d9063e8cec⟩,
⟨1220,0xce803841b40d806b830413209603c01c40d00490148044010005,36,0x28823d4cb7f186909881410d2f1a530c1807745701aac017204a057085b806b403c80da94971f4031f46760a7320ea6420c9d9ac720e852a89ca13ab16566158d4f8556⟩,
⟨50,0xce803841900c104c821c0d0049,68,0x2dda45187ee19f728b43ed8cf29a7a1a6806ec0de155606260dd424c81280ec808e8d6100ea05c404bc39c8e6820e602980191ab0355800f47ef84c40aac5298a4b86d214e63acc555190832c46ab88e681881dc011e4d6390741f4031f405a9a9f00f218983601013023a4e509d58b2b19d8003cd589ab620ea00f0a5500ba⟩,
⟨50,0x67401c20c8060826410e068,57,0x7641ebc0b986f1860c0478077400e0ae10b7039a056f835a01e406d40531ab017923f7c6ad0d58006401e43130bed2ec86a7ca53149714e63acc5551908327661b80c40ee008f202e8d589ab6358e41d0809811d27284eac0078b2b1f4031f467606c0016a41d401e14aa⟩,
⟨61,0x4600ec07203701b40d4066832011804c,5,0xdd22f6c68f8d1c1a2b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨211,0x3841900c104c821c0d0029,74,0x55b8724343400f4c1117a720004290b86087c04aa3f287e70fad1bc6115845a8adc01720074069835706b406d44c314a6292e53745398aaa32766ab8c2b01881dc002d4743813206ea34542ac1ac220e439a0d581aac1d6611e40078fa00d806588d6390740aac404c08e939427562cac1c38d58354c00c8d589ab620ea00f0a5503ef0da431f467600ba⟩,
⟨50,0x1c20c8060826410e068,47,0x286485590a42f5055d4aba11f929ec243048800d30aac6b086ac1072354c00c8c3701881dc011e405a86c0294c525ca6e8fa018fa33b0539800f1554404c08e99a8358e41d09ca13ab16566ab8d589ab620ea00f0a5500ba⟩,
⟨181,0x69b82500e106d83601920c104c81c40d0011,14,0x1d6093a12202a6c389988d292e53747d003ef0da431f46760b2b⟩,
⟨163,0x67401c20d6060826410e068,67,0x37947a7055c1cb80bb085200a303ba352c13811cc15c22b7c1ab835a070c06d45e48fdf35586ac0d1219f233d63a64cf499e633ca43b8770063a17da5d9077a9a9f0d805298a4b94dd1f400fbc3690a731d6631f4676000f1b5844c805a803201746ab8d589ab620ea64ecd639074202600f0a55011d27284eac5958aaa⟩,
⟨163,0x1c20d6060826410e068,63,0x3ff05fb8354214809c05da0baa06c203c81c301b51220679438d1408236e1bf4376870d0e141d38a1a8ee0309c3a6487c1ab031da6ab08391aa601465298a4b94dd07de1b485398eb318fa33b000799c2354644c805a803201746ab8d589ab620ea64ecd639074202600f0a55011d27284eac5958aaa⟩,
⟨211,0xdd5e9004cc24b0fd03f81f80a803881a00c0011,3,0x54342b514dd⟩,
⟨296,0x67401c20c104c821c0d0029,63,0x5fb0bc60f6f28b43194c3497a801a659c4b271376055022ec570835706b40e187d003ef0da429cc009000f239a49f487c1132294c67a0cf51a8133ca696ccf39204292e6a6031306c0033e5d9063e8cec30dc028c05a803201746ab8d589ab620ea64ecd639074202600f0a55011d27284eac5958aaa⟩,
⟨234,0x1babda76bdb591a9bce8078033410007083601ae0c9060826412c07d03881a0022005,32,0x1c0010d07838de301063dc849b80ea30d242ac50c8107292e53747d00a7327284eac595990832de66a005a9aae356264ecd63976418fa33b00531a9f⟩,
⟨234,0x33a00e1060826410e068,52,0xace2864a8690ab2f5003a8d61107335606ab07ef81282148067cbb214a629ba31f46760a73001e6ae4cd400b501746ab8d589ab620ea64ecd639074202600f0a55011d27284eac5958aaa30dc4734cf519eb35026794d2d99e72408028c0191497⟩,
⟨263,0x1c20c104c821c0d0029,54,0x29b950d033e59c0a4f137605500ffc45d8adc15c20d5c1ad0386130c53747d003ef0da431f46760a730024003c89900b501746ab8d589ab620ea64ecd639074202600f0a55011d27284eac5958aaa30dc473493e9a8133ca6848cf41204014600c8a4b80ea⟩,
⟨50,0xe1060826410e068,51,0x36f85068a0a24045ea085785672aea58b8aba14f829ec2430488010735846ab08391aa601d467a8cf290f8240861b805180b5226400c805d1aae32766ac4d639ab6202641d083a803c15545298a4b94aa29ba31f46760a7327284eac595811d⟩,
⟨60,0x24b07c03c01820b104801a4030010,15,0x25e88099ab012e26ab04881aa62ec66a7c26d84ab27286ab8d588ffb⟩,
⟨163,0xd9103841b40d906082640f2069,11,0x25587ef8d5a35586ac07a414b41f4031f46760b2b⟩,
⟨181,0x67401c20c104c821c0e0029,57,0x1fe21482638138089b2dde2b84cf9108633cc67946f2982a21f018e882117e42fcc6ab0899103e24046ac0079833812f225ec4bd0946070c06d4a53149707de1b48539800f1ff200f0360193b358e4098bb20bed0146623463e8cec202652a89ca13ab1656409c08e8032⟩,
⟨163,0x33a00e1060826410e070,88,0x184c2fec85586de2f501c6c63286e7185811cc05a046a1da259c423e8fd3116e34c42d408c611863ed811e0df203fc3f28aff8de31c46429089399e72fc85f9872e10f8033e4810901113202643a406ac1856204639a06d00e9920946398d581aac1fbe02d40519aa81dc06a60c4697641dea5298a4b86d214e63acc0078ff9355c6ac47fd803c006431f467606c0204e404ca55190832ea6708d639026023a4e509d58b2b⟩,
⟨163,0xe1060826410e070,51,0x5efc8880e9225c65bbc73417e424ce68ccd158ff31de0480895e91f829f01c44389870f12182440c73097a226452d0d580d5835583f80d5300a32026409ca5314970da453747598c7d19d84e509d58b2b1ff26a8cd571ab11ff600c8a55011d⟩,
⟨181,0x6c8b3a00e1060826410e079,52,0x86838006f910a4033e3a6411e8e681dc04128759996f358e6ad0d610fb61fa84e507e00ef52ec80298d4f800f0ad000f09d586c01bc65f90901188d1ff2525c7f51ab0294c52d06ac0d9435623feca55011d35583f7c4b7803201462cac63e8cec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨181,0x33a00e1060826410e079,68,0x13ae0f740ff0a0632fc4290314027016865bbc570908620843a3c7f380b51bc6388cc1519f22fc85f98cf319e5240443e031d0bed311a5d9036014a6292e3e801f786d214e63acc0078ff91fd052d08990d581b286ac47fd811d1fd452a8cd41ac735686b087db0fd427284eac7e01ab035583f7c4b7803201462cac63e8cec⟩,
⟨181,0xe1060826410e079,53,0xa061c68378c71190ab2fc85f9885217a8240455d463291f90e2653d8bad090c122002d4cd41ac71fd46ad0d581ac229686ab07db0d581fbe3fa07ea0fc01b2825bca5314970da4537463e8cec14e64e509d58b2b1ff26ab8d588ffb006452a808e80a3⟩,
⟨186,0x6c873a024b07c03c01c20d904c81e00e2069,12,0x1b22365c6a21045297652e4d6190781dc03bd4c469075⟩,
⟨234,0x6c8b6420f806401c40d2029,5,0x1ab0209435684b68953⟩,
⟨263,0x364224b07c03c01900c105881e00e2069,7,0x35606d10fdf01d46ac47fd9075⟩,
⟨296,0x33a00e1060826410e029,63,0xbb085203aa04e024e80511aac2dde2b846f29ab0210c5f9072e104a208448084b6838612e006d41f786d214e6003c01e1075358641e0c9d9ac720e82fb4cf299f233cc6890cf4863a0d8060a89111a3321dc44c8bb200ba311a5374a4b94a6020e02d4051811d27284eac5958c7d19d852a87fc8032⟩,
⟨60,0x19d00708304132087,55,0x10d07000df21a3c378c85212e32fc8067c93e92020abc3a647340fea1c460298d581aac1fbe04a09111a3321dc02e8770188d2ec83bd4d4f94a6292e5374759800f1ff23fec01e06c020ea65bcd6390742264041c05a80a3006404749ca13ab165631f467614aa⟩,
⟨50,0x708304132087,50,0x97291101d24499cbf216ef1cd047e090111f71fe63bc0d5818ed257a53e038887130e1e6ab0839090c122025c4d5314b4007844c80839075016a028cd519aae35623fec7fc8032023a5298a4b94aa0da453747598c7d19d84e509d58b2b⟩,
⟨60,0x788384182099,11,0x55d0b6517a5294c525c63e8cec165668908670032⟩,
⟨163,0xd63e5dc49622807c03c01820b105002640e0060,25,0x35f12f425181d2891025805d8cd519aae32766ac4d6398e61e946ad88119013204c409ca530a7327284eacd4f9a9e⟩,
⟨166,0x125836c1900c104301c40b0029,15,0xb686ac83860ad215b0d5180a42a18432477994dd07de1b48d4e90d0⟩,
⟨166,0x4960f806c83581a80c8060826410c0710340180060029,26,0x1ae038a1f62356044118ca31846ac41e3984b1e9202984a303ef0da4433486790d21dae41d4c9d9ac7357c3d28d4e90d0⟩,
⟨166,0xe106c8304132068,34,0xd588635355c243c47680a62bfe18cc83a9abe1e9452eca5c94b40d8029cc8661a24219c028c01e1ab035584348d4e90d0219a00c85958fa018fa33b0a551497⟩,
⟨181,0x3645ac7cbb892c4500d805c0280132088,6,0xd519aae25806ac4c731ab6⟩,
⟨285,0x69bc49612806401e4060029,2,0x4938d59⟩,
⟨296,0x92c1b00c805c028013209004301e4060029,24,0xa4813689600bec35406a8c08e993b358e6af805a90b3128c261886699cd21946ac0d5610d2353e6a78d4e90d0⟩,
⟨392,0x1b2212583601900c10588280132086,18,0xbb195ff355c42ccd5880b5356c52989d590cd21986a7486819cd21946ac0d5610d2⟩,
⟨296,0x1c20c806082640f2068,38,0xd5892c1355c42cc48789102bfe18ccd5f01880250529853993ab2198689086719cd33ca4328d4f9a9e014600f0d581aac21a46a7486810cd00642cac7d00c7d19d852a8a4b80a6⟩,
⟨415,0x2300cd04001e40e106d036019a0c905d0280136060,2,0x7a717e4⟩,
⟨477,0x8540aa04d0148044010005,2,0x2081b5⟩,
⟨624,0xda76c881fa0e106082640f2068,70,0x6ff08771a2222087db09d908cc0af4165000003ba378c0cf89c22d1430b0aba97a7294c53748679a24219c67b8d5280a3007843347d014aa292e02988648bca17d80d80c730e901cd03acc77a1ab035584348c9b1939326e0d7c9ca038609b46a80d5193ab07de1b484a309102ec631f467614b802506a7cd4f1a9d21a000c85398b2b⟩,
⟨742,0xb802000fa0710340134060011,3,0x2854700055c⟩,
⟨415,0x6eab6440e106082640f2068,64,0x15c2487849c97a8033e378c173102d214609c0cd919a4327064dcc9d835f35846ad0a6e93952728433ccf700a300783e80a5510c92bfe43305e50bec35620d801c304da35406a8c9d583ef0da425184881763297004a0d4f9a9e14e62cacc7300b5014c6ac0d5610d2353a4340866803218fa33b0a4b94a6⟩,
⟨624,0x69bb3a212803c81c40d003a01800a402200a,8,0x131a0b28000052206ac04104a30386⟩,
⟨296,0xe106082640f2068,34,0xcf9abe358e64ec13804da12202fb0d501763354652e009403ef0da429cc9d59a9f353c028c01e1ab035584348d4e90d0219a00c85958fa018fa33b0a551497⟩,
⟨166,0x708304132068,51,0x552ca878ac9286650e8a0214611d323b8045d8adc1de843241ab835a354623b4c9d94b825f40e94d638188016a41d083a8128014c5298a4b94aa14e63acc63e8cec27284eac59590cd34324338cf290ca35606ab08691a9f353c6a748680032⟩,
⟨50,0x384182099,23,0x5d8c4880d4e12e23f8005300a300786a7cd581a9e35586a7486910cd21a000c85958fa018fa33b0a551497⟩,
⟨60,0xd4d032013005802080a4040005,6,0x1c5005a1ab46ab00470945⟩,
⟨163,0x668849409804001e40e406802c00a4040005,8,0x15c23e185898174034a19204a28c7d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨166,0xdd56b1f3a224a04001e40d005802b0124052005,25,0x2a306ec0de011d8fb60790657cc9c1956336466bc58a0ae135843e18d5a0cd118fa00484c301b520fe6acc1c5008e⟩,
⟨296,0x6c8b58e24a07083641900c1058028010e07903801a0062029,60,0x35105e88cee182722fa378c0348f9b0c203e1826d8583204622e882c0a8c0b78191cbd38e6806a63ae45c7005d02ae0da043899b532c464ecc8a9ac7014c0e286ac0a33354c6a7c051803c0a5229344030a3e011c26184a28c7d036a003cd501aa3355c6ac4d5b1ab320943b5c7560032⟩,
⟨392,0x6b1f3a024a06082600f206802c00c0052005,22,0x58a082235840170d5a19b232266b1c57099383272017c7c3016f071005d03241a9f011c251463e9ab3⟩,
⟨415,0xd3767442380ff07e83c81e20e106c83041740b7058028012208703000f0040018,24,0xb0c615030801332f3245fc99d1651227c46a4a000032001e6a80d5197a534466a20d1099df34ba6890ab11779⟩,
⟨415,0x1ac8ce889281fe0fd07903c41c20d906403041740b0050021c0f206801e00c0052020,45,0x15222d3e60683080de3017803403e484db033e6ab0bd2991d326c64183238157322664e41020ed735406a8c0191a20344a6984d111a88344269c8d1195622ef25bbc7c301cf1ab06a984c31aae356231f4007907f⟩,
⟨296,0x3645ac712503841b20c806082c014008703c81c00d0029,49,0x16f830985db0bb1019f28ea6a20d259a8d34486884d111a202ac45bf8855177919bc301441116ef194c02987c319b2358e073cbd29938327635600e90204354c06200940eac1dae00c863e800f130c41fcd571ab1356c6398d5d9ab3⟩,
⟨415,0x1a9ccd109281900c105802600f207203400c4052005,22,0xc9d83110d1c1a58b778ae11ab03e1834e0388025c05d026d80a30c906a7804701b5100c29342948c7d⟩,
⟨398,0x6b2358f9d112503841b00c1058028010e08003c81c00d006102480a4040010,35,0x50ec89c117b265054b06f194000c205de403484db031c0da0cb10647358e5e940ba0d8519a225240190986128a31f483f9aa035466ab8d589aac354c0e28047000f⟩,
⟨785,0x37adac8d63e74449412807083601820b0050021c0f20680300124062029,55,0x54dc7b710a334ba37fcd398de32d7845eca0004db0c8e04cc09710000b1c21dccd80ba304763f1c7e70fb635845e94d5a0a51358e00c8d501aa335766acc51e0a4d0a526ab0d530f75150428cc4c31aae35620f200da8ae1117401741c5008e001e251463e8f86⟩,
⟨785,0x1b22d63e74449412807083601820b0050021c0f20700340124062029,46,0x7b18ba421565000d5a0af109b6408cd610bcf1b02191c7db0eb902c007b0cda9915062222e81e4005d006425140da9aa035466accc730a3e14662618d571ab1071402380078ae12dde3e180c70529149a201863e9ab6⟩,
⟨787,0x17e04001fc0f205e02d80f8076037,3,0x306c5f00b4f⟩,
⟨398,0x3645ac712503841900c1058028010e07903801a0062029,58,0x53c905721463d8c855031314ee50006c084db1654191cd6117a502c06ad052899b23226670cd639938326e64e4c9a993b06222a08b778ae11f0c06386ac0a33354c6a7c0cf8529149a201851f003218fa003c4c3107f35406a8cd571ab1356c63988251abb357e6ae8d598128⟩,
⟨415,0x1ac7d4e67404940c806082c013007903400c0052005,30,0x60285900bf817c83e001530272218034719b2329c644cb778ae11ab064e0c9b993932763e1834e016f025c1ac43240188353e251463e81b5⟩,
⟨785,0x37adb4ed9089282fc17809b04581fa0f207883841b00d006082c014008003c81a00c005b02b00a4030006,24,0x2d4842548028c1b18321e1814885d61f743ed87e38ba3169e2c008550f632ef2251463e9abb2f4a2b84b778f86⟩,
⟨967,0x6f5b69db21d646a6c49420910285e01e40f107083601820b0050024410e08003c81c80d006002d8158052018,36,0x1bc645ec6ff81331f4c16685a38bf420ae30108518311280000c8009094518fa06d4007907f35406a8cd571ab135766afcd5d17a5358e670cca11909337a3dd45708f86⟩,
⟨785,0x369db21d6467444940fd07903841b00c806082c014008704001e40e4070034016c060029,72,0x20b448dca27924828242e8c69a1a25344268807e705bf0b780cf8ab305d6016e08e4aa591ce0522378c41308270ed22034c0d0e5c03400c44bbc90a9002425140da97a507140238ce1994232123dd4b778ef309b60f1c6bb9936326a64ec0e91aac0c8e1a7059519b2327008105708f86039e261863e800f20fe3560d531aa035466ab8d588032⟩,
⟨785,0x3645ac712503841900c1058028010e08003c81c00d0029,58,0xd12886634e81e9c7e28c2a1f9c3e985d18b472dfc2fd082b8c041282428c1888d8116542514c73104a35766afcd5d1ab302506ab0c9a97a503a466f4c9b194e326e66c8c9c0ae12dde3e180e78d58354c6ab8d611ab4358e64ec102019f0064063883f9ab1356c003c63e8986⟩,
⟨296,0x1b22d6389281c20c806082c014008703c81c00d0029,42,0x3e48de328003d947b18647215405806750cde10440c44b778ae11f0c6418c8981cf2f4a64e4c9d8d5803a46ab01021aa6033e06380941abb31cc6acc0190c7d001e261883f9aa035466ab8d589ab6⟩,
⟨398,0x1a9a125032018209803c81a0052005,24,0x33643ae4c9c08220c0c05c801e03010d2c1a7009706482dde2b84d4f838a1f0c6a986ad0233355802384a28c7d⟩,
⟨785,0x19bacbb03fc1fa0f2070836019a0c105b82c014008003881a00c004902080dc05200a,14,0xaad8f72104e69741e21a2427f45588c110f632ef200c849717a8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨166,0x6c884940e106403041600a004381e40d0029,58,0x7db0b4704a8415c85183111bc6191c0e5069c1dae6b08b778ae103a60298d5a0f8633646690cb01956358e073c6411938326e64e4c9b1935327635601021aa6033e24b866a903702506398d501aa3355c6ac4d5b008e130c251463e907f35766afcd5d1ab3356006380078032⟩,
⟨296,0xd91892818207903400a4032005,14,0x51e03191f0c05bc1c4012e02e802384a28c7d036a64ecd639abe⟩,
⟨152,0x24a07083641900c1058028010e0790340184062029,46,0xcef1a2321c00260ab10bea35622b70519807501020e946ac01fc21565de402e81c0354025785c8094311462c581188f971dae2618c91193b354c6a7c3240128001e00c851e0806174229344a28c7d336a6b1cd5f00a6⟩,
⟨398,0x1b2304001e40e40680308124052005,6,0x4518d85038064ecd639abe⟩,
⟨415,0x36a1b23d3767441fa0f107083701820bc05802801000790340160082038,15,0x6a20d1097702ac43eec8558adc1f8e2e4058b0b8e336a6b1cd5f17a5⟩,
⟨463,0xdd5eb274dd9d113304001e20dc06803041600a004e824410e08003c81a00b603e01d80e006e029,32,0x26ba69d0b4911492d78594480008bb264e21f002e9138026201e82df859731903f1c7e68fb5215624d85788a8216ce06d4007993b32906b1c5f51525⟩,
⟨508,0xdd5eb242000fe07e83c41b80d005802000f206802f016c0b204d01f00ec048005,21,0x189021086a20d409a7034de5af0800087c047c3b487e68fb5183630585f010ab33926b1c5f50ef3⟩,
⟨152,0x12503841900c1058028010e0790340184062029,62,0xb28917f2352677cd119a242ac407f06f2117b2de22b700e78ec8033e0518a0010a42a4a6b0c26d8bdc028240f83238cb431d02fa8d501ab114666a8c6ac0d59031c02607d08986036a6488080193b354c6a7c3240128001e00c851f0a3c100c2e845268945336a6b1cd5f17a5204e24b863e80a6⟩,
⟨152,0x9281c20c806082c014008703c81a0062029,50,0x7b194002156020457898e835401480d588a333546180c6ac0d590bac0d340f18ed721483eb058b0aea03d85bbc5708f8601305e948138871174224b85268a3e130c251463e81b532766520cda9ac7357c6a98d4f8648025002980078032⟩,
⟨398,0x9281c20c806082c014008703c81a00c2029,64,0x28724edc3d996592acc6890d4419f233d6677ccee19db21cc38906d81000085c10d06f2117b0800184041f8e461d8a3b5c04e0ee72de2228c65a020319986488cb783c6011c219c1d2807500f4020c0409aa0040a0d144a281b520986ac4102009832766b1cd5f107f353e192009400a60064003c63e8986⟩,
⟨152,0x4940e106403041600a004381e40d0029,27,0x3f1c7da858b10d65bbc5708f86031c01e8d58834504080260d4f8648025064ecd639abe014c00c84c3094518fa06d4007907f⟩,
⟨163,0x668849409804001e40d005801e00a4040005,7,0x28c2cc894518fa06d40970648⟩,
⟨166,0x6eab58e0e106c03241820b805b82c0140091044021c0e0060,18,0xab311902cb268bcd17118f232c69cccea99e027824f0079498032f4a6ad08121ab3⟩,
⟨398,0x1a6c06082dc16009103401800b204101b80a4032005,4,0x2e464ec34b068e⟩,
⟨163,0x66884940e106082c014008703c81a0062029,28,0x2e464ecc8a9ac7014c6ac0d56018e1dae028cb778ae11eea3e180ba04d809b61920d4f0032001e026051e0806149a24b82948c7d⟩,
⟨415,0xd9167441c20c906082c014008703c81a00c205802a0104062029,50,0x8d819e02fe64380779861012702cb42c08adc147e5de485210540b7841685c70eb9036a28f8403092e174425145268bea14666accc731ab035586a9825219b5358e334483f898627e8136c3238174001e6a80d519aae35626ad80190529⟩,
⟨415,0xd9109281c20c1058028010e0790340184062029,77,0x185430be421084a97a23120400043e0d1e25c23f1c93f0fba316a5db88119579223e46c0d2e1a3035106a04a9b99e033bc6774cee19db21484380a928ef317b605005e78ebf1d8a3b5c0cf93f409b621c4ce119220948191cd63817419a200c80da800f20fe0260d501aa3147c28f04030a4d125c14a45f50a33130c31f4d571ab1356c6accc731ab035586a98d4f80a3⟩,
⟨463,0x1b22d6383841b20c904c02000f2068030016007803801b80c8048005,10,0xcda0b3703643bcc7370f772fe25fbc7561ab9⟩,
⟨508,0xd916b1c1c20c906082e016e0b0050021c0f207203401800b004101b80c8062029,30,0xbbc90a4147e415082d0b8e1d7266d4d6380a6039e136c252064702ae2c4c0190945036a003cd501aa3355c6ac4d5b0a3c100c29344970529⟩,
⟨785,0x6eaf6459a308003f41c20d006483041700b7058028010007903801a00c806002c815008203e01d80dc052020,41,0x154b2aca1d887d786c320461c087db1005183617586088e9e0c0639a05788b4f21563d8cbbc9aa3355c6ac4d5b1ab3358640f8c731ab035586a985d11a9f128a41fc76b9928329066d4ce49ac7⟩,
⟨785,0xd9109281c20c1058028010e07903400c4052018,50,0x2900a7a20a83274852031103d821c4cda9ac727e8029826d84a40c8e00c80da800f1b586a80d5188060a523b5c5e781fc15045bbc5708f861eea067c5d10945149a41fc04c1ab035586a984970a3e14666a7c051898618fa6ab8d589ab6⟩,
⟨166,0x3755ac707083601920c105c02dc1600a0048821c0e0060,2,0x53112f⟩,
⟨964,0x6f5b7539bacd184001fa0f207883841b00c906082e016e0b005002000f206002d80f8076037,21,0x176c21083d70d441a81344a6884d1015662a961d883b98be0169e42a87b1977917d42a0877997eb⟩,
⟨966,0x3755b7b07c03c810007d02d80f807803b01c00c8048014,3,0x163c53c9057⟩,
⟨964,0x6f5b7539bacd184001e40f107083601920c105c02dc1600a004001f00f206002d80f8076037,2,0x85183c4⟩,
⟨967,0x1bd706082dc0d004101b80a4032005,3,0x5c8c9d9915⟩,
⟨163,0x6c884940e106082c014008703c81a0062029,44,0x7880f185289ac7078e1ab00970311179e3b5c0fe0a822dde2b847ba8f86033e6afcd5d103f31cc6accd581aac174428ccd531a9f014624b85268a3c147c26184a28c7d036a003c83f809835466ab8d589ab6⟩,
⟨415,0xd7b6b1c1c20d906482600f2054,4,0x1cdc5fc4bf78eac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨508,0x1ac7cdd05e028011c08003f41e40e106c03241600a004c024410e07903901a00c205802a0104070037018009c03000c,29,0x1a5c33bc55e48a1955b22901d88a9b87680c201e9c04e0b5111622cb4007907f354019209fa0c0735843ed87e38b8e356622e475c8ccc⟩,
⟨508,0x1babd63e9b81e40e106c03241820b0050024411008703c81c80d006102c0150082038018009c03000c,38,0x5661a152a96473842b0762103c1da03d388a805362b700fe17a7326042907d38fc720a8301c45c905a171c3ae4009000f35406a8c6661a9f0c9000c8c911952336a6b1c45d93f4⟩,
⟨785,0xd3703841920c1058028013a08703c81a00c204101b80c0052020,41,0x1a8833b85e888a1953720b045205d20cc90ec422c43bb10000f4e24584d5098d0f282d2c44d8ccc32a466d44338945036a136c080193b358e3344d4f864820fe26183238174001e6a80d518032⟩,
⟨964,0xd646a6c49414c08003c81c20d806483041780b7058028013a091044021c0c205c02d814008800c,24,0x318a5a209de956226c246c0d121a6a347e6780cef99db232849f08a590e61b7010dc218917b352e4fd077996f1⟩,
⟨508,0x6c884940e106082c014008703c81a00c2029,58,0x65d10541dd6429085597a72f500f1056e03110800026441f8ebf1c8c3b140fe019f010601e803a84db0948219c1a2810010e26708cb7993b32446b1c668904a31cc6a7cd5806470c906ab00ba094c199800c84c3094518fa06d4007907f01306ae4d501aa3355c6ac4d5b00a3⟩,
⟨392,0x67404ce24a06082600f206802c00c0052005,18,0x3030eb9104404d0cd9005a0d2c64e0d56016f07106ac03240188353e02384a28c7d⟩,
⟨947,0xda76c844ce0c104001e40d005802080c0052005,13,0x3b310ce202c60385b932700720cd90b14011c25140da8ae1⟩,
⟨1145,0x6b1c4ce0c104001e40d005802080c0052005,12,0x11743ae443399b532766b1cd5a1ac2076625140da9ab3⟩,
⟨1220,0xdeb6ea76420f807903c41d00e1068030416e0b005002040fc041,6,0xd1196c22ac45de48550cea⟩,
⟨1284,0x1baadd4eb1c4ce0f207083241820b005001e40d005802080c0052005,22,0x5c20fb6117421ac433993b09880720c0117eb358433a0d5a0945036a41fc57096ef3566301466f0479⟩,
⟨392,0x6c884940e106082c014008703c81a00b0029,49,0x19f1d203cbc2c599df00f4136cd129a240c8e0d1408015622ef20550c9d90ab21486b1c2820cde19ba20888578479207e4128c731ab035586a980c40032128a31f40da800f01306ae4d501aa3355c6ac4d5b00a315c25bbc7c301fc⟩,
⟨1284,0x67404ce1780a0046013009004001e40d005902080e0060005,4,0xbe404e44301a9f⟩,
⟨1383,0xdd56ea758f9d013383841920c105c02c014008704001e40d006002c8104060029,36,0x33ee4d40ced90aa22862c308a400a60a0847383b203143364644cca71938327264d41ad86a502de0e200970648353e00c8047094515c25bbc76b81d435846ad0d59800f⟩,
⟨1384,0x6eab753ac7ce8e5d84ce12807903841b00c906082e01600a004382000f20680300104060029,26,0x8518fc31ec65ea00e6094403a63f1c05313f41f6c22e826d886b10ce04004a281b520fe2b84b7781d435846ad0d59800f⟩,
⟨1409,0x6eab753ac713384a41e40e106483041700b0050024410e08003c81a00c005902080c0052018,31,0x4c82cd062820ae30105be10a31ec65ea00e980a627e825140da907f1b585bbc76b9abf35740750d611ab43566003c2b3993632fe64e4cd91938⟩,
⟨1548,0x6f5b755ba9da76c87591a9bcbb05e028011008003f41e40e1064830416e0b00500240100079030016408203701800a4040005,12,0x1ec642a802c878d20fe3b5c0409aa035466ab8d588032⟩,
⟨1548,0x3755ba9da76c875919d113385e028011c08804001fa0f207083241820b8058028012008003c81800b204101800a4030005,28,0x3a64098aad97eb1ee43db8d2e9a242acc552c413860c01785de483f8ae12dde3b5c0ea1aac354c136c3239aa035466ab8d588032⟩,
⟨1559,0x3755b7b13388242f015807902000fa07903401800b204802080e0048018,7,0x16e8314059a193a415c602107f⟩,
⟨1384,0x3755ba9d646b1c4ce0f207083241820b8058028010e08003c81a00c005902080c0052018,33,0x60c2f4e428c30b858133646538cbf9906323a64e0c9b9939326c15a03238032128a06d46d61aa035466ab8d588ed7357e6ae80ea1ac235686acc0078567⟩,
⟨1409,0x3755b7b13388242f00f204001f40f206802080e0048014,4,0xb34415c602107f⟩,
⟨1548,0xdd56d3b6421780a004d810007f03c81a00b204101b80c0052019,10,0x7db05d61f8e17a85d1878d169e2c004a2907f⟩,
⟨1383,0x1baadd4eb2358e26707903841920c105c02c014008704001e40d006002c8104060029,41,0xa051bc6388c81317e42fcc5fac7b190aa0c185e9c851858133646508cd2194e327064d8c9a835b02de0e20097056835586a982b381d435846ad00470945036a003c57096ef1dae6afcd5d1ab3⟩,
⟨1383,0xd916b1c4940e106082c014008704001e40d0029,59,0x6a20bb99a5a31083db0c270f66212a306c8558e9e1d685de47b190580c502e909fa058b32fe22c845d008100f43ea8433834512420f1c0f60871339264ec5a59ac70ace40fc82518e60064251463e81b5001e36b004c1aa035466ab8d589ab601463dd457096ef1f0c07f076b8188⟩,
⟨1383,0x6c884940e106082c014008704001e40d0029,26,0x2f919b2329c04e44301938326e063834b016f0c906a7cd531aac3560159c019000f128a31f40518ae12dde3e180fe0188⟩,
⟨1384,0x6eab753ac7cd203e01e40e106c03241820b805b82c014008704081f80e00680300104060029,15,0x64ec1a284c401026008bf59ac2014c33a0d5a0032128a06d40079ab3⟩,
⟨1587,0x6f5c1820b703c81d00d004101b80c0052005,6,0x3d03450b1664ec4a281b5⟩,
⟨1384,0x1baad916b1c1f00e106c03241820b805b82c014008704081f80e00680300104060029,9,0x568207e4128c731aa035466ab8d589ab6⟩,
⟨163,0x364424a07083041600a004381e40d0029,38,0x2c705fc326c0bfc34b016f071004b83241a9f354c6ab0d580568358e18cc7698cde19aa301441105671dae0620b778ae11eea3e180fe00a3006402384a28c7d036a003c83f8098⟩,
⟨392,0x8e04001fa0f107303841920bc05b02c013006102080d8030005,11,0x5a8c0a31aa031666004d570adb15b86a7c32417eb⟩,
⟨392,0x6c8c1c20c906082c014008703c81c00d006102c0104052018,33,0x16c220165b9855d9a1534466880ab116fe2de20620bbc8c9e20b43f707df10ab1d7225785c80b160064003cc910ba119982514cda9ac7357c5e94bf59027⟩,
⟨508,0x6c8f58e1f008003f41f00f207883a01a00b0040017807c037,10,0x60c900516a242acb6016c1357a6724d639abe⟩,
⟨1383,0x37561f107883a01b00d006482d81600a004c021c0f2068030817808203e01b80c4052018,38,0x82d0cc92b983f1cc640fcd1f6844d093d90ab126c4480d58831315043bccd570a3212c66a8cd50064709b649e88cb9a3034e669c4d378986329066d4ce4810032766b1c0078ccc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1383,0x364610007903601a00c905b02c014009804381e40d006102f017008203e01b80c4052018,23,0x2ba865d90a4200007f0b5f8567201641fcce11ab035586a98d4f8648174233304a299b5358e6af8813892e⟩,
⟨1384,0x375610007983841a00c906082c01500a004381e40c205902080c4030010,32,0x33c04380d4604db21401290323814117b62fa8d500a33354862ccc738ebd31946308007992233846b1cd581aac354c6a7c3240032199828f04030ec5⟩,
⟨1383,0x6c8c1c20c906082d81600a004381e40d006102080c4052018,43,0x26848c789ba34e643849e099e009b6447c25206471de66a804b10adb15b8159cd4f8648006428f848d09171dae3b14764100b0ad00620bf597a5204e0400c9d800f130c2e846660945336a6b1cd5f092e⟩,
⟨1828,0x8b038010007e83c41da0c105b82c0140091,7,0x5bd4b2793bd2acc59f8bbc96f1⟩,
⟨2361,0xdd584001e20e806c03401920c105b82c014009104001e40b803c,11,0x2fe082a10a40e484000b5f9a7327804f04ce11ac7⟩,
⟨2364,0x1ac90bf04001e20e8068032416e0b004382000fe05e02d810407c03b,12,0x2b98492093f1a6f1f9a4168b600c16183640145f00bd8⟩,
⟨392,0x36460e106483041600a004381e40d006102080c4052018,43,0x688cab116c2215624f0bbc90a435622f6cd570a3212c66a8cd50064709b624e42b3900b0ad03b207628ed703105facbd29027125c28f051f0032130c6708ce481003276003c5d08ccc128a66d4d639abe⟩,
⟨1383,0xd91eb1c2000f207883401920b004381e40d006102080dc060029,25,0xb51199244507e38fcf1f6e247883f9abd074a0d1476b88a310ce64ec0da800f358640f85d08ccc128a66d4d639abe⟩,
⟨1383,0x6c8c2000f2068032416c0b0050026010e07903801a00c204101800a4040018,42,0x80004362d7e45f47121a7333c046509e091b0010202647799aa012c46ab856d8adc0ace402c813992235606ab0d531a9f0c9001d404183451dae228c433993b036a003c5d08ccc128a66d4d639abe⟩,
⟨479,0x9282000e106803041600a004381e40e2068032818406e029,46,0x89c143b028645ec0a30081013209dcd500962355c26f00ef879432446548d4f8648006401d41a28ed7107e22a845c09f833505de45088e461146219cc9d81b517422514cda9ac719986af80c40128001e028c04c0c7d⟩,
⟨479,0x49410007903841a00c105b02c014008703c81a00c2029,42,0x3d38596179a64c0142029d03be10ac7e38fb7117022a84fc0567006400480471952335001d403d03451c8c20fc4518867031004a004c193b036a003cd61903e174233304a28c7d336a6b1cd5f00a3⟩,
⟨1383,0xd9183841a20c904c01e40d006102080c0052005,24,0x355c09dcd5188b8354027e004090272fc84fd0bf599a8068a39184518867327606d45d08ccc128a66d4d639abe⟩,
⟨1384,0xd91e7442020e106082d810007903901a00a0030,7,0x28608558fde2f4e5ea0bd29abe⟩,
⟨479,0x9281c20c105b02c014008703c81a00c2029,42,0x308031135402b70d5218b331ce6328c6101df0ad06ac0d561aa6353e1920723040b107e3b14451886717423330cda807500f40d14c9d8945036a6488d639abe0ace062009400a30130003c63e8032⟩,
⟨785,0xdd584001e20e806c03401920c105b82c014009104001e40b8041,8,0xe485afc8521a7318084f009e08939⟩,
⟨1384,0xd9184001e40d806803241820b7058028013008703c81c80e006102e01040600290100060020009,34,0xb3f07af2d7e30b0d3996592acc68c8d179a252240447c779896335465494d50060f0102136c188900b204e251466603a5081601d403d000f32446b1cd5f16f1⟩,
⟨2546,0x1b50d9181e40e2068030814008203601800a4040005,26,0x2cb07a7179a0f6c2158fc732603edc14e88b8115427e0009008e32a466a0666086700ea01e81a2993b358e6af84a281b5⟩,
⟨1384,0x6c8c1e40e1064830416e0b0050021c0f20680308104052018,28,0x2f4a15a081389f2358640f808003451dae3b14723083f1146219cc9d81b5174233304a299b5358e6af82b38188001e00c85b38fa1⟩,
⟨2593,0x1ac8d4d85301c20d806a03301920b00500244110087030816c08800c,7,0x46b4d181a2733ba67708730437⟩,
⟨392,0x4940e106082c014008703c81a00c2029,53,0xa182156409cbd397a82f4a45ec510861001026a80d5218e71d7a63a0c2e85682de2077c205883f1c8c3b1476b88a3010601e803a83a510ce0d140c40ba11998251463e81b501306488c9d996f336a6b1cd5f1ab035586a98d4f86480250028c0078032⟩,
⟨479,0x1b2312503841920c105802800f206803000c4052005,67,0x10c06f18db61dc83c8cc7406ca1ec61ba48558291062629e04cf990e07ba666ccc0197e0a4018a0bbc8603010601d48520a8c0bac0d34bf58ed715d42ba47d61027162c2e840f60871122e24684970a4d147c0048047094518fa06d46d6193b329065bccda99c9358e6ab0d531a9f0c9004a001916ef16962b847c31abe⟩,
⟨152,0x24a07083041600a004381e40d0029,18,0x7d60fc7208018cc43581df2dde2b847c3018832766b1cd5f00a3013031f40da800f⟩,
⟨163,0xe106082840f20680308104052005,21,0x58012c604bc3a1076335401280254010032766488d638cd1353e19200ba0ccc0064261883f9545⟩,
⟨392,0x1a6e070830414204101b80c4052005,22,0x9b872f09581d880d185ff354028ccd518032130c251443195452a3c28f848d04e0353c136c29493c5⟩,
⟨296,0x24a070830414207903400c4052005,29,0xa8c0b0628c85748e76025e6a800f60871094012a0d638128357c6ad8d589aae031014a45268a3e130c25140da886315c23e180518c7d⟩,
⟨208,0x337424a070830414207903400a4030005,38,0x69a8d0e05d20ba006a00d10140034060286100c326474c9b190632f46538c9b80e309b66a740d1991332720d140409aa0025006d4aa2951e10c600c89e2894515c23e180518c7d⟩,
⟨208,0x19ba12503841820a103c81a0052005,32,0x328068839805fc0ec4055c17f83b101a06418c89991d327264d81a2813301026a80019008e128a06d443193c52a8a547857096ef1f0c028c63e8128⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨152,0x12503841820b004381e40d0029,36,0x1cbc3f1c748086b081818ccc9d9922358e6af875a9ab609406ac403d007500f60e188241aae06aa6a8c06801282dde2b847c300a310c602600470986128a31f40da800f⟩,
⟨163,0x6f5b591a9b07c83c41d00e106082440ca061024810407603201880a403a005,22,0x37f0578337c64782c78fc80e9e428c9f88de300a204bc4a281b5147820185269abb35666ac01c5008e⟩,
⟨208,0x2000fd07c83c41c20dc06d82f01600a004e8244118087,6,0xa7c930b351067c8cee113f⟩,
⟨227,0x35919d108003f41f20f1074039c1c20dc06d83041740b0050027412208703901a00ca06102c012406e029,28,0x35105db4d3810002d8021dcb4b85bc2ca20050993845601a065740348de327e206d4d561aa6355c6ac41c5008e280008ec0079525⟩,
⟨21,0x37520fc03a01a00ca06102c012407803801900b004801c00a0040010005,7,0x10f403498fa32ba00542c8058e⟩,
⟨21,0x6f5b755b2207083641820b0050021c0d0066030816009204101b80c4052018,57,0x87d1bfe01a46f19328227016fc00a8fc82146038ca928610014608ec7e70fb6128a06d451e091735766acc8250bea150428cc1c5008e203e09c8497000f2800294426d864735406a8cd571ab1356c14a4d611ab41f366138c33185819a22618d581aac354c6a7c3240032⟩,
⟨21,0x37adbaad9103841b20c105b02c014008703401840b004902080c4052018,38,0x737023a16680dd84478a7432c06508c9c9935113e078c00a986630b0251451f1ab035586a98d5c8a821314246848b9aab14666ab8d589ab6071402380078cd1353e19200190986⟩,
⟨163,0x6f5b755b2212503841b00c1058028010e06803301840b004901b80c4052018,55,0x5b00b4b979b01c63e58d3d95372f3e63c08518c90337a65740348de322f6549430800a31f9c3ed8d5d9ab320942fa85410a330714023880f8272125c003cba28cd1280029444c304db0c8e6a80d519aae35626ad82948c7d35846ad0d581aac354c6a7c3240032⟩,
⟨21,0x1bd6dd56c884940e106082d81600a004381a00c205802480c4052018,43,0x378cc1280692d526580c6199391f74078c7df00a3002a6acc4c5091a122e6aac1c5008e001e407c4970cd1280029444c304db0c8e6a80d519aae35626ad82948c7d35846ad0d581aac354c6a7c3240032⟩,
⟨21,0xdd56c884940e106082d81600a004381a00c205802480c4052018,50,0xcf0113f2d6205087118e4906f00de811d8de31f6c01a40f199623276648800a88063566639826d864735406a8c294898a1234245cd55838a011c407c1390cd1125c003c5289aae35626ad84c30c7d35846ad0d581aac354c6a7c3240032⟩,
⟨163,0x7c41f20f107403681b00c1,2,0xbcd9a6f⟩,
⟨227,0x6f5b7520fe07e02000dc06c0338170076037,4,0x15e62d2485190aa⟩,
⟨21,0x6eab64424a07083201820b6058028010e06803080c4052018,50,0x99a1525304a5598c5b16932d2e59448c796c02d7e028c89f19d533c05cbcb948ef31af43b5c00a94002e8a6ad05288272203e3344007892e35666ac0d560bea1466261826d864735406a8cd57052918fa3560d589ab6354c6a7c3240032⟩,
⟨296,0x6b2029011c07c03c41d20e106f02c0140098048821c0f006803301840b00490208080030008,31,0x6780d22113f1c36452c0a10e231c926314bed037806f43f3811d9ac21f5a41c8d599ab035406a8cd571ab127f4378c034800f35586a98d4f8648⟩,
⟨296,0xdebed435900f207883a41c20de058028013009104381e00d006603081600920410120080030008,28,0x3804cc22b023b22fa44f87d819e0318c62f8c67812835666ac0d501aa3355c6ac4c9113fa1bc601a4cb1000f35586a98d4f8648⟩,
⟨418,0x359014808e04001e40f107403841600a004c024410e06803081600920440208080030008,19,0x678089f96b10284388c724837806f46a80d519aae3562378c034800f35586a98d4f8648⟩,
⟨479,0xdebeb202000f207883841bc0b0050026012208703c01c80d006102c012408203b01b80a4040018,38,0xb4f99e033b645f4308040d1cf43ea42cb823b047402bc09881a2025025140da9ac3207c6a80d519aae35622fa8c9101e332764fe86f1806932c40e28047000f35586a98d4f8648⟩,
⟨1384,0x36420f207803841900c1054021c0f0070,2,0x809924a⟩,
⟨1738,0x6c8829011c07883841be0cf066830416009104381a00c204901e00ec040018,20,0xc2046000c5184e0ec460b8aa99830001e6ac0d561aa6353e19200191aa035466ab8d589ab6⟩,
⟨479,0x37afb2207883841820b0050021c0f0068030816009204101b80c4052018,51,0x3b8c73d0e681f52165c691023b047404c43f7037d06f0358c71186ca1e20077c6f18069128a06d451e0806149a63988251ab035586a985198986353e192026d864735406a8cd571ab1356c00c8294838a011c6488cb1199103c664ec00797a5⟩,
⟨1738,0x37ae05b02580f8076032,3,0x1b2c6db0706⟩,
⟨2403,0x37afac8d4d83300ca05c028012808803b01c00dc048005,7,0x165c7e200a819fe10b86f1996f⟩,
⟨2725,0x19a412504702000e106c034019a0c1058028013a0910438170040018,9,0x143b227054b08bd8142006431f40079525⟩,
⟨21,0x364424a07083201820b6058028010e06803080c4052018,62,0xb9498cf33c044fcba284561f5a10b84b182391bc62a9436501401de635e87230ec51dae50000ef97a50ad0078ccb7993b32446b1c00a8d58128a06d40078098147c28f0403092e35666398d581aac354c136c3239aa0354614a4541098a1234245cd558a33355c6ac4d5b098618fa6a7c3240032⟩,
⟨479,0xdd569bb3a20f207083241820b005402801220700308104062005,18,0xb6018c9315c69ccb99987227824efcbfc174514a209c880f8cd135606ab0d5313f4⟩,
⟨2730,0xdd5ec8b3a210007c03c41d00db06802d816007803200f807803801b80c8052005,19,0x39a00d98b342148223cb5c089f1f743eb40da9ab335606ab0d531948358e3bccd611072⟩,
⟨2859,0x1ac808e03c41ce0e106603241820ba05802801220880438184082018,17,0x10e00c2067800cc11ae1bc6003cd561aa6353e19200191aa035466ab8d5893f4⟩,
⟨2864,0x66901b80d006683041600a004c024410e015,6,0x89c13282a4a04cc2df800f⟩,
⟨2730,0xd9109281e20e106c83241820b6058028010e07803080c4052018,58,0xb2890e126545a846e61779214804ac5980e0a165662d47e50aaa30066b0883917f32fe25fbc7cd97f8128a28f851e1ab317d42a084c5091a122e6aac51984a427e86488d6381df09b6191cd501aa30a526ab8d589ab631cc6ac0d561aa6353e1920019092e130c003c63e97a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3110,0x359011c07903c41c20d806603241820ba05802801220880438184082018,28,0x2f945afc93d17ff34e668c0c5519e033be6774ced90e00c2006605958de3001e6ab0d531a9f0c9000c8d501aa3355c6ac49fa17a5⟩,
⟨3345,0x19d107883a4192078,7,0x41c8c01980035666ac0d561aa6⟩,
⟨2730,0x6c884940f107083241820b6058028010e07803080c4052018,39,0x5a5cb2898ae2cec5aacb6016bf34e64f046888c2615545e945f50a3309484fd0c911ac703be136c3239aa0354614a4d571ab1356c6398d581aac354c6a7c3240032125c26180078c7d⟩,
⟨21,0x1b2212503841820b6058028010e06803080c4052018,47,0x45ec09f8de320b032448520fba2e6e5e7cb9993bf300e5fe0bd317452046404c5551ac703be00544a281b5001e026051e0806125c6accc731ab035586a985198986353e192026d864735406a8cd571ab1356c00c82948c7d⟩,
⟨319,0x6f5b6440f1070830416e0b005001e00d006102c013409204101880a4030005,54,0x5f20c2021540a74851971820b401748328a3f3274670cc9793b92a4a6584cae061000d201440090945036a28f85269abb35662fa851984db0c8e6a80d519aae35626ad82948b671f420e28047101f125c33444c31ac235686b1cd581aac354c6a7c3240032⟩,
⟨3479,0x1bd6cdd03e41e40f107403841b20cd06082dc1600a0048821c0c806102080ec062018,47,0x670cc8e0c160f0e05085f20762227c42a88c319e00e9e5c60d379a740c205d08b5f93b9318660947dd0fb6001e28f84030a4d35405bc4bd2940015522d9c7d09ac235686b1c85193f135766accd581aac354c6a7c3240032⟩,
⟨319,0x1bd6d9103841b20c806082dc1600a004381e00d006102080c4052018,40,0x2ef65d0851f971531683f286cb8de3027e3b5c0078a332de23560bd28aa9203e15a0c731ab335606ab0d53092e19a26b1cd4f8648130c136c3239aa035466ab8d589ab6006414a45b38fa1⟩,
⟨319,0xdeb6c881c20c806082dc1600a004381e00d006102080c4052018,31,0x62d0b999701027e2aa480f8cd1358e136c3239aa035466ab8d589ab60a525bc45b38fa12f4a15a0c731ab335606ab0d531a9f0c9000c84970986⟩,
⟨3479,0x369db220a404701f20f107403841b20c105b82c014009104381a00c204902080c4030008,35,0x184020813b91c92609416c0fba1de608ec05781311bc661380d1006930cc616076b808e001e2018d5998e635606ab0d531a9f0c9000c8d501aa3355c6ac4d5b17a5⟩,
⟨3479,0x1baad9105202380f1070830416e0b0054028012208703801a00c204902080c4030008,19,0x62d0b9997011b2e6b085549ab4203e3344d581aac354c6a7c32400322de22d9c7d097a5⟩,
⟨3513,0x6eaf34814809404701e20e1066830416e0b0050021c0d0067030816009204101880a4030014,27,0x6778d11913f2ac410000a1034f015e39247258376048422e01ea01b5147c201852684db0c8e00c8294805d071402380078945⟩,
⟨296,0x1bd7dd5eb201e40f107083641820b7058028010e07803901a00c204902080c4052018,43,0x3e9c11d993003440a6c0940db91660378c0348f9c1f363b5c00901b5100c2468d561aa6353e1920d61903e16ce3e84bd2940009b6191cd501aa3355c6ac401905293244658802e993b071402380078945⟩,
⟨3909,0xdebec8b53627e0708330190098034018409203c01d80e006c02e0138090010005,32,0xd9a2a202bd85931f8802a067f84371b6038fc151995a1f4e64ccc98029b116a0dd46bd0ec81d8a35d811c80691ac2378c0091ab620946ac0cb1196f⟩,
⟨296,0x1b2212503841900c1058028010e06803080c4052018,61,0x40008ac559889f1a2033b645d4aa5876203141840099917b1e8a04a06cb805d32c464ecc91013f28005e941c505681ab06a5c0470945036a003c04c0a3c100c24b848d1ab331cc4128d581aac354c2fa85198986353e192026d864735406a8cd571ab1356c00c82948c7d2de22d9c00a8fa1⟩,
⟨319,0x6d3b59011c07883a01c20cc06483041740b705802801220880438184082018,29,0x156634485964cef99dc2cf443809dc95250c2062d40cc0b2b1bc6003cd599ab035586a98d4f864800646a80d519aae35625bc49fa17a5⟩,
⟨3479,0x6eaf64424a08003c41d00dc06b034019a0c105b82c014009c04c024411008703080ec062018,26,0x22b04041b981d8885210de0c2a184051e080618fa6ac0d561aa6353e19205f51922358e38285981aa035466ab8d589ab6⟩,
⟨3479,0x6eaf64424a07883841b20c906082dc1600a0048822010e07803080ec062018,26,0xb4e99e033b645f46cb813f358441c8bf88f9b2ff031f4d5b18e635606ab0d530bea27e86488d6397a51a226a7c3240032⟩,
⟨1557,0x3757b2212503c41c20c906082dc1600a0048822010e07803080ec062018,28,0x214818549f0917b34e630989e08d971a225e9451e080618fa6398d581aac354c6a7c324003235466ab8d589ab617d45bc4c911ac7⟩,
⟨21,0xd9109281c20c1058028010e06803080c4052018,37,0x101e2e025c789df98072ff05e9881190130c2a077c25201282de2005426d8647354028ccd519aae35626398d5b000f130c0260497052918fa6accd581aac354c6a7c3240032⟩,
⟨296,0x3647ac8cd204001f40f407083641820b0050021c0d0066030812408804101900c4052018,37,0x1a882ee65de4cee10a4227e04940a10b301c92378c1bd00691f363b5c4a281b514782018d561aa6353e1920c911962358e6af8a0004db0c8e00c82949027125c0e28047000f⟩,
⟨479,0x24a07083041600a004381a00c204901b80c4052018,56,0x1bc6097c8bd90a00266007022b113e33c0419c834012804763eb00f18a82036a6ac0d561aa62e8a5e98c2e9047311261b8c7118e431d064ecd639abe146662ccc6518c224962618d4f86482800136c3239aa014b841d404c00320a52409c00a892e18fa0e28047000f⟩,
⟨296,0x6c8f5919a408003e81e80e106c830416e0b0050021c0e4068030812408203b01b00c4052018,45,0x578087a392437c98f800380de8094193004760a6c7d60db91660378c0348f9b1dae00480da8a3c100c246848b9aac354c6a7c324192232c4500026d8647006414a4813892e00ba0e28047000f32766b1cd5f0945⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨296,0x12503841820b0050021c0d006102480c4052018,53,0x129c226045305651a1a33c0419c0940adc03be22ec02e838a011c003c4a29ab035586a9881397452f4c6174823988930dc6388c7198e42dcc63a0c9d9ac7357c28ccc5998ca3184492c4c31a9f0c90136c3239aa014b841d400a8098125c00c82948c7d⟩,
⟨21,0x9281c20c1058028010e06803080c4052018,30,0x9df9721300035706ac012809b6191cd589aa031d0638cc71188914b85e98ba29027249641d400a9aa6353e19200190986013024b82948c7d⟩,
⟨296,0xd6467402000f207883841b20c8058028013009104381e00e4070034018408202e01600a4040008,38,0xb2813472d2a678070a96b13014452c7118d6300d83bcc838101f30cc378c5f5107400d2657c1ed1ac71ab06448c87991500b407e47ce0ed7011c2514d589ab3356008cc0079400⟩,
⟨479,0x19d004c01a00c204d02480a4032005,7,0x657cc89006903ea1a6c1c4008e⟩,
⟨479,0xd9167401f20f107403841b00cc06403041600a0048821c0d006102080c4052019,35,0x5598a929693266829c88c7913e33aa6780b60172f2e52028c7798e680d481a8402d0d5803be378c4c30945100c0e200471ab1356c6ac01198032001e5e94a001745⟩,
⟨3110,0x6ea423210007e03c81e20e807083341600a0048821c0c202e016008003a014,16,0x2d3e6780ced913f08ac2fa8206991d07b4428cc88190f322a02380079400⟩,
⟨3110,0xdd56c8b3a024a07083201820b605802801220870340184062029,60,0x26a81608cfe191c2e522a088a405851de628d03b20e681d8a181c6ac031406e0084c0ab82ff02ac05f8613073027e245ec0ef901f2e8a41d051f1aae35626aecd4f81282f4a15a0d59898631cc1678d580233025c28f04a281b5356c0e2000a808e001e245c48d092e100c026063e8032⟩,
⟨3420,0x1bd7d646a6c19806502e014009403b01c00dc048005,3,0x258c11f0de3⟩,
⟨479,0x6eaf6459d007083301900c1058028012208703c01a00c204101b80c4052019,61,0x18cf03be689438c1745163c41cc5ef9ac21cf43ea47db0d5c02505e942b41ab331cc167848b891a125c0c50d4f834d1d9039182fa85851d8a055cc9106ca1cd00dc00ab1ab0046600c851a0d5802fc6ac4d5b0986147c164c2f9805d32760bfcc8a8806071002380971ac7128a28f00da800f⟩,
⟨479,0x6c8b3a024a07083201820b605802801220870340184062029,51,0x44e0a1d952c265045ec0ef95250e60161451a0e681d8a35601b8021302ae05580bf1922322a6b1c6130128353e201848d091707100238d571ab1356c16780970015147825140da97a5280015a0c731ab3356008cc019000f125c31f404c0986⟩,
⟨479,0x364424a07083201820b605802801220870340184062029,47,0x4fc46f1901f214601a4668812932be6b1c1a59912322a05f834d8a821ab026285199aa603be28f848d091707100238d559aae35626ad82cf012e002a28f04a281b5357615a0c731ab3356008cc019000f125c31f404c0986⟩,
⟨479,0x1b2212503841900c105b02c01400870340184062029,65,0xdcd08ac5aa0c1116b42ef239706f18017203e428c0f0006904763344094995f32703e98d63834b32246440c87991502fc1a6c5410d5813146a98d4f9a9e1462136c0ef8a3e0a52246848b8388011c6aacd571ab1356c16780970015147825140da9abb2f4a15a0c731ab3356008cc019000f125c31f404c0986⟩,
⟨3110,0xdd56b1c1e20e106c030416e09104381e00e0036,9,0x18b42e665c04554901f20e86accbd296f1⟩,
⟨3479,0x1a6c07f83c41c20c105b82c01500a004e824410e031,8,0x14e445fc8d499df34466890ab11525⟩,
⟨296,0xd9167401c20c806082dc1600a004381e00d006102080c4052019,60,0x335c64d054b829d183622d05e80be02156365c3980585146839a07640ec51ab001741b8015702ac05f8ce4993b32446454d638c260250136cd4f1a9f002428f84030a4d0a52246848b8388011c6ac4d5b059e025c28f04a281b52f4a15a0c731ab3356008cc019000f125c26185b38fa1⟩,
⟨296,0xd9109281c20c806082c01400870340184062029,62,0xd3e9717215469c4d3788b42d7e392cc61982504843ee8c0d03d41f7c378c14d9ac2203e01a402e9ab419a2657cc9c19c3325e6b1cc89190f322a05f834d8d58354c04a05b381df2f4a15a0d5d98e635666ac01198032002426184a28098147c2934497091a18fa3e841c40015011c003cd589ab6⟩,
⟨479,0x3755ac707883841920c10580280122078,15,0x6324c5a16c02ff45c78d3993bf27825fe0ba2906f20e86acc9fa17a5⟩,
⟨3479,0xc884001e40f106c03401920ba0580244110087,16,0x2f944464b5f927a30b45a74bff91b033b66780d1399dc34606774d3999df⟩,
⟨3513,0x1baa0c884001e20e106c03241740b0048822010e078,8,0x20e85fe8c7518e31b2e69f4cee93f4⟩,
⟨3513,0xdd567401e20e106483041600a004381e00c204101880a4028008,34,0x36d84580e6045fc3b20a722290126487091431b723b207628ed717d4016851a1aac3560077c019000f130c251451f0a3c100c13609fa04db353c6a7c29497a5⟩,
⟨1674,0x6c8b58f9d00a704a023c11807883841b00c905802a0140098048821c0d006102f01580a805002080f805c02c0138080032008,29,0x46e116a0a747118706050864c0d56045f06280f6c345076417ba452024c9195228667808d80ef31cd06398009008e025c003cd5b1a9f⟩,
⟨1674,0xd9167401e20e106483041600a004381e00d006102080c4052019,48,0x22fe1044539114808ac43848a1913e1b2e2fa83590a3435586ac034508bb1c8c3b2076b805d06e0055c0ab1975327664a0c911915358e36e4bd28032130c251451f08061234245c0970388011c003c26c13f409b66a78d4f8529⟩,
⟨3513,0x6eab3a00f007083241820b0050021c0f006102080c4052019,42,0x208991d264e64905390bdd229011588709143227c67808920e700d521a90350805a14686ab0d5818ea357041d88121026006426184a28806025c0e20047000f09b04fd026d9a9e353e14a4816092e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3909,0x6eaf645ac707803841b00c906082c014009104001e00e407002e01580a803c,18,0x5f990a421564160bcf972d2e6e4efcc0397a62e8a3bcc80490231cd06accce11ac7⟩,
⟨3913,0x36419d008f04702300e106c03241600a6050026012c091044021c0c205c02b015008203c01d8080028008,20,0x2a5e43f4c28127e24fa6780cee19db0548450c3980bdd0b0a39c01b91ab80024003cd4f93f4⟩,
⟨4037,0x37ae08003e81d00b803c01d80e0048014,4,0x15102fec2c999c2⟩,
⟨1674,0x6c8b3a00e106483041600a004381e00d006102080c4052019,52,0x20b05cdcbd30fc521485e7c9df98072e8a404c7a49029207c1ac851a1aac35603d1445d8ec51dae181c02e837002ae0bfc0ab059f327664a0c911915358e36e434504d809b66a78d4f8032130c25140da8a3c100c29344970529025c0e20047000f⟩,
⟨3513,0x6d3b58e11907c83c41d00e10648304160078034018407803b01c00dc05c02c0148050010005,27,0x5b00b4b9a711f2c41b4bbc9737214641607e701290b1c0d345410bea356640fc2cf01b52f4a5facba297f8322a6440c9c1912⟩,
⟨3913,0x1b4ed9084001f20f207883a01c20c905c02c010e067,12,0x24f468c4be51a7e2d7e5c78b8f8fba1fb83ef8bf597f8⟩,
⟨3513,0x6d3b58e11907c83c41d00e1064830416007803401980c203c01d80e005c02c0148050010005,8,0xba0a6cc9c192f1b726448c878012⟩,
⟨3513,0xdd56c8b3a20f107083241820b004381e00d006102080c4052019,60,0x32de428c67f8bd91b6008f86f1967e2cec5944711969720005ab0b6016bf01463bcc73406a11c8c3b140ab81561b723f387db0f4935845fe0ba29ab419a22018526891a122e0e200470bea14662618d571ab1356c6accc73103f0b3c6ac0d561aa6025c28f04a281b5001e5e94bf58d11⟩,
⟨4065,0x34dd9d107903c41d00e106c03241820ba0580280122087,9,0x1651231e4384d398d97278244bcbd297eb⟩,
⟨4083,0x1babda76b235360f107403841820b004e81a00b805b02800f807603801b80a4032005,25,0x1a8834e05e88c1396b42a5842904b18d1c1f9041607db06ca0b2e0d3454101b5025c0e200471ab335605e94c9d9ac7⟩,
⟨1741,0x10a85b829c0ce03801980bc05c02d814009e04a02300ec05c01a,4,0x13822f8068f86cd⟩,
⟨1741,0xdd589f82000c105e02e016e0b005002000f007003301780b805b02b014009003e01d80d805c027010005c020006,30,0xb7f0ac321562a3460d86ca1b6c1b3471f828708be1ba454b82a205286680cd6195a321a6400c98993232660a6cc94197533926b1c30388bb⟩,
⟨3510,0x6eaf69db2113f03c41d00e106483041780b805b82c014008003c01c00bc05c02d81580a003e01d80e006c02e014809c04802000b8040010006,17,0x16672c9c69c8b4c9a232aca5588b7f034f1f7422e07df06cd1b582fa8bd297eb⟩,
⟨3510,0x3757b4ed9089f81e20e807083241820bc05b82c014008003c01c00bc05c02d81580a003e01d80e006c02e014809c04802000b8040010006,2,0xb788db6⟩,
⟨3510,0x3757b4ed6467444fc0f107083241820bc058028013a08003c01c00d005e02e016c0a003e01d80e005c0290100064020005,21,0xdb615b83fcc00901b5355c6ac4d599ab035586a98688815605fe6454097005d32766b1c1c4008e⟩,
⟨3510,0xd9109281e20e106082c01400870340184062029,72,0xbfe2b3caa710ab17b04014b6015663434028cb9797292e8a41ccd610db617a2088426d8fe11de639a045d86a11c8c3b207628ed70c0e01740ab82ff02ac6724c9d9922322a6b1c6dc8d112fd65e940191a97128a28f84030a4d125c14a448d012e071002380079aa035462fa85198986355c6ac4d5b18e635606ab0d53068a0250005404c0c7d⟩,
⟨4083,0x37afb4ed7b6b233a39770ce03e41d00e106082fc14009d03401840b605901f00ec070037014806402e005,31,0x50e0a0886b312c65518a260d1c1f9c3ed836505ff0b2e0d345410032036a04b81c4008e35466ab8d589ab335606ab0d5317a63276181c7628e46⟩,
⟨296,0x6c884940e106082c01400870340184062029,69,0xfbe06741b3456e0ff32acc67d85e8972f2e52088426d8ef31e8a39a002e86a11c8c3b20762993b32445fe0c0397a62e8a055c17f8156358e4024811835114a236d82cf1ab335606ab05199aa60d1436b00941aa035466ab8d589ab635726a5c0090986128a06d404c0a3e14782018526892e0a52246863e812e07100054047000f⟩,
⟨21,0x4940e106082c01400870340184062029,54,0x7708bdf1ce23be4852100014626ac093c96bf232e6ab0bf5980034e269fc6a40d472e6441a845d86a11d8a3b5c02e815702ac05f8c59993b322a6390c6518c231125d14d638679204e492c83a9abe02500e2000a808e001e26184a28098100c29344970c7d⟩,
⟨296,0x6d3b645ac703e81c00d006503001680b004901e00e006402400a0040010005,12,0x99837fc1bc02d810f61648cbb995d1f9004a811d808e⟩,
⟨545,0x66eb34620507c83c81e20e807083641820b7058024410e068033815c09203e01c00dc064026,13,0x11860ec469bc2f796c00b9a40144490b341a4e5e94a001942⟩,
⟨296,0xda76c8b3460f907883a01c20d906082dc16009104381f40e006803001680b004901f00f007003701900a4028010,25,0xe911cc008842c71936326a227c0f18fb6025006d4d519aae35626ad81c5008e001e6accc73104a35606ab0d531a9f⟩,
⟨296,0x37adbaad91668c4940f107083641820b0050024410e06802c0124062029,55,0x5054ade1a2231685598b8a8b6416cc61f851f93b92a4a04cc2df812821463bccab90f1e30cc00c80078945147c28f02948f752dde5e94d501aa3150428cc4c31aae35626ad85708f86002a639881f904a35846ad080f9074356602604970c7d35606ab0d531a9f⟩,
⟨227,0x1bd6dd56c8b34624a07883841820b0050024410e06802c0124062029,51,0x3f3807191a92d2e3c1c80290002ca23db8b6016bf231e6974d391a7f34fc2d78d1299e02de055c40940a4d1eea2b84b778f86002a5e94a000bea14662618d571ab1356c639881f904a35846ad080f9074356602604970c7d35606ab0d531a9f⟩,
⟨227,0xdd56c8b34624a07883841820b0050024410e06802c0124062029,44,0x30665724bbd8e231a6828fc1bc03762e2a08ec7e50fce1f6c22ec1a6805d32c464ec0718945036a3dd457096ef1f0c0054bd29ab60714023800798e635846ad080f9074356602604970c7d35606ab0d531a9f⟩,
⟨227,0x3755b2212503c41c20c806082c014008703400c4052018,52,0x2a4a4cd09de93432ca23db8b5f918f34ba69c8d3f9a7e16bc44f8d1299d533c05bc076b80e3203e41d0c731ab335602fa86ac1aac280028ccd5304db353e191c3240032130c0260497052918fa3dd457096ef1f0c0054bd29aa035466ab8d589ab6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨296,0x6f5b755b22cd103201820b705002600f006802c010406e0310148050010005,24,0x2ef228fc851971502523f381a69ac220e864e0d5a103f20946accc891ab0034a00f04a281b51478201848d0917⟩,
⟨296,0xdd56c8b3440f107083201820b805b82c014008703c01a00c004101b80c4052019,45,0x1525266855989a196591edc5afc8c79a7c2e60028c5af113e1de66894cea99e01cd05bc080f86970d321a74d580d5835581ad83470ed70250500026d9a9e006424b829497a535726ac4d5b012e071002381e3800f⟩,
⟨545,0x1ba9da76c8b6420f906082dc140072034016008203701880a4032005,20,0x2ef228fc851971502523f381a699383224055c4a281b51478201848d0917025c0e2004703c7⟩,
⟨227,0x1baad9109281e20e106403041600a004381a0062029,51,0x171c2f383b10ec448b4d3e8b5e344a39a0b7806970d323b5c110901f358441d0d5a103f20946398d599ab015043560d560a33354c6a7c094012e01c602380078986128a026051f0806125c31f47ba8ae12dde3e1800a97a535466ab8d589ab6⟩,
⟨296,0x6eaf3480f806082f413007802480f007003701900a4030005,8,0x326184085215252ef26b1cd4f8648⟩,
⟨296,0x1babd9104001f00f106803041700b70580280130078034016009204101b80c4052005,39,0x6894d3a15662d802d98c638a3f025060cc71183781f9c08ecd610fad20e4251451e1aa0354665885410a33130c6ab8d589ab6071402380f1993b35666ac0d561aa6353e19201e39ac7⟩,
⟨403,0xdebed434dd9d107c83c81e20e907083041740b705802801220870330124048008,25,0x1651277a45fca9281330038115811d913e1f606894cf018c6317c633c019000f2f4a6a80d51940035666ac0d561aa6⟩,
⟨545,0x1bd7d916a6c4ce0f907a03c41d00e106082f01700b0050024410e06603201600920410188090028008,24,0x472378c00e182508ac3ec09f7913e2e2a2d98ab78a3f001e2b84b7797a5356c5000d599ac3207c63988251ab0⟩,
⟨826,0x6eaf64424a07c83c41c20d906082c01400870300160092031014806002c014,64,0xdb60a303b10f2e303e378c02906102a4a0884c7e8fa702564290c27157230cc61600090a3e1478201848d0f752f4a64a0a000a8203266b0c81f104a31cc6ac0d561aa603c664ec1c5008e17d4136c3239aa0354614a4b7790580b2e06d40078ae11f0c2514d638a33353e1920019098618fa6ab8d589ab6⟩,
⟨545,0x3757b2212503e41e20e106082c01400870300160092031014806002c014,60,0xc201010a92876204421158916812b227c69f48521a2533c05cdcab896f0067441602cb8945147820187ba97a5324450005410193358640f882518e635606ab0d5301e332762b841c5008e17d428cc4c304db0c8e6a80d51852918fa6a7c3240032358e6ab8d589ab62dde3e180da800f⟩,
⟨296,0x3757b2212503c41c20c1058028010e06802c0124062029,63,0x5054ade18c334443ec0ab3087c2e2a2d905b31000147e4ee4a928131026616fc2de0221032604a00da80981eea5e94a0004db0c8e6a80d51852917d428cc4c31aae35626ad80f19ab30bf201741c5008e32762514d61903e31cc4128d581aac354c6a7c32403c7358e5bbc5708f86002a003c63e8032⟩,
⟨545,0x37560f107383841820b7058028012208703281100780380190090028008,14,0xb5e072434e66890cef913f08ac429000e012b001e5e94d639400⟩,
⟨826,0x6eaf59024a07c03c41c20d806082c01400870340124062029,55,0x69c8d2e16bc1edc54dc852025f1bc640008bd8237026616f01108fce04766b087d69072128a06d404c0a3c1eea5e94a0004db0c8e6a80d518529150428cc4c31aae35620e2804701e332766accd581aac354c6a7c32403c7358e5bbc5708f86002a003c63e8032⟩,
⟨227,0xd9109281e20e106403041600a004381a0062029,68,0x15e642ac7839699200a4000b288f6e2d805afc8c79a5d34e469fcd3f0b5e21486894cf015712de0064c19d0ed702506b0c45d103e00ba4128c7301e307146ac05f50d58355850005199aa609b66a7c3238648078e64ecd6380e335406a8cd571ab1356c00c80470986128a06d40078a4d0a5231f47ba8ae12dde3e1800a97a5⟩,
⟨296,0x6c8c4ce24a07c83c41c20c1058028012208702480f0052014,28,0x2ac66890d4099df33b8676c89f845621480070093894518fa06d4b77838a011c08ec7d601e332766b1cd5f0ae1208e492c4c3000f⟩,
⟨403,0x4001fa0fa07a03b01c20da06b03501a00bc05c02c01500a004e8250122087,6,0xa0c9327351244e0bbb1537⟩,
⟨227,0x9281e20e106403041600a004381a0062029,57,0x152c1660378c12f90a403264000a928237026616fc2de012804763eb0a0001e309b63560d560647354c6a80d4f9aa40c906ac4c5b83c7327663a0c7218e231946308c371889208e6174d63924b20ea6af807197a50064003c4c30098147814a463e8f7515c25bbc7c30015⟩,
⟨296,0x1baa07803841900c1054021c0f0070,5,0x124a31d441d8813102c⟩,
⟨227,0x4940e106403041600a004381a0062029,23,0x15a0c731ab335606ab0d531a9f0c900f1cd638128204e038c019000f130c02604970c7d15c25bbc7c30015⟩,
⟨398,0xd90030416e0b004c01a00c004101b80a4040005,12,0xb406381c40648353e6a98d561ab027286acc0470945⟩,
⟨403,0x37540f107083241820b005001e0030010,15,0x6ac0d5601df354c136cd4f86470c9000c8d501aa3355c6ac4d5b1abe⟩,
⟨826,0x1f20f107083241820b70580280122037,6,0x5af13bf27805e94c0017f8⟩,
⟨403,0x6ea84940f107083041600a004381a0062029,54,0x2ff922d05fe69f40948b5e1e926894d6116f035684128c731ab035586a98d4f9a9e09b60ce885183c7071004b80c995712ff0600083a1aa3355c6ac4d5b1abe011c251404c0a3c0a52246848b8f7501c66aec0c716ef15c23e1800a8806001e31f401917a5⟩,
⟨545,0x37560f107383841820b7058028012208703280f007603801b8090028008,5,0xd1c0442165cd638a82⟩,
⟨545,0xdd5ed3b6439a407883a01c20c105b82c014009104381a007803b01c00dc052008,15,0x40009dc8237026204cc2de02211f9c3ed81a68032036a003cc9d9ac7⟩,
⟨1674,0x3757b4ed916c841e20e807083241820b805b82c014006602c010407003701900c4028005,11,0x5594c648b66147e5de4852012b1f9c3ed851e1ac7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨545,0x9281f00f107083041600a004381a0062029,66,0xa9990de1e5c1d882f785cd166839a00d990a42d703ee87df068a073a01e81108ef31eee3b5c7f084db0948191c5410bea354028ccd519aae35626b08c731ab620e441d44c30945036a28f851e05291eea063840317a52fd6652068880e301306ac0d561aa6353e19201e39ac703265bbc5708f86002a003c63e8032⟩,
⟨403,0x4940f107083041600a004381a0062029,30,0xd5b124c3562639cd571aa435466a8032384db06740884d581aac354c6a7c32403c7358e064c019000f130c14a463e8ae12dde3e1800a80e3⟩,
⟨21,0x24a07083041600a004381a0062029,41,0xb5e344a4efcb78180731cc408c26d9ab00c8e6ab0d501aa635466a7cd57064835620f1cd5b17f82f4c6b1c8139013204c064c0c700e32dde2b847ba8f86002a14a44970806006431f40078098⟩,
⟨60,0xd9067404940f107083201820b0050021c0d0029,41,0x2390026379422b117d227c677cd1208662a9620c8b778ae103d200f07c3068e1ab408ccd56140035604e508271ab3128a31f40da97a5025c0e20047193b322664e40b78648353e00c80078015⟩,
⟨227,0x1baad90e74049412907c83c41c20c806082d81600a0048821c060029,50,0xb2916932a9a5b008c7956633c05494051972f2e581cc03b20ef3011263981d88e681d9a3b5c6af0d5802ac6ac0109837003f205f842a02331f0c5bbc4a28c7d355c6ac4d5b1abe2f4a04b81c40648353e00c8047000f322664e4ba29400⟩,
⟨398,0x19a210804601f20f1070830416e0b0050027c12208702c010406e029,34,0xa2818cf22685c9094e118733be67dcb859058344a6890d10085b0b2017f0433083210160c040d28945036a5e9409703880c9000c8047000f2e8a4738aa59148⟩,
⟨398,0x37adbaace8092842011807c83c41c20c806082dc1600a0048821c06e029,34,0xab31a2526a25bc080f869d35603560d56068e1dae06388a4154b239c1d907d0831416ce31f4d5c9ab1356c6af881b97a5025c0e203241a9f006402380079745⟩,
⟨227,0xdd56c873a024a09483c41c20c806082c014009104381e0060029,18,0x6130ed7356007e41198f8615c20638071803218fa003c81b993b3270644cc9c9074⟩,
⟨398,0x1baad90e7404940f907883841900c105b02c014009003400c0052005,51,0x428cb5a07ab0146122c6f183da1de60bbc05100a10f2839a06af1ab01c8c3b34013821306e003f81198f862dde6ab8d589ab6357c5e941c4008e327664d4c83194e326e6aec43004db353c2df84a28c7d1dae07e8c89993902de1920d4f8032⟩,
⟨403,0x3755ac7ce804702300f907883841b00c105b82c0140090043810406e030,14,0x5af1a250f8a5bc0c73101f357c40dcbd2974510c000c87d08b67⟩,
⟨403,0x1baace8047023011007c83c41c20d8064030416e0b0050025812008703c010406e030,30,0xc5f18aa20d62d788e49a7d344a6868d2d9a5934bc3db8c0d01141bca27f46ad1ab00326552c7d0821f16ce00c800797a52e8a136cd4f1a9f⟩,
⟨60,0xdd567404940f107083201820b0050021c0d0029,50,0x5e687a705ec1dac0508d581c8c3b3401380fe1f0c0a505708193031c181c76b813916fc07e826d886001c641d001e194e320c644cc8e9909326e64e4c9b193502de0e203241a9e353e00c8009008e001e251463e8098002a6ac4d5b1abe⟩,
⟨227,0x1baace889282520f107083641820b6058024410e07d03c00e0060018,37,0x14ce0ec418383080776185802243d5881920e061987ce008e001e6a80d5197a531cc6538c9b974520e86accd581aac354c19200190adc355c6ac4d5b1abe199a3e18b778c7d⟩,
⟨227,0x1baace889282520f107083341820b6058028012208703c00e0060018,33,0x890c2020788bd80e3199a428c9f8803218fa02380079aa035465e9481f904b32765d1480f9074356640dcd581aac354c2b70d571ab1356c6af87c316ef⟩,
⟨227,0x6eab3a224a09483c41c20c806082d81600a0048821c0f006801c00c0030008,38,0x22b0434227c4000cf016bf2e52028c7798ec61d823b5c03482391ac2378c0718f862dde003cbd28d5835626ad8d5f196a326c6580c9c9745203e41d0d59903735606ab0d531400⟩,
⟨398,0x3755a9b07883841820b7058028012208703c01a00c204902080c0052018,45,0x13b90c2060942058fba1c9208ec0578131039c378c0d10ef300d2206083818661dae30985b38fa100646a80d519aae35626ad8bd2838a011c6398d5f1ac235686474c9b196032720740007901f20e86acc81b9ab0⟩,
⟨403,0xd3767442000ff07c83c41d00c105e82dc122087,7,0x69f88d497422d065decba29718⟩,
⟨403,0x69bb3a20ff07c83c41d00e106d830416e0b0050024410e060,12,0x1ee25be8d2e9a8d34486880ab10193310c5bf8bd29400⟩,
⟨418,0x99c1f20f107683a01c20dc06082f01600ad0500274122087,7,0x510089c156f267445fcbd29400⟩,
⟨545,0xd37674438010006082f016e0b00560280122021,4,0x2ca25bd49de8866⟩,
⟨403,0x37559d112503c41c20d906082dc1600a0048821c0f006002c0124060029,45,0xe231ac060c06f18f7122fa6974cef9a2404420688a9993b91060215c432819e0326073877995721e3c61980190c7d001e6a8cd571ab1356c5e9481f904b31cc6af880f9074356640dcd581aac354c50005708f86⟩,
⟨418,0x1f20f207883a01c20d806082dc1600a0048821c0c0037,22,0xa9293342acc4d0cb2c8f6e231e5afcd2e9a7234fe69f8d3e0b5e227c6894cea99e02de05e94ba29400⟩,
⟨227,0x1baa12503c41c20c806082c014009104381a0052018,28,0x3263b5c0d10ae11f0c06380718945071402380e80d5835626ad863e800f002a6398d5f101f20e86acc04c103735606ab0d53003c⟩,
⟨227,0xdd509281e20e106403041600a0048821c0d0029,28,0x3263b5c0d116ef15c23e180bf00e331cc644cc9c81d01ab06ac4d5b1abe18fa003c00a901f20e86acc04c103735606ab0d53003c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨398,0x1ba9d9167444940f907883a01c20c105b02c012006802480c0052005,41,0x10a32d681eac0518ed7010c03fc6f180b009b61f2417686471036089c0bf0f8615b85bbc019094535406a8cd571ab1356c5e94d581aac354c0e28047193b32266580c831939329c64dc0e80c7d⟩,
⟨403,0x6c8b3a224a07c83c41d00e106082dc1600a004801a00c204901800a4030005,43,0x4c2ca76954b33ec67c0ab3172f2de054b0a928ed70c2002c005004561bc60bb407f89f51036089cbd2838a011c6398d581aac354c644ccb019063272074063e974509b6191cd501aa3355c6ac4d5b0032⟩,
⟨545,0x1baa12503c41c20d906403041600a004381a0052018,57,0x11502d063854c1a9562301460c00cf1a251c46205008c8552303e60680e70de31de60460ab90f1e30cc3b5cbd298e632c064e40e80c7d09b6191cd501aa3355c00c85708f860326063881f904b01c6407c81b907435666ac0d5600981ab06a98d589ab600786af800a800f⟩,
⟨403,0xdd509281e20e106403041600a004381a0052018,56,0x306424dc7118de301b806783e48762102c48b4d2e9a8134fa69fcd3d8b5e344a55c4b78022115c23e180c984db0c8e19200191aa035466ab8bd298e6320c64e40e80c7d2e8a0638071901f206e41d0d598098207e412cd581aac1ab06a98d589ab600786af800a800f⟩,
⟨545,0x6f5b753af6d63899c49421008c03e41e40f107403841b20c105b82c01400560148064010005,17,0x5901d2217f040590a31cdc0c040ab957230cc616076b894518fa06d40970ae1⟩,
⟨60,0x6ea84940f107083201820b0050021c0d0029,62,0xd40f580ec4378c1d887c9076c20589169a5d350269f4d3f9a7b16bc6894b78022102f62b847c3017e025c064c0c700e3203e5d14c831913323a41d0c9c1939326c64ecc73103f20966acc0e8038a35603560d561aa6007800c8047000f128a31f404c001535726a8cd571ab1356c6af881b97a5⟩,
⟨227,0x1b20ce809282300f1070832416c0b0050026010e029,28,0x33c0450c8d811481ce03b5c0ab076406e007e442a032a1f0c2b80b77894518fa0e203241a9f011c003cd5c18ea27286ab0d581ab3⟩,
⟨398,0xd90674023811808b03c41c20c906082dc1600a00438184082029,43,0x5bd4ab316522a4a43848bf8730344a678032911b0052839c076b82ff02ac2d9c1b9037003f221507d08012128a5e94bf5812e07101920019008e001e6ae0c75139409b015b8d4f1a9f35586ac0d5996f1⟩,
⟨227,0x6f5b6419d0125047023011607883841920c1058028010e029,21,0x1a2333bc21988a1954b104607a40ab868e031c038cd561ab027286acc63e800f2f4a1920d4f8032⟩,
⟨398,0xdd504001f20f107083241700b0050024410e078,12,0x31925b00c571a7320d65fe8b8f1197277e5facc0017f8⟩,
⟨403,0xdeb6ea73a02050a004601f20f107403841b00c105e02c0140090040018408203801b80c0058005,16,0x1f2c5534bcf957031e0428c3d589ce13b80f683ca021f011c5e944300032⟩,
⟨403,0x6f5b7539d010a881428011c07c83c41d00e106c03041600a004801840b204101c00c0010005,26,0x5e687a707b4120806f029403260bbc05095251c8c3b3401381b000240238c84990616fc04e4c8988600064136cd4f1a9f⟩,
⟨227,0x6eab3a024a07883841820b0050021c0d0029,49,0xc040b20428c2fe0e872ae25bbc5708d3b1f0c064c09c8b7e03f421800c717f830005d1483a1abb01c66538cbf9913323a6424c9c1937327264d8c9a993b02de0e200970648353e00c8047094518fa06d40078098002a5e946d6003c⟩,
⟨403,0x1ba9d6467444940f907883a01b00d0064830416c0b004c02400fe06803280c0052005,32,0x10ee400011f16a91bc663c0b530c0721461e9c3d58cce10362c007c30adc2dde6ab0d53193b326c6538c9b834501026a80d519aae3562251463e81b5⟩,
⟨60,0x375424a07883841820b0050021c0d0029,58,0x43b8fc82000347885196bf24f4558cd391a31350269f8d3e1a7b344a5c04b78019321545adcc9b193b1f9c3ed81a28f492ff05d140409ac220e863980ef9ab4207e412cd599ab035583444d5300e32fd600f0bd28032128a31f40da800f01300054d501aa3355c6ac4d5b1abe⟩,
⟨227,0x6ea758c19e09483841820b704f823810e08003881a0092030,10,0x71289ff2aa642a88a3135432766690c9b91ce⟩,
⟨227,0xdd567404940f807083201820b0050021c0d0029,53,0x1c91bca42a89941562227c6890cef19fb33f4038ca9288321046208803081e902ae5bbc3470f861ab408ccd561ab0357e4e508271ab320ec41d083c894518fa04a001e0098130c0e20047193b326a644ccb01939334864dc0b78648353e00c80078015⟩,
⟨227,0x6eab3a024a07083201820b0050021c0d0029,50,0x79a98142a5838946f289ef160027fc0e48cd7215448d43b216ef15c20c587c301f51ab66398c7718ec208e4928bd300e333486538cb01913326e64e4c9a993b02de0e200970648353e00c8047000f128a31f400a9abe025000f004c0986⟩,
⟨227,0x375424a07083201820b0050021c0d0029,12,0x249441d0c731ab335606ab0d5300e3130c0260d5f003c⟩,
⟨403,0x3753b20ce809281c20d006082d810e07803881a0060029,49,0x113a2f504ca0a9610aa1bca0f941da0a1513f01cc07230ed70f2802243b2037003f22150665032a1f0c2b80b77894518fa06d40970388011c64ecc9a99363274644cc9c994e334864dc0b78648353e00c8007904e27286ab0d581ab3⟩,
⟨44,0x1b20ce8038416e09803c01c40d006102080c0052005,36,0x580ed050a89f81c8c0bfc02d8b6706e40dc00fc885419943e844a281b5025c0e20047193632746424c9a991332726538cd2193702de1920d4f904e0adc6ab0d581ab3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨457,0x6eab3a024a07c03841820b0050021c0d0029,47,0x2c7c78810aa1fa045189aa10d533ee676c8a19148239c1d9057083161f0c00b00c993f409b040b0d5f93940adc41d883a1079128a31f404c003c01c66a780970388011c64ecce19935322664e40b78648353e00c80078015⟩,
⟨489,0x375419108003e41c20c905c024410e078,11,0x49f897418aa20d65c78d3e99dd33b65fe089793f4⟩,
⟨545,0xdd567404940e106082d81600a0048821c0d0029,53,0x3b4141640906f1904a35606ab08bd8ae00e600c50011076408ac452089f114303d24fd00da8098356c6af801e012e326c64e8cd219372e8a5e98bfc01c901c621501b8094518fa0e200470ecd1c8c07e4c89993902de1920d4f80150064003c7c316ef⟩,
⟨545,0x6eab3a024a070830416c0b0050021c0d0029,44,0x179a1e9c1ed04820528028407400b30a06009c26d90150442391876682ff00b607e442a0f862dde00484a28c7d00786a74d4f012e07100238c84993532266418c9c994e334864dc0b78648353e00c80078015⟩,
⟨34,0x6eab3a012907c83841920c105b82c014009104381e0082029,38,0x5621a2534345964d179a33264e4b843980d1e0628008800d076408ac208c8a41152229e453089f114303d24fd089781b5025c0e203241a9f00640238007991332725d14bd317f8⟩,
⟨179,0x66881c20b704c02400e206803081640ac04101800a4040005,30,0x3d38bcd09040f6814a00a1016603a05b380271c8c3b347d0801207100238c849935320c6538cd219370272644cc9c816f0c90251426d9a9e⟩,
⟨34,0x37559d012503841820b0050021c0d0029,38,0x60285900a0617f07438ae11a763e1805984db02722df80fd101510c0008811081c932fe644cc9c193902de04b8d4e8648353c6a7c019094518fa06d40078098002a00f06d600e3⟩,
⟨179,0x375424a07083041600a0048821c0d0029,67,0x28544d88427131a226c4338bea1438436071495661f0c689456e16ef19b468b8d19971531964b9cc5a0fba2d0611588a411522298388cc39179f2e3c438489f114323284efc0f493f4225e251463e81b5001e0054d571ab1356c6af881f904b204800f08379ac235685d14bd317f820e86accd581aac354c008804c00e3⟩,
⟨457,0x1976094824010007102080dc052020,3,0x140c26d9a9d⟩,
⟨545,0x6c8b3a224a08c03e41d00e106c030416c0b005002400e407103400c0052005,50,0xab3154e2e5e42a877983e51cd028544fc06a11c8c17fca92815705fe0558097072f0c8e07243ca00891994206c7c30adc2dde023881f9ab035586a98ba297a6327664d4ca719a4326e0d140409aa035466ab8d589ab60064251463e81b5⟩,
⟨826,0x66904cc2050e005c028011008003041700b0050026012007103401840820380180060010005,17,0xc2c2acc1e94a928bcd0c200f6805000a105d203a02b004db0c8e023840d8cca⟩,
⟨826,0x3755a9b08c03841920c105b82c014009004381e00e20680308104060029,59,0x572474b12482e2a49f87e198b41f7449dcbf20de30768401450a89f80d4239180ab8156025c0ce8665081b1f4202388259ac235685e98c9d9935326c64e8c831939329c6690c9b834501026a80d519aae35626ad80190945036a003cd1296f020de6398d5f17f82e8a41d0d599ab0⟩,
⟨925,0x1ac8d4de5d84421e009484001f20f207803a01c20c905c0280120087038818008203701800a4040008,12,0x30a833a47b78f36039201640079ab02ff064ecc831939⟩,
⟨34,0x1baa12503841820b0050021c0d0029,50,0x17f812e0bfe191c1ce8827245a6974d3e9a7f34f82d785708f8606746894b78022106a20d1404080b32ff05e98ba2907431cc41bc812104b35666ac0d561aa60044038c01e1aa035466ab8d589ab6357c00c84a28c7d036a003c04c0015⟩,
⟨60,0x6f5f4dd9d107883a01c20c105e02e012208002080e006e030017009004000c,9,0x13ef185840003d38422135426343ca1952⟩,
⟨60,0x6eaf5900f807883a01ce0e106e036c1920c105e02e01600a0048822010e06102080dc06002e014808003000c,27,0x5d6c59595652d646320c4510ab0f58308c667003c128a06d40079922358e6accd581aac354c6a7c324003227e86ab8d5897a5⟩,
⟨179,0x6f5f4dd9d1040019408203801b80c005c027012008002800c,9,0x593115a3f103d38422135426343ca1952⟩,
⟨60,0x1babd9103e01e20e807383841920c1058028012208804381940c204101b80c0052027010006002800c,43,0x5d28b41003c34de5fccb601a8a21d254dc8a4861031905b0894d040b21561eb077f8c23199c02cc2000945036a003cc911ac735666398d581aac354c6a7c324003227e86a80d519aae35626ad844d97a5⟩,
⟨60,0x1bab07c03c41c20c906082c0140091044021c0f006102080dc060029013806002800c,46,0x98594e32f884ca0b5f92e22d3a46b8d399a3033e46780cef99dd33b8676c8a191482a4a1d8840f076800783444bd298e627e86a80d519aae35626ad883a8fb624fc3f3844f9ab335606ab0d531ac220e46a7c3240032⟩,
⟨60,0x6eac1f00e106082d81600a0048821c0f00680308104060029,42,0x7e20a150b2e20f44c680b308563328809803c1f6c227c44d8adc355c6ac4d611ab6040641c883a89863350074043383a500ea01e81a28945036a6accd581aac354c6a7c324016f32766b1c0078032⟩,
⟨227,0x35920f906082a010e030,3,0x2898c741ab6⟩,
⟨545,0xce884001f20f107083241700b0050024410e078,12,0x319262b8b6017412ff45c78d3993bf232e34449fa17f8⟩,
⟨826,0x6f5f4dd9d107c83c01d20c9033018408203801b80c005c027012008002800c,14,0x7d2904a1f643ec40598cca20465ff0bff180735666ac0d561aa6⟩,
⟨826,0x6eaf4dd9d107c83c01c20c906082c0140091033018408203801b80c005c027012008002800c,13,0x593115a300c3d790582f3e5cdc9df833a358e5d14bd317f8⟩,
⟨60,0x4940e106082d81600a0048821c0d0029,53,0x112422ee60108349a7d33c067748a191480ec420783b4033a0442227c44d97f827e82b706ac1aae3562038cd500fa22f4c5d1401e0f862dde261804c01d010ce0e9403a807a068a251463e81b535606ab0d531a9f0c9005bcc9d9ac70044003c00a8032⟩,
⟨826,0x37579a407883841b60d906082dc13e0910438184040018,7,0x67dc30b11872a9600c8b7897a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1674,0xdd5eb2353610007883a01b80db06802c00c204101c00c004001f00e8050018005,10,0xc4516b22148378c3b8840d03301d08c911ac7⟩,
⟨1741,0xa0020008203b01c00c004001f,3,0x1e9c3bc8bcd⟩,
⟨2070,0x1bd7ce883e010007803601a0082030014808003e005,20,0x46e301c7d687a7113a22a04c686cd32a4219c0418345327625140da9aae35626ad883a8916⟩,
⟨826,0x1bab07c03c41c20d906082dc16009104381e00d006102080c0052020,45,0x4341bc6609c3d60eff1ca4308c40b100027721840345076206745fcc7cd996f00ea01e80418345128a06d4d599ab035584fd0d501aa3355c5e946888d5835626ad883a9aa603a06a7c324016f32766b1c0078032⟩,
⟨826,0x1bab07c03c41c20c105b82c014009104381e00d006102080c0052020,33,0x16f52acc3f849e0033a080001d403d0345128a06d4b7898e635606ab0d501aa3355c5e946888d5835626ad883a9aa603a06a7c324016f32766b1c0078032⟩,
⟨826,0xdd583e01e20e106082dc1600a0048821c0f00680308104060029,42,0xc4c8acc21aa4d4c9aa1a75342a67dc8a4154b239c21583b1081e0ed00ce8bd283a5068a22ec4338945036a4fd06ac1aa6353e19200b7803203a064ecd63800f35406a8cd571ab1356c41d45b38fa1⟩,
⟨2072,0x1a00c605b82c014c0a004f8244110087,5,0x2a422904738009000f⟩,
⟨2073,0x8003fc1fa0ec07083701b60c105e02dc1600a0,5,0x1a8831206884c451562⟩,
⟨2598,0x2000db06082f016e0b0050027c122087,6,0xd1219fb2acc461caa596f1⟩,
⟨2073,0x375610007c03841b20c105b82c014009104381e00d006102080c0052020,58,0x70d1a3f1bc6676c12e114b24f846547d68c071c4622d03c3877e0ee2283c8558819214840000e388160d9a1d8851317f31f366548ce488671ab00740665101306746accd581aac354c6a7c3240400006405bc03d1aa035466ab8d589ab620ea01d41a2993b358e25140da800f⟩,
⟨2859,0x4001c20c906082f016e0b0050027c122087,7,0x6778d1191432acc4520aa596f1⟩,
⟨2864,0x375624a08003f81f00e106c03041700b0050024410e07803881a00c2038018009c03e018,28,0x22f6378c308025c1f5a1d0860388b40f0e1df83b890ab001e6724d639aac354c6a7c324003235406a8cd571ab1356c41d46650c7d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<107 then (if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x88010c0ee80420082010001f803e007600e801c8038006e00d801a8034006600c4018002f005c00b4015802a005200a00138026004a009001180210040007c00f001d0038006c00d00190030005c00b0014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x108020c0410081010001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c0230045 else 0x196032806480c8018e031806280c40186030806080c0017e02f805e80bc017602e405c00b7016c02d005900b1016002bc05700ad015802ac05500a90150029405100a10140027c04f009d0138026c04d0099012e025834500950128024c04900910120023c047008d0118022c04500890110021c0430085)) else (if page<4 then 0x220043c087010d0218042c085010902100418082810402060408080810001fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a407400e701cc039407200e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006900d1019e033806680cc else (if page<5 then 0x2a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a0013e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a0252049c09301250248048c09101210240047c08f011c0236046808c8118022e249008b01150228044c0890111 else 0x32806480c88190031e06340c6018b031406240c38186030a06100c18182030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b983c702e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa0153))) else (if page<9 then (if page<7 then 0x8f207440e801ce039a07300e581ca0390071c31981c6038a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6036a06d06ae0963036606c80d881cf036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d081a0033c27c80ce819c102c066c0cd01990330065c0cb0195 else (if page<8 then 0x41e0838106820c11a4082c10502090410081c10302050408080c1010504040208000ff81fe03fa07ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e803ce07980f281e403c607880f081e003bc06200ee01db03b407640ec01d703ac07540ea01d303a4159c01603b3 else 0x4a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c1110220043e087810e821c0436086810c8218042e085810a8214042608481088210)) else (if page<11 then (if page<10 then 0x5220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c1290251 else 0x5a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a501498292) else (if page<12 then 0x6240c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e505c80b8c17102e105c00b7c16f02dd05b8487c16d82da05b20b6016b82d605aa0b5016982d2 else 0x6a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce419c0337066c0cd419a033306640e741988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a8314)))) else (if page<19 then (if page<16 then (if page<14 then 0x7260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa8354 else (if page<15 then 0x7ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078a0f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b507680ec81d883b0075e0eb81d683ac075609c01d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039c07360e681cc8398072e0e581ca8394 else 0x82e105820a84140826104820880b30820103c207040d0818102c20504090810101c20304050808100c201040108000ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d8)) else (if page<17 then 0x8aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8a21078810d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418 else (if page<18 then 0x92c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b8456 else 0x9ac135426a04d309a4134405204d0099e133826684cc0996132826484c8098e131826284c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497))) else (if page<22 then (if page<20 then 0xa2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d7 else (if page<21 then 0xaae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d817305350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a3e147828e851c0a36146828c8518 else 0xb2e16582ca85940b2616482c885900b1e16382c683c60b18162c2c505890b10161c2c305850b08160c2c105800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad6034c2b505690acc15942b205630ac415842b0055f0abc15742ae055b0ab436e82ac8558)) else (if page<24 then (if page<23 then 0xbaa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802c0859f0b3c16742ce059b0b3416642cc0fc5 else 0x154a1850309861216601844308060f0c1c1834305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d6) else (if page<25 then 0xca41944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06320c6218c0317862e0c5a18b0315862a0c5218a0290013f0c4e189831286240c46188831086200c3e187830e861c0c2a186c30d06191554186030b8616 else 0xd221a40347868e0d1a1a3034586890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc6dc86720ce219c0306066f0cdc19b4336066b0cd419a433406670ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a0653))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xda61b4836886d00d9e1b3836606cb0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a503498692 else (if page<28 then 0xe261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d4 else 0xea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a8714)) else (if page<30 then 0xf221e403c781c90f1c20643c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b286cd0ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab0755 else (if page<31 then 0xfa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c98792 else 0x10222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d2))) else (if page<35 then (if page<33 then 0x10a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d0817102a20504098812 else (if page<34 then 0x1128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b0855 else 0x11aa235046988d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b0895)) else (if page<37 then (if page<36 then 0x12263f7c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e9014e23a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d6 else 0x12a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893b127424e049b0935126824cc4990015126224c0497892e125a24b0495892a125204744940193124e0ce84930925124624884908920123e247848e891c1236246848c8918122e245848a8914) else (if page<38 then 0x1320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e003a84b7896e12da25b04b58022007802604b5096912d0259c4b3096512c825884b0896012be25784ae895c12b625684ac895812ae25584aa8954 else 0x13a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c90991)))) else (if page<46 then (if page<42 then (if page<40 then 0x142228405078a0e141a28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d1 else (if page<41 then 0x14a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a2701c628945120a231444288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12 else 0x15222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b86ca14ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a53)) else (if page<44 then (if page<43 then 0x15a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15522aa05538aa615482a8c5510aa115402a7c54f0a9d184c2a7054d8a9a15322a6054b8a96152a2a505498a92 else 0x16202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc0fe0afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee06262bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad3) else (if page<45 then 0x16a22d405a78b4e169a2d305a58b4a16922d205a38b4603442d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45978b2e165a2cb05950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b11 else 0x17222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b52))) else (if page<49 then (if page<47 then 0x17a42f445e80bcf179c24f05e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cb8b96172a2e505c98b92 else (if page<48 then 0x1820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd12722ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf21e8a2fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd3 else 0x18a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c3518682e606198c32186230c06178c2e185a30b06158c2a185230a06138c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c11)) else (if page<51 then (if page<50 then 0x191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8bbd18e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c51 else 0x199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf062232f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90) else (if page<52 then 0x1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca339067184c419c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf else 0x1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434406878d0e)))))) else (if page<80 then (if page<66 then (if page<59 then (if page<56 then (if page<54 then 0x1b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f else (if page<55 then 0x1ba437446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7036dc6da8db41b6636c86d88db01b5e36b86d68dac1b563f806d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b3036586ca8d941b2636486c88d90 else 0x1c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa375001e8dd3)) else (if page<57 then 0x1ca239407278e4e1c9a48387260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c32386070b8e161c2a38507098e12 else (if page<58 then 0x1d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc0cf8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e52 else 0x1da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e91))) else (if page<62 then (if page<60 then 0x1e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed1 else (if page<61 then 0x1ea43d447a80f4f1e9c3d347a60f4b1e943d207a38f461e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f18014c3c5c78b0f151e283c4c7890f11 else 0x1f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a126e3da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f53)) else (if page<64 then (if page<63 then 0x1fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f92 else 0x20224040807900e025015a0806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f4010701743f9c7f30fe51fc83f8c7f10fde1fba3f707a48fdb1fb43f647ec0fd71fac3f547ea0fd3) else (if page<65 then 0x20a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016202a40508099012 else 0x2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc688906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba077c82e105b03d20638110905a20b2416082b905620aa41508299052)))) else (if page<73 then (if page<69 then (if page<67 then 0x2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d else (if page<68 then 0x221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a46cb90e821ce439887290e421c64388870881821c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd else 0x229245208a39146228a45108a191422282450089f913e227a44f089d913a01a044e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b)) else (if page<71 then (if page<70 then 0x230e46188c29184230646085130b2b230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a else 0x238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c80fe1231e46388c6918c231646288c49188) else (if page<72 then 0x240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7 else 0x249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a48909119222244248801ff921d2438486c90d12192430485c90b12152428484c90912112420483c906920c241648289049208))) else (if page<76 then (if page<74 then 0x25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a else (if page<75 then 0x25904b1c96312c525884b0c05a92c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a else 0x26104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c9)) else (if page<78 then (if page<77 then 0x26904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c9851309 else 0x27104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a51349) else (if page<79 then 0x278e4f189e293c427864f089e093c0277e4ef839213bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c51389 else 0x280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8))))) else (if page<93 then (if page<86 then (if page<83 then (if page<81 then 0x288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408 else (if page<82 then 0x1e4a5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448 else 0x2990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852ac01914a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d149929305258a4a949429265248a48148f291c5234a46148b29145224a441487)) else (if page<84 then 0x2a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c9 else (if page<85 then 0x2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca851509 else 0x2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a))) else (if page<89 then (if page<87 then 0x2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a else (if page<88 then 0x2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca else 0x2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a)) else (if page<91 then (if page<90 then 0x2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a else 0x2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a) else (if page<92 then 0x2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb else 0x2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b)))) else (if page<100 then (if page<96 then (if page<94 then 0x2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b else (if page<95 then 0x2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd80a32f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b else 0x30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca)) else (if page<98 then (if page<97 then 0x30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a else 0x31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a) else (if page<99 then 0x31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a else 0x32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca))) else (if page<103 then (if page<101 then 0x32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a else (if page<102 then 0x33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a else 0x33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a)) else (if page<105 then (if page<104 then 0x34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca else 0x34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a) else (if page<106 then 0x35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a else 0xd639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6720 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6784 : ∀ i : Fin 62, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6846) : wantedMask i=outRhs i := by
  by_cases hh53 : i<3392
  · by_cases hh26 : i<1664
    · by_cases hh13 : i<832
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
              · have h := outPg768 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
      · by_cases hh19 : i<1216
        · by_cases hh16 : i<1024
          · by_cases hh14 : i<896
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
        · by_cases hh22 : i<1408
          · by_cases hh20 : i<1280
            · have h := outPg1216 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · by_cases hh21 : i<1344
              · have h := outPg1280 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases hh24 : i<1536
            · by_cases hh23 : i<1472
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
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
    · by_cases hh39 : i<2496
      · by_cases hh32 : i<2048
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
        · by_cases hh35 : i<2240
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
              · have h := outPg2432 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
      · by_cases hh46 : i<2944
        · by_cases hh42 : i<2688
          · by_cases hh40 : i<2560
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
              · have h := outPg2880 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
        · by_cases hh49 : i<3136
          · by_cases hh47 : i<3008
            · have h := outPg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · by_cases hh48 : i<3072
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
          · by_cases hh51 : i<3264
            · by_cases hh50 : i<3200
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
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
  · by_cases hh80 : i<5120
    · by_cases hh66 : i<4224
      · by_cases hh59 : i<3776
        · by_cases hh56 : i<3584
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
        · by_cases hh62 : i<3968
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
              · have h := outPg4160 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
      · by_cases hh73 : i<4672
        · by_cases hh69 : i<4416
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
          · by_cases hh71 : i<4544
            · by_cases hh70 : i<4480
              · have h := outPg4416 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
        · by_cases hh76 : i<4864
          · by_cases hh74 : i<4736
            · have h := outPg4672 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · by_cases hh75 : i<4800
              · have h := outPg4736 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := outPg4800 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
          · by_cases hh78 : i<4992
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
              · have h := outPg5056 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
    · by_cases hh93 : i<5952
      · by_cases hh86 : i<5504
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
        · by_cases hh89 : i<5696
          · by_cases hh87 : i<5568
            · have h := outPg5504 ⟨i-5504,by omega⟩
              rw [show 5504+(i-5504)=i by omega] at h
              exact h
            · by_cases hh88 : i<5632
              · have h := outPg5568 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg5632 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
          · by_cases hh91 : i<5824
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
              · have h := outPg5888 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
      · by_cases hh100 : i<6400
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
        · by_cases hh103 : i<6592
          · by_cases hh101 : i<6464
            · have h := outPg6400 ⟨i-6400,by omega⟩
              rw [show 6400+(i-6400)=i by omega] at h
              exact h
            · by_cases hh102 : i<6528
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
          · by_cases hh105 : i<6720
            · by_cases hh104 : i<6656
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg6656 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
            · by_cases hh106 : i<6784
              · have h := outPg6720 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := outPg6784 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6856, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64285) j)) : ∀ i<6846, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
